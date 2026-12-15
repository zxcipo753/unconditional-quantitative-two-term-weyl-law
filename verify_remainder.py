#!/usr/bin/env python3
"""Offline finite checks for the quantitative remainder. Only the Python standard library is used.

All jet tests use exact rational arithmetic with i^2=-1. These tests do not
prove a spectral estimate, decide T_n(d,q) in general or verify a preprint.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb, gcd


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


ORDER = 3


class Poly:
    """Q[i][t,x,y] modulo i^2+1 and t^(order+1). For packets t is sqrt(h)."""

    def __init__(self, value=0, order=ORDER):
        self.order = order
        if isinstance(value, dict):
            self.c = {key: v for key, v in value.items() if v}
        else:
            self.c = {(0, 0, 0, 0): F(value)} if value else {}

    def __add__(self, other):
        out = self.c.copy()
        other = aspoly(other)
        for key, v in other.c.items():
            out[key] = out.get(key, 0) + v
        return Poly(out, max(self.order, other.order))

    __radd__ = __add__

    def __neg__(self):
        return Poly({key: -v for key, v in self.c.items()}, self.order)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        other = aspoly(other)
        for (k, a, b, j), v in self.c.items():
            for (l, c, d, m), u in other.c.items():
                if k + l > max(self.order, other.order):
                    continue
                key = (k+l, a+c, b+d, (j+m) % 2)
                out[key] = out.get(key, 0) + (-v if j+m == 2 else v) * u
        return Poly(out, max(self.order, other.order))

    __rmul__ = __mul__

    def __pow__(self, n):
        p = Poly(1)
        for _ in range(n):
            p = p * self
        return p

    def deriv(self, axis):
        out = {}
        for key, v in self.c.items():
            n = key[axis]
            if n:
                new = list(key)
                new[axis] -= 1
                out[tuple(new)] = v*n
        return Poly(out)

    def at_order(self, n):
        return Poly({(0, a, b, j): v for (k, a, b, j), v in self.c.items()
                     if k == n})

    def substitute(self, u, v):
        xp, yp = {0: Poly(1)}, {0: Poly(1)}
        out = Poly()
        for (k, a, b, j), value in self.c.items():
            if a not in xp:
                xp[a] = u**a
            if b not in yp:
                yp[b] = v**b
            out += Poly({(k, 0, 0, j): value}) * xp[a] * yp[b]
        return out


def aspoly(p):
    return p if isinstance(p, Poly) else Poly(p)


t, x, y, I = (Poly({tuple(int(i == j) for i in range(4)): F(1)})
              for j in range(4))


def boundary_operator(p, phase, profile, neumann, coeff):
    """Full truncated trace after removing the incoming leading phase.

    Incoming and outgoing profiles have the form exp(i*phase)*profile.
    Coordinates x,y on output represent the boundary variables v,w.
    """
    u, n = p
    b = sum(c*t**(j-2)*x**j for j, c in enumerate(coeff, 2))
    db = t*b.deriv(1)
    y1, y2 = x-2*u*y, t*b-2*n*y

    def grad(g, axis):
        return g.deriv(axis) + I*phase.deriv(axis)*g

    # Conjugate the free Laplacian by the quadratic profile phase.
    out = Poly()
    g = profile
    for j in range(ORDER+1):
        normal = n*g - I*t*grad(g, 2)
        tangential = u*g - I*t*grad(g, 1)
        trace = normal - db*tangential if neumann else g
        out += (I*t*y)**j * F(1, factorial(j)) * trace.substitute(y1, y2)
        g = grad(grad(g, 1), 1) + grad(grad(g, 2), 2)

    # Incoming normal momentum is -|n|.
    phi = n*b + phase.substitute(y1, y2) + abs(n)*coeff[0]*x*x
    check(not phi.at_order(0).c, "non-cancelling common phase")
    exponential = sum((I*phi)**j * F(1, factorial(j)) for j in range(ORDER+1))
    return exponential*out


def check_packet():
    check(not (I**2 + 1).c and not (t**(ORDER+1)).c, "jet ring")
    cases = 0
    for neumann, normal in product([False, True], [F(4, 5), F(1, 9)]):
        u = F(3, 5)
        coeff = [F(2, 3), F(-1, 5), F(1, 7), F(1, 11)]
        v = x-(u/normal)*y
        w = -F(1, 2)/normal*y
        phase = -2*normal*coeff[0]*v*v
        inc = 1 + x + I*y + x*y + t*(2*x-y) + I*t**2*x + t**3
        left = boundary_operator((u, -normal), Poly(), inc, neumann, coeff)
        out = Poly()
        for j in range(ORDER+1):
            err = left + boundary_operator((u, normal), phase, out, neumann, coeff)
            check(bool(err.at_order(j).c), "chosen curved test must be nontrivial")
            correction = -err.at_order(j).substitute(v, w)
            out += t**j * (1/normal if neumann else 1) * correction
        expected = inc.at_order(0).substitute(x, -y) * (1 if neumann else -1)
        check(not (out.at_order(0)-expected).c, "D/N sign or tangent reflection")
        final = left + boundary_operator((u, normal), phase, out, neumann, coeff)
        check(not final.c, "curved boundary matching through cubic order")
        # A wrong sign in one coefficient must actually be detected.
        wrong = out - 2*t**2*out.at_order(2)
        mismatch = left + boundary_operator((u, normal), phase, wrong, neumann, coeff)
        check(bool(mismatch.at_order(2).c), "failed perturbation control")
        cases += 1
    print("PASS  exact curved packet matching through order 3, %d D/N cases" % cases)


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def add(a, b):
    return tuple(i+j for i, j in zip(a, b))


def mul(s, a):
    return tuple(s*i for i in a)


def check_chords():
    # Rational directions on a circle include arbitrarily shallow incidences.
    for j in range(2, 80):
        a = F(2*j, 1+j*j)
        v = (-a, F(j*j-1, 1+j*j))
        start = (F(1), F(0))
        p = start
        check(dot(v, v) == 1, "unit direction")
        for _ in range(9):
            p = add(p, mul(2*a, v))
            check(dot(p, p) == 1 and dot(p, v) == a, "chord length")
            v = add(v, mul(-2*a, p))
            check(dot(p, v) == -a and dot(v, v) == 1, "specular reflection")
    # Exact identities eliminating the final time in the closing defect.
    for k in range(2, 32):
        u = (F(1), F(0))
        v = (F(k*k-1, k*k+1), F(2*k, k*k+1))
        dx = (F(1, k**2), F(-1, k))
        l0, b = F(7, 3), F(11, 8)
        diff = add(add(mul(b, v), mul(l0, u)), dx)
        lq = dot(diff, v)
        defect = add(diff, mul(-lq, v))
        delta = add(dx, mul(l0, add(u, mul(-1, v))))
        check(lq == b+l0+dot(delta, v), "last length")
        check(dot(defect, v) == 0 and dot(defect, defect) <= dot(delta, delta),
              "orthogonal projection")
    # In a tangent graph t^k the ratio of the two height numerators is k-1.
    for k in range(2, 34, 2):
        left = F(k*(k-1), k-1)-F(k*(k-1), k)
        right = F(k*(k-1), k)
        check(left == 1 and right == k-1, "convex moments")
    print("PASS  ball flights, projected last flight, convex chord moments")


def check_interpolation():
    # Polynomial divided differences on nonuniform nodes.
    for k in range(1, 12):
        nodes = [F(j*j+2*j, (k+1)**2) for j in range(k+1)]
        weights = []
        for i, p in enumerate(nodes):
            den = F(1)
            for j, q in enumerate(nodes):
                if i != j:
                    den *= p-q
            weights.append(1/den)
        for power in range(k+1):
            check(sum(w*p**power for w, p in zip(weights, nodes)) == int(power == k),
                  "divided difference")
        check(sum(F(1, factorial(j)*factorial(k-j)) for j in range(k+1)) ==
              F(2**k, factorial(k)), "real interpolation estimate")
    # The moment matrix for the directional grid has full rank in examples.
    for dim, n in ((2, 4), (3, 3), (4, 2)):
        powers = [b for b in product(range(n+1), repeat=dim) if sum(b) == n]
        rows = {}
        for z in product(range(n+1), repeat=dim):
            row = []
            for exp in powers:
                term = 1
                for base, degree in zip(z, exp):
                    term *= base**degree
                row.append(term)
            for i in range(len(row)):
                if row[i] == 0:
                    continue
                if i not in rows:
                    rows[i] = row
                    break
                row = [a*rows[i][i]-row[i]*b for a, b in zip(row, rows[i])]
                d = 0
                for a in row:
                    d = gcd(d, a)
                if d:
                    row = [a//d for a in row]
        check(len(rows) == len(powers) == comb(n+dim-1, n), "grid rank")
    print("PASS  exact divided differences, interpolation factors, grid ranks")


def hexagon_return(quartic):
    """Taylor coefficients of six actual flights, in a rotating frame.

    A point has Cartesian coordinates (1-v, sqrt(3)*u), so squared lengths
    use diag(3,1) in (u,v). The table has curvature 3/4 at u=0. Encode
    arbitrary inputs as u=t*x and velocity (1/2,1/2+t*y), without normalizing.
    """
    def wall(u):
        return F(9, 8)*u**2 + quartic*u**4

    u0 = Poly((t*x).c, order=5)
    w = Poly((t*y).c, order=5)
    u, du, dv = u0, Poly(F(1, 2)), F(1, 2)+w
    for i in range(6):
        # Change to the next vertex's frame by a clockwise 60 degree turn.
        v = wall(u)
        a, b = F(1, 2)*(u+v-1), F(1, 2)*(1+v-3*u)
        du, dv = F(1, 2)*(du+dv), F(1, 2)*(dv-3*du)
        # Solve b+length*dv = wall(a+length*du) one degree at a time.
        # At the central chord length 1 the scalar derivative is -1/2.
        length = Poly(1)
        for _ in range(5):
            length += 2*(b+length*dv-wall(a+length*du))
        u = a+length*du
        check(not (b+length*dv-wall(u)).c, ("hexagon impact", i))
        slope = F(9, 4)*u + 4*quartic*u**3
        z = F(1, 3)*slope**2
        inv = 1-z+z**2
        check(not (inv*(1+z)-1).c, "normal denominator")
        scale = 2*(dv-slope*du)*inv
        du, dv = du+F(1, 3)*slope*scale, dv-scale
        check(not (3*du**2+dv**2-(1+w+w**2)).c, ("reflected speed", i))
    # The final direction agrees iff its determinant with the initial one is zero.
    return u-u0, dv-(1+2*w)*du


def check_prescribed_periods():
    # No aliases below the digit bound. Only the central binomial term
    # survives the cyclic average of each even wall monomial.
    for m, bound in ((1, 48), (2, 13), (3, 7), (4, 5)):
        for r in range(3, bound+1):
            frequencies = [r**j for j in range(m)]
            for q in {r**m, (r+1)**m-1}:
                check(all(0 < 2*k < q for k in frequencies), "elliptic block")
                for e in product(range(1-r, r), repeat=m):
                    if 0 < sum(map(abs, e)) < r:
                        check(dot(e, frequencies) % q != 0, ("resonance", m, q, e))
                for b in product(range((r+1)//2), repeat=m):
                    degree = 2*sum(b)
                    if not 4 <= degree < r:
                        continue
                    average = {}
                    for powers in product(*(range(2*j+1) for j in b)):
                        e = tuple(2*(k-j) for k, j in zip(powers, b))
                        if dot(e, frequencies) % q == 0:
                            mass = F(1, 2**degree)
                            for k, j in zip(powers, b):
                                mass *= comb(2*j, k)
                            average[powers] = mass
                    target = F(1)
                    for j in b:
                        target *= F(comb(2*j, j), 4**j)
                    check(average == {b: target} and target > 0, "diagonal average")

    base, shifted = hexagon_return(F(0)), hexagon_return(F(1))
    key = (3, 3, 0, 0)
    c0, c1 = (pair[0].c[key] for pair in (base, shifted))
    check(c0 != c1, "wall coefficient acts on cubic return")
    quartic = -c0/(c1-c0)
    for diff in hexagon_return(quartic):
        check(diff.c and {key[0] for key in diff.c} == {5}, "full hexagon return order")
    print("PASS  cyclic averages and exact bivariate six-hit return, quartic", quartic)


def check_time_and_rate():
    # Dyadic sum for the reciprocal stopping time with the C(1+u)^2/L^2 bound normalized to C=1.
    for j in range(1, 24):
        L = 2**j
        value = F(4, L**2) + F(1, L)
        for i in range(j):
            value += F((1+2**(i+1))**2, L**2*(1+2**i))
        check(value <= F(16, L), "averaged charge cutoff")
        check(F(L, (2*L**4)**3) <= F(1, L**11), "threshold summation")
    # Model orders and powers only. This does not evaluate the universal N.
    for L in range(2, 30):
        inputs = [(q*q+1, 2*q+7, 4*L.bit_length()+q) for q in range(1, L+1)]
        log2_frequency = 4*max(n*(p+3)*r for n, p, r in inputs)
        for n, p, r in inputs:
            check(F(log2_frequency, 4*n)-p*r >= 3*r, "inverse-rate exponent")
    # A hypothetical n(q)=2^q at frequency 2^q makes the gain tend to one.
    check(F(100, 4*2**100) < F(1, 10**25), "log-time stress test")
    for d in range(2, 50):
        K = 2*d+50
        check(F(K+1, 2)-F(d, 4)-5-1 > 12, "residual margin after Duhamel")
    print("PASS  dyadic cost, rate inversion on models, degeneracy stress, error margins")


def check_two_hit_test():
    # At a=b=0 the first-order two-hit model has transverse differentials
    # dP1=(0,I), dP2=(-I,I), du0=(I,0).  Their last rows vanish.
    for m in range(1, 9):
        basis = [tuple(int(j == k) for j in range(2*m)) for k in range(2*m)]
        du, dp = basis[:m], basis[m:]
        dq = [add(dp[j], mul(-1, du[j])) for j in range(m)]
        for j in range(m):
            check(dq[j][m:] == dp[j][m:] == du[j][:m], "position rank minor")
            check(add(dq[j], du[j]) == dp[j], "linear chord closure")
        form = [[sum(du[k][i]*dp[k][j]-du[k][j]*dp[k][i] for k in range(m))
                 for j in range(2*m)] for i in range(2*m)]
        for i, j in product(range(2*m), repeat=2):
            check(form[i][j] == (int(j-i == m)-int(i-j == m)), "exterior obstruction")
    for d, q, n, A in product((2, 5, 10), (1, 2, 16), (1, 4, 40), (1, 5, 100)):
        D = 10*A+10*n+100
        k = 100+d+q+n
        p = k*((D+5)*(2*d-1)+25*q+3*A+10*n+100)
        check(A+3-D < -20 and A+n+4-D < -A-1, "box continuation margin")
        chart_and_length_bins = (D+2)*(2*d-1)+22*q+2
        slice_and_density = 2*A+2*n+8
        check(p >= k*(chart_and_length_bins+slice_and_density), "box sum")
    print("PASS  two-hit first jets and exterior form in dimensions 2 to 9, box margins")


if __name__ == "__main__":
    check_packet()
    check_chords()
    check_interpolation()
    check_time_and_rate()
    check_two_hit_test()
    check_prescribed_periods()
    print("All finite checks passed. No PDE, general jet infeasibility or novelty claim is certified.")

