#!/usr/bin/env python3
"""Offline numerical and algebraic checks for the two-term Weyl laws. Python 3.8+, no packages.

These tests cannot prove the dynamical or microlocal theorems. Checks stay live
under -O. The frequency cutoff is inclusive, away from roots in radial tests.
"""
from fractions import Fraction as F
from math import (atan, atan2, ceil, comb, cos, exp, factorial, gamma,
                  isqrt, pi, sin, sqrt)
from cmath import atan as catan, exp as cexp, sqrt as csqrt
from time import perf_counter


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def near(a, b, label, eps=2e-11):
    require(abs(a-b) <= eps * max(1., abs(a), abs(b)), (label, a, b))


# Store q*pi**p exactly, with q rational. Each entry is (denominator, -p)
# for the volume coefficient. The unsigned surface coefficient is a[d-1]/4.
TABLE = ((1, 0), (1, 1), (4, 1), (6, 2), (32, 2), (60, 3),
         (384, 3), (840, 4), (6144, 4), (15120, 5), (122880, 5))
SURFACE = (4, 16, 24, 128, 240, 1536, 3360, 24576, 60480)


def gamma_half(n):
    """Gamma(n/2) as rational factor and exponent of sqrt(pi)."""
    k, odd = divmod(n, 2)
    if odd:
        return F(factorial(2*k), 4**k * factorial(k)), 1
    return F(factorial(k-1)), 0


def omega(d):
    return pi**(d/2) / gamma(1+d/2)


def a(d):
    den, power = TABLE[d]
    return 1 / (den * pi**power)


def b(d):
    return a(d-1) / 4


def constants():
    print(" d      volume a_d       boundary b_d (unsigned)")
    for d in range(11):
        q, p = gamma_half(d+2)
        den, power = TABLE[d]
        require((q * 2**d, d+p) == (den, 2*power), ('gamma', d))
        near(a(d), omega(d)/(2*pi)**d, 'volume normalized', 1.e-15)
        if d < 2:
            continue
        prev, k = TABLE[d-2]
        require((den, power) == (2*d*prev, k+1), ('volume recursion', d))
        t, j = gamma_half(d+1)
        bd = SURFACE[d-2]
        require((t * 2**(d+1), d-1+j) == (bd, 2*(d//2)), ('boundary', d))
        require(bd == 4*TABLE[d-1][0], ('quarter', d))
        # Exact hemisphere factors |S^d|/2 * a_d, |S^(d-1)| * b_d.
        r, h = gamma_half(d)
        require(F(1, den)/t == F(1, factorial(d)) and d+1-j == 2*power,
                ('hemisphere volume', d))
        require(F(2, bd)/r == F(1, 2*factorial(d-1)) and d-h == 2*(d//2),
                ('equator', d))
        # Co-closed k-forms plus exact k-forms give the full mixed heat rank.
        def choose(n, i):
            return comb(n, i) if 0 <= i <= n else 0
        def co(i):
            return choose(d-2, i)-choose(d-2, i-1)
        for i in range(d+1):
            require(co(i) + co(i-1) == choose(d-1, i)-choose(d-1, i-1),
                    ('Hodge subtraction', d, i))
        require(co(1) == d-3, ('transverse', d))
        # The mixed traction identity on the unit ball, dividing all energies by volume.
        # Rotation in a coordinate plane, then the field u=x.
        mu, lam = F(5, 3), F(2, 7)
        require(-4*mu == -2*mu*F(2, d)*d, ('FD curvature', d))
        require(2*mu*d+lam*d*d-(lam+2*mu)*d*d == -2*mu*(d-1)*d,
                ('DF curvature', d))
        print('%2d  1/(%6d pi^%d)   1/(%5d pi^%d)' % (d, den, power, bd, d//2))


def radial(x, d, extra=0):
    """Per angular degree D, N, Robin(11/8) radial counts for a unit ball.

    Miller recurrence for J_{l+(d-2)/2}, up to a common nonzero factor.
    Consecutive orders interlace, so a sign change adds one Dirichlet
    zero. The logarithmic derivative decreases between its poles.
    """
    alpha = (d-2)/2
    top = ceil(x)
    stop = top + 56 + extra
    vals = [0.] * (stop+2)
    vals[stop] = 1.
    for ell in range(stop, 0, -1):
        vals[ell-1] = 2*(ell+alpha)*vals[ell]/x - vals[ell+1]
    count = 0
    for ell in range(top, -1, -1):
        p, q = vals[ell:ell+2]
        require(abs(p) > 1.e-10*abs(q), ('near Dirichlet pole', x, d, ell))
        count += int(p*q < 0)
        f = ell - x*q/p
        require(min(abs(f), abs(f+1.375)) > 1.e-9, ('near Robin root', x, d, ell))
        yield ell, (count, count + int(f < 0), count + int(f < -1.375))


def ball(x, d, extra=0):
    total = [0, 0, 0]
    half = [0, 0]
    for ell, counts in radial(x, d, extra):
        mult = 2*ell+1 if d == 3 else 1 + int(ell != 0)
        for i, n in enumerate(counts):
            total[i] += mult*n
        # Odd/even under reflection across the equator in R^3.
        if d == 3:
            for i in (0, 1):
                half[i] += (ell+i)*counts[i]
    return tuple(total), tuple(half)


def cylinder(x, height=1.75):
    total = [0, 0]
    for k in range(int(x*height/pi)+1):
        radial_frequency = sqrt(x*x - (k*pi/height)**2)
        disk, _ = ball(radial_frequency, 2)
        if k:
            total[0] += disk[0]
        total[1] += disk[1]
    return tuple(total)


def cubes(x, dmax):
    """Exact count via convolution of the 1-D square indicators on [0,1]^d."""
    cap = int((x/pi)**2)
    out = {}
    for lower in (1, 0):
        ways = [1] + [0]*cap
        for d in range(1, dmax+1):
            fresh = [0]*(cap+1)
            for j in range(lower, isqrt(cap)+1):
                s = j*j
                for i in range(cap-s+1):
                    fresh[i+s] += ways[i]
            ways = fresh
            out[d, lower] = sum(ways)
    for d in range(2, dmax+1):
        # Choose the support of a nonnegative lattice point.
        require(out[d, 0] == 1+sum(comb(d, i)*out[i, 1] for i in range(1, d+1)),
                ('cube faces', x, d))
        yield d, (out[d, 1], out[d, 0])


def hemispheres():
    # Unit round hemisphere in S^d. The jump does not disappear at boundary order.
    for d in range(2, 11):
        k = 10000
        x = sqrt(k*(k+d-1))
        for s in (-1, 1):
            m = k+d-(s == -1)
            after, before = comb(m, d), comb(m-1, d)
            jump = comb(m-1, d-1)
            require(after-before == jump, ('parity multiplicity', d, s))
            center = x**d/factorial(d) + s*x**(d-1)/(2*factorial(d-1))
            unit = x**(d-1)/factorial(d-1)
            near((after-center)/unit, .5, 'post-jump', .002)
            near((before-center)/unit, -.5, 'pre-jump', .002)
    print('Round hemispheres d=2..10: opposite one-sided residuals at degree 10000.')


def interval_root(m, sigma, length):
    lo, hi = m*pi/length, (m+1)*pi/length
    for _ in range(64):
        k = (lo+hi)/2
        if k*length < m*pi+2*atan(sigma/k):
            lo = k
        else:
            hi = k
    return (lo+hi)/2


def robin():
    # Opposite outward normals. Robin with equal positive coefficients.
    for length in (.75, 2.):
        for sigma in (.25, 1.375, 3.):
            prev = -1.
            for m in (0, 1, 3, 12, 84, 1024):
                k = interval_root(m, sigma, length)
                q = m*pi/length
                require(prev < k and q < k < (m+1)*pi/length, ('bracket', m))
                near(((sigma**2-k*k)*sin(k*length)+2*sigma*k*cos(k*length))
                     / (sigma**2+k*k), 0., 'Robin determinant')
                near((k-q)*(k+q), 2*(k+q)*atan(sigma/k)/length, 'shift', 2.e-8)
                prev = k
            near(k*k-q*q, 4*sigma/length, 'high mode', 3.e-6)
    # On the ball sigma=-l annihilates the harmonic solid of degree l.
    for ell in range(8):
        for d in range(2, 11):
            require(ell*(ell-1)+(d-1)*ell == ell*(ell+d-2), 'harmonic')
            # Compare 12 nonconstant series coefficients of the determinant.
            # Normalize r^(-alpha) J_nu(k*r) to leading power r^ell.
            nu = ell + F(d-2, 2)
            low = high = F(1)
            for n in range(1, 13):
                low /= -4*n*(nu+n)
                require(2*n*low == -high/(2*(nu+1)), ('Robin order', d, ell, n))
                high /= -4*n*(nu+1+n)
    # A genuine signed Robin example: opposite coefficients at the two ends.
    # u'=a*u at both ends gives exp(a*x) and positive modes n*pi/L.
    for c in (-2.25, .75):
        length = 1.25
        for j in range(1, 41):
            k = j*pi/length
            near(-k*sin(k*length)+c*cos(k*length),
                 c*(cos(k*length)+c*sin(k*length)/k), 'opposite Robin')
        norm2 = (exp(2*c*length)-1)/(2*c)
        energy = c*c*norm2 + c - c*exp(2*c*length)
        near(energy/norm2, -c*c, 'negative mode')
    print('Robin determinants, shifts and harmonic thresholds: passed.')


def continuous_phase():
    """Lift arg(iR) on the unit-energy semicircle, including both endpoints."""
    steps = 2500
    largest = 0.
    for m in range(1, 17):
        modes = [cexp(2j*pi*j/m) for j in range(1, m)]
        previous = None
        for i in range(steps+1):
            angle = i*pi/(2*steps)
            r, k = (0., 1.) if i == steps else (cos(angle), sin(angle))
            roots = [csqrt(r*r-mode) for mode in modes]
            value = -1j
            for root in roots:
                value *= (root-1j*k)/(root+1j*k)
            near(abs(value), 1., 'unit reflection')
            if previous is None:
                lifted = atan2(value.imag, value.real)
                near(lifted, -pi/2, 'threshold phase')
                near(lifted/(2*pi), -.25, 'threshold shift')
            else:
                ratio = value/previous
                increment = atan2(ratio.imag, ratio.real)
                require(abs(increment) < pi/4, ('phase sampling', m, i))
                lifted += increment
            previous = value
            expected = -pi/2 - 2*sum(catan(k/root).real for root in roots)
            largest = max(largest, abs(lifted-expected))
            require(abs(lifted-expected) < 2e-11, ('continuous phase', m, i))
        near(lifted/(2*pi), -m/4, ('normal-incidence shift', m))
    print('Unwrapped phases m=1..16, largest discrepancy %.3g radians.' % largest)


def ball_center():
    # Strip a common factor pi at frequency k*pi. Accumulate individual
    # normalized radial masses independently of the cubic sum formula.
    count = F(0)
    for k in range(1, 1001):
        left = count
        count += F(k*k, 2)
        leading = F(k**3, 6)
        for side, value in ((-1, left), (1, count)):
            require(value-leading == side*F(k*k, 4)+F(k, 12),
                    ('ball center one-sided remainder', k, side))
        require(count-left == F(k*k, 2), ('ball center jump', k))
    print('Exact one-sided values and jumps at the center of the unit three-ball passed.')


def loop_differentials():
    """Differentiate actual impacts in a unit ball, including the last projection."""
    def dot(a, b):
        return sum(u*v for u, v in zip(a, b))

    def plus(a, b, scale=1):
        return tuple(u+scale*v for u, v in zip(a, b))

    for dim in (2, 3, 4):
        zero = (F(0),)*dim
        basis = [tuple(F(i == j) for i in range(dim)) for j in range(dim)]
        for a, b in ((F(1), F(0)), (F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))):
            v = (a, b) + zero[2:]
            length = F(1, 3)
            x0 = plus(basis[0], v, -length)
            require(dot(x0, x0) < 1, 'interior source')
            tangents = [(-b, a)+zero[2:]]+basis[2:]
            initial = [(e, zero) for e in basis]+[(zero, e) for e in tangents]
            p, u = x0, v
            variations = [(dx, dv, F(0)) for dx, dv in initial]
            nonzero_correction = False
            for q in range(1, 7):
                hit = plus(p, u, length)
                incidence = dot(hit, u)
                after = plus(u, hit, -2*incidence)
                require(dot(hit, hit) == 1 and incidence == a and dot(after, after) == 1,
                        ('transverse hit', dim, q))
                gap = plus(x0, hit, -1)
                s = dot(gap, after)
                defect = plus(plus(hit, after, s), x0, -1)
                require(dot(defect, after) == 0, 'last projection')
                if b == 0 and q == 1:
                    require(after == plus(zero, v, -1) and defect == zero and s > 0,
                            'one-hit retracing loop')
                updated, columns = [], []
                for (dx, dv), (dp, du, total) in zip(initial, variations):
                    free = plus(dp, du, length)
                    dl = -dot(hit, free)/incidence
                    dhit = plus(free, u, dl)
                    da = dot(dhit, u)+dot(hit, du)
                    dout = plus(plus(du, hit, -2*da), dhit, -2*incidence)
                    require(dot(hit, dhit) == dot(after, dout) == 0, 'linearized constraints')
                    ds = dot(plus(dx, dhit, -1), after)+dot(gap, dout)
                    dF = plus(plus(plus(dhit, dx, -1), after, ds), dout, s)
                    correction = dot(defect, dout)
                    nonzero_correction |= correction != 0
                    require(total+dl+ds == dot(plus(after, v, -1), dx)-correction,
                            ('length one-form', dim, q))
                    updated.append((dhit, dout, total+dl))
                    columns.append((dx, plus(dout, dv, -1), dF, dout))
                for dx, dw, df, du in columns:
                    for dx2, dw2, df2, du2 in columns:
                        require(dot(dw, dx2)-dot(dw2, dx) == dot(df, du2)-dot(df2, du),
                                ('loop two-form', dim, q))
                p, u, length, variations = hit, after, 2*a, updated
            require(b == 0 or nonzero_correction, 'off-loop correction was never exercised')
    print('Rational first variations and exterior two-forms in ball dimensions 2..4 passed.')


def polyharmonic():
    for m in range(1, 9):
        for r in (.03, .37, .81, .996):
            k = sqrt(1-r*r)
            roots = [csqrt(r*r-cexp(2j*pi*j/m)) for j in range(1, m)]
            z = [-k, k] + [1j*t for t in roots]
            w = []
            for i, v in enumerate(z):
                near((r*r+v*v)**m, 1, 'normal root')
                prod = 1.
                for j, u in enumerate(z):
                    if j != i:
                        prod *= (v-u)
                w.append(1/prod)
            for power in range(m):
                near(sum(v**power*c for v, c in zip(z, w)), 0., 'clamped jets')
            phase = -sum(catan(k/t).real for t in roots)
            near(w[1]/w[0], -cexp(2j*phase), 'reflection')
            if m == 2:
                near(phase, -.5*atan2(sqrt(1-r**4), r*r), 'plate phase')
    for d in range(2, 11):
        # r^2=cos(t), after integration by parts.
        n = 4096
        val = sum(cos((i+.5)*pi/(2*n))**((d-1)/2) for i in range(n))/n
        near(val, gamma((d+1)/4)/(sqrt(pi)*gamma((d+3)/4)), 'clamped plate', 5e-7)
    print('Clamped orders 2..16 and plate coefficient: passed.')


# Independent reference from real-root bracketing using SciPy J_nu and J'_nu,
# and a sum over *radial* roots for the cylinder, in contrast to cylinder().
REFERENCE = {
    40.375: ((391,429,425), (4241,5106,5031), (2024,2660), (5563,6675)),
    120.375: ((3564,3681,3681), (119520,127029,127029), (58871,64435), (157012,166981)),
    240.375: ((14322,14567,14565), (968207,997084,997084),
              (480520,502185), (1269670,1309387))
}


def benchmark():
    print('Numerical counts and (N - volume term)/(unsigned boundary term)')
    print('columns D,N and where present Robin with sigma=11/8')
    def report(name, d, x, volume, area, values, tol):
        scaled = [(v-a(d)*volume*x**d)/(b(d)*area*x**(d-1)) for v in values]
        print('%-10s %7.3f  %-32s %s' % (
            name, x, ' '.join(map(str, values)), ' '.join('%+.4f'%v for v in scaled)))
        for v, expectation in zip(scaled, (-1, 1, 1)):
            near(v, expectation, name, tol)
    for x, ref in REFERENCE.items():
        disk, _ = ball(x, 2)
        solid, half = ball(x, 3)
        tube = cylinder(x)
        require((disk, solid, half, tube) == ref, (x, disk, solid, half, tube, ref))
        for d in (2, 3):
            require(ball(x, d, 24) == ball(x, d), ('Miller depth', d, x))
        eps = .25 if x < 100 else (.12 if x < 200 else .07)
        report('disk', 2, x, pi, 2*pi, disk, eps)
        report('ball', 3, x, 4*pi/3, 4*pi, solid, eps)
        report('half-ball', 3, x, 2*pi/3, 3*pi, half, eps)
        report('cylinder', 3, x, 1.75*pi, 5.5*pi, tube, eps)
    for x in (70.375, 164.375):
        grid = dict(cubes(x, 4))
        for d, counts in grid.items():
            report('cube d='+str(d), d, x, 1, 2*d, counts, .25 if x < 100 else .13)
        # Two modes if all three indices are positive, one if exactly two.
        maxwell = 2*grid[3][0] + 3*grid[2][0]
        # Independently count by axial frequency using the two
        # square lattice sectors (Dirichlet and nonconstant Neumann).
        direct = grid[2][0]
        cap = int((x/pi)**2)
        for k in range(1, isqrt(cap)+1):
            r2 = cap-k*k
            direct += sum(isqrt(r2-i*i) for i in range(1, isqrt(r2)+1))
            direct += sum(isqrt(r2-i*i)+1 for i in range(isqrt(r2)+1))-1
        require(maxwell == direct, 'cavity polarizations')
        scaled = (maxwell-2*a(3)*x**3)/(6*b(3)*x**2)
        require(abs(scaled) < .15, ('Maxwell', scaled))
        print('PEC cube   %7.3f  %d   scaled surface residual %+.4f' % (x, maxwell, scaled))


def main():
    start = perf_counter()
    constants()
    robin()
    polyharmonic()
    continuous_phase()
    ball_center()
    loop_differentials()
    benchmark()
    hemispheres()
    print('PASS (%.3f seconds). Finite checks only.' % (perf_counter()-start))


if __name__ == '__main__':
    main()
