"""Independent check of design95.txt (standard library only): for every monomial
x0^a0 x1^a1 x2^a2 x3^a3 of total degree <= 8, compare its average over the 95 points
with its exact average over the unit sphere S^3, and report the norms and the
minimum distance between points. Usage: python3 check_design95.py [design95.txt]"""
import itertools, sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
getcontext().prec = 60
P = [[D(v) for v in l.split()[2:]] for l in open(sys.argv[1] if len(sys.argv) > 1 else "design95.txt") if not l.startswith("#")]
def dfact(n): return 1 if n <= 0 else n * dfact(n - 2)
def sphere_avg(a):  # exact average of x^a over S^3 in R^4
    if any(e % 2 for e in a): return Q(0)
    num = 1
    for e in a: num *= dfact(e - 1)
    den = 1
    for k in range(sum(a) // 2): den *= 4 + 2 * k
    return Q(num, den)
err = max(abs(sum(p[0]**a[0] * p[1]**a[1] * p[2]**a[2] * p[3]**a[3] for p in P) / len(P)
              - D(sphere_avg(a).numerator) / D(sphere_avg(a).denominator))
          for a in itertools.product(range(9), repeat=4) if sum(a) <= 8)
print("points:", len(P))
print("max | ||x||^2 - 1 |:", max(abs(sum(v * v for v in p) - 1) for p in P))
print("max monomial moment error (degree <= 8):", err)
print("min distance:", min(sum((u - v)**2 for u, v in zip(p, q)).sqrt() for p, q in itertools.combinations(P, 2)))
