"""Rebuild the 95-point 8-design from Solution.lean's rational center and test it."""
import re, sys, json
import mpmath as mp

mp.mp.dps = 50
src = open(sys.argv[1], encoding="utf8").read()
nums = [int(s) for s in re.search(r"centerData : List ℤ :=\s*\[(.*?)\]", src, re.S).group(1).split(",")]
assert len(nums) == 76
den = mp.mpf(10) ** 28
seeds = [[mp.mpf(nums[4 * k + j]) / den for j in range(4)] for k in range(19)]

zeta = mp.exp(2j * mp.pi / 5)
pts = []           # (x0, x1, x2, x3) real coords, z = x0 + i x1, w = x2 + i x3
orbit = []
for k, s in enumerate(seeds):
    z, w = mp.mpc(s[0], s[1]), mp.mpc(s[2], s[3])
    for m in range(5):
        zz, ww = z * zeta ** m, w * zeta ** m
        pts.append([zz.real, zz.imag, ww.real, ww.imag])
        orbit.append(k)
N = len(pts)
norm_err = max(abs(mp.fsum(c * c for c in p) - 1) for p in pts)
mind = min(mp.sqrt(mp.fsum((a - b) ** 2 for a, b in zip(pts[i], pts[j])))
           for i in range(N) for j in range(i + 1, N))

# Chebyshev U_k(<x,y>) is the S^3 zonal harmonic; normalised G_k = U_k / (k+1).
# A_k = (1/N^2) sum_{x,y} G_k(<x,y>) >= 0, and = 0 for k = 1..t iff X is a t-design.
K = 16
A = [mp.mpf(0)] * (K + 1)
for i in range(N):
    for j in range(N):
        t = mp.fsum(a * b for a, b in zip(pts[i], pts[j]))
        t = max(min(t, mp.mpf(1)), mp.mpf(-1))
        u_prev, u = mp.mpf(1), 2 * t       # U_0, U_1
        A[0] += 1
        A[1] += u / 2
        for k in range(2, K + 1):
            u_prev, u = u, 2 * t * u - u_prev
            A[k] += u / (k + 1)
A = [a / N ** 2 for a in A]

r2 = [s[0] ** 2 + s[1] ** 2 for s in seeds]
out = {
    "points": [[float(c) for c in p] for p in pts],
    "orbit": orbit,
    "seed_r2": [float(v) for v in r2],
    "A": [float(a) for a in A],
    "A_str": [mp.nstr(a, 5) for a in A],
    "norm_err": mp.nstr(norm_err, 3),
    "min_dist": mp.nstr(mind, 8),
}
json.dump(out, open(sys.argv[2], "w"), indent=1)
print("N", N, "norm_err", out["norm_err"], "min chord", out["min_dist"])
for k, a in enumerate(out["A_str"]):
    print(k, a)
print("seed |z|^2 sorted", sorted(round(float(v), 4) for v in r2))
