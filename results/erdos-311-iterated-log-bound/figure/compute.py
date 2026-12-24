"""Exact values of delta(N), the least non-zero |1 - sum_{n in A} 1/n| over A in {1..N}, N <= 36.

Meet in the middle over all subsets, in exact integer arithmetic: with L = lcm(1..N) every
sum is an integer multiple of 1/L, and delta(N) = m/L with m the least non-zero |L - sum L/n|.
Writes delta_small.json. This is an illustration only; the proof does not use it.
"""
import json
import math
import os
import sys

import numpy as np


def subset_sums(vals):
    s = np.zeros(1, dtype=np.int64)
    for v in vals:
        s = np.concatenate([s, s + v])
    return np.unique(s)


def least(N):
    L = math.lcm(*range(1, N + 1))
    # 1 itself is useless except for A = {1} and A containing 1, whose non-zero distance is
    # at least 1/N; both are covered by keeping 1 in the list.
    vals = [L // n for n in range(1, N + 1)]
    assert sum(vals) < 2 ** 62
    a, b = subset_sums(vals[0::2]), subset_sums(vals[1::2])
    best = L                                   # the empty set
    for lo in range(0, len(a), 1 << 18):
        want = L - a[lo:lo + (1 << 18)]        # look for b closest to want, but not equal
        i = np.searchsorted(b, want, side="left")
        j = np.searchsorted(b, want, side="right")
        ok = i > 0
        if ok.any():
            best = min(best, int((want[ok] - b[i[ok] - 1]).min()))
        ok = j < len(b)
        if ok.any():
            best = min(best, int((b[j[ok]] - want[ok]).min()))
    return best, L


rows = []
for N in range(1, 37):
    m, L = least(N)
    rows.append({"N": N, "m": m, "lcm": L, "minus_log_delta": math.log(L) - math.log(m)})
    print(N, m, L, round(rows[-1]["minus_log_delta"], 4), flush=True)
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "delta_small.json")
json.dump(rows, open(out, "w"), indent=0)
