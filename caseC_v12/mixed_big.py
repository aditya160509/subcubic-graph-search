#!/usr/bin/env python3
"""C12-1 scale-up (GitHub): larger far-decoration walls and tubes. Usage: python3 -I mixed_big.py <seed>"""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mixed_hosts as mh
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); tot = [0, 0, 0]
for (r, s) in ((30, 3), (40, 3), (50, 3), (40, 5)):
    x = mh.run(mh.subdivided_wall(r, s, rng), f"subdiv wall r={r} s={s} +matching", rng); tot = [a + b for a, b in zip(tot, x)]
for (c, L, lam) in ((24, 300, 100), (32, 400, 200)):
    x = mh.run(mh.tube(c, L, lam, rng), f"tube c={c} L={L} exits 1/{lam}", rng); tot = [a + b for a, b in zip(tot, x)]
print("totals configs/met/verified:", tot); print("ASSERTS PASSED")
