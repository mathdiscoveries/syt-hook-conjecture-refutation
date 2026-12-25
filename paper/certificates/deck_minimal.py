#!/usr/bin/env python3
"""Exhaustively find the least length S(k) at which two distinct binary words
share a k-deck (the number of occurrences of every length-k subsequence).

For each length n = k, k+1, ... all 2^n words are hashed by their k-deck until
two collide; the first colliding pair is printed. Exact integer arithmetic.
Run: python3 certificates/deck_minimal.py -k 3 4 5
"""
# Standard Library
import argparse
from itertools import product


def deck(word, pats):
    out = []
    for pat in pats:
        k = len(pat)
        dp = [1] + [0] * k
        for ch in word:
            for j in range(k, 0, -1):
                if pat[j - 1] == ch:
                    dp[j] += dp[j - 1]
        out.append(dp[k])
    return tuple(out)


def least_length(k):
    pats = [''.join(p) for p in product('01', repeat=k)]
    n = k
    while True:
        seen = {}
        for w in product('01', repeat=n):
            d = deck(w, pats)
            if d in seen:
                return n, ''.join(seen[d]), ''.join(w)
            seen[d] = w
        n += 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('-k', '--k', type=int, nargs='+', default=[3, 4, 5])
    a = ap.parse_args()
    for k in a.k:
        n, u, v = least_length(k)
        print(f'S({k}) = {n}: first pair {u} {v}')


if __name__ == '__main__':
    main()
