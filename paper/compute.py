#!/usr/bin/env python3
"""Hermetic exact-arithmetic verifier for syt-hook-conjecture-refutation.

Uses integer arithmetic exclusively (zero floating-point operations). Independently
replays bare jeu de taquin deletions, hook F-weights, binary s-decks, Thue-Morse
doubling, two-row ballot deletion, abstract top-part separation Q_4, small-n
exhaustive non-vacuity checks, exact Hook Length Formula state-space counts, and
trust-boundary claim tallies, emitting every computed value via ouropen_emit.
"""

from __future__ import annotations

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
import math
import os
import pathlib
import re
import sys

try:
    from ouropen_emit import Emitter
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from ouropen_emit import Emitter

ROOT = pathlib.Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Bare jeu de taquin on English-notation SYTs (tuples of tuples of ints)
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def jdt_delete(
    tab: tuple[tuple[int, ...], ...],
    entry: int,
) -> tuple[tuple[int, ...], ...]:
    grid = [list(row) for row in tab]
    r0 = c0 = -1
    for r, row in enumerate(grid):
        for c, v in enumerate(row):
            if v == entry:
                r0, c0 = r, c
                break
        if r0 >= 0:
            break
    if r0 < 0:
        raise ValueError(f'entry {entry} not in tableau')

    r, c = r0, c0
    while True:
        has_right = c + 1 < len(grid[r])
        has_down = r + 1 < len(grid) and c < len(grid[r + 1])
        if not has_right and not has_down:
            grid[r].pop(c)
            if not grid[r]:
                grid.pop(r)
            break
        if has_right and (not has_down or grid[r][c + 1] < grid[r + 1][c]):
            grid[r][c] = grid[r][c + 1]
            c += 1
        else:
            grid[r][c] = grid[r + 1][c]
            r += 1

    return tuple(
        tuple(v - 1 if v > entry else v for v in row) for row in grid
    )


def minor_set_dp(
    tab: tuple[tuple[int, ...], ...],
    k: int,
) -> set[tuple[tuple[int, ...], ...]]:
    n = sum(len(row) for row in tab)
    if not (0 <= k <= n):
        raise ValueError(f'invalid k={k} for n={n}')
    cur = {tab}
    for step in range(k):
        m = n - step
        nxt = set()
        for t in cur:
            for e in range(1, m + 1):
                nxt.add(jdt_delete(t, e))
        cur = nxt
    return cur


def minor_multiset_dp(
    tab: tuple[tuple[int, ...], ...],
    k: int,
) -> Counter:
    n = sum(len(row) for row in tab)
    if not (0 <= k <= n):
        raise ValueError(f'invalid k={k} for n={n}')
    cur = Counter({tab: 1})
    for step in range(k):
        m = n - step
        nxt: Counter = Counter()
        for t, mult in cur.items():
            for e in range(1, m + 1):
                nxt[jdt_delete(t, e)] += mult
        cur = nxt
    return cur


def subset_minor_multiset(
    tab: tuple[tuple[int, ...], ...],
    k: int,
) -> Counter:
    n = sum(len(row) for row in tab)
    if not (0 <= k <= n):
        raise ValueError(f'invalid k={k} for n={n}')
    out: Counter = Counter()
    for sub in combinations(range(1, n + 1), k):
        t = tab
        for e in reversed(sub):
            t = jdt_delete(t, e)
        out[t] += 1
    return out


# ---------------------------------------------------------------------------
# Encodings: hook words, ballot words, SYT enumerator, binary decks
# ---------------------------------------------------------------------------

def hook_from_word(w: str) -> tuple[tuple[int, ...], ...]:
    row0 = [1]
    extra_rows = []
    for i, ch in enumerate(w, start=2):
        if ch == 'R':
            row0.append(i)
        elif ch == 'C':
            extra_rows.append((i,))
        else:
            raise ValueError(f'bad hook letter {ch!r}')
    return (tuple(row0),) + tuple(extra_rows)


def ballot_from_word(w: str) -> tuple[tuple[int, ...], ...]:
    r0, r1 = [], []
    for i, ch in enumerate(w, start=1):
        if ch == 'T':
            r0.append(i)
        elif ch == 'B':
            r1.append(i)
        else:
            raise ValueError(f'bad ballot letter {ch!r}')
        if len(r0) < len(r1):
            raise ValueError(f'non-ballot prefix in {w!r}')
    return (tuple(r0), tuple(r1)) if r1 else (tuple(r0),)


def all_syt(
    n: int,
    max_rows: int | None = None,
) -> list[tuple[tuple[int, ...], ...]]:
    tabs: list[tuple[tuple[int, ...], ...]] = [()]
    for e in range(1, n + 1):
        nxt = []
        for t in tabs:
            for r in range(len(t)):
                if r == 0 or len(t[r]) < len(t[r - 1]):
                    rows = list(t)
                    rows[r] = rows[r] + (e,)
                    nxt.append(tuple(rows))
            if max_rows is None or len(t) < max_rows:
                nxt.append(t + ((e,),))
        tabs = nxt
    return tabs


@lru_cache(maxsize=None)
def subseq_count(x: str, u: str) -> int:
    m = len(u)
    dp = [0] * (m + 1)
    dp[0] = 1
    for ch in x:
        for j in range(m, 0, -1):
            if ch == u[j - 1]:
                dp[j] += dp[j - 1]
    return dp[m]


def f_weight(x: str, u: str) -> int:
    if len(u) < 1:
        raise ValueError('u must be nonempty')
    return sum(
        (i + 1) * subseq_count(x[i + 1:], u[1:])
        for i, ch in enumerate(x)
        if ch == u[0]
    )


def same_s_deck(a: str, b: str, s: int) -> bool:
    if len(a) != len(b):
        return False
    for u_tup in product('RC', repeat=s):
        u = ''.join(u_tup)
        if subseq_count(a, u) != subseq_count(b, u):
            return False
    return True


def thue_morse(j: int) -> tuple[str, str]:
    a, b = 'R', 'C'
    for _ in range(j):
        a, b = a + b, b + a
    return a, b


# ---------------------------------------------------------------------------
# Abstract top-part operator Q_J (Lemma 18) for k = 3, n = 14 verification
# ---------------------------------------------------------------------------

def _top_slide(
    lam: tuple[int, ...],
    marks: list[tuple[int, int]],
    hole: tuple[int, int],
) -> tuple[tuple[int, ...], tuple[tuple[int, int], ...]]:
    r, c = hole
    lam_l = list(lam)
    marks_l = list(marks)
    pos_to_idx = {cell: idx for idx, cell in enumerate(marks_l)}
    while True:
        right = (r, c + 1) if c + 1 < lam_l[r] else None
        down = (r + 1, c) if r + 1 < len(lam_l) and c < lam_l[r + 1] else None
        rm = pos_to_idx.get(right) if right is not None else None
        dm = pos_to_idx.get(down) if down is not None else None
        if rm is None and dm is None:
            lam_l[r] -= 1
            if lam_l[r] == 0:
                lam_l.pop(r)
            break
        if rm is not None and (dm is None or rm < dm):
            del pos_to_idx[right]
            marks_l[rm] = (r, c)
            pos_to_idx[(r, c)] = rm
            r, c = right
        else:
            del pos_to_idx[down]
            marks_l[dm] = (r, c)
            pos_to_idx[(r, c)] = dm
            r, c = down
    return tuple(lam_l), tuple(marks_l)


def top_step_q(
    shape: tuple[int, ...],
    marks: tuple[tuple[int, int], ...],
    k: int,
) -> set[tuple[tuple[int, ...], tuple[tuple[int, int], ...]]]:
    m_keep = len(marks) - k
    states = {(shape, marks)}
    for _ in range(k):
        nxt = set()
        for lam, mk in states:
            mk_set = set(mk)
            for i, cell in enumerate(mk):
                rem = list(mk[:i] + mk[i + 1:])
                nxt.add(_top_slide(lam, rem, cell))
            for r, rlen in enumerate(lam):
                for c in range(rlen):
                    if (r, c) in mk_set:
                        continue
                    right_unm = (c + 1 < rlen) and ((r, c + 1) not in mk_set)
                    down_unm = (
                        r + 1 < len(lam)
                        and c < lam[r + 1]
                        and ((r + 1, c) not in mk_set)
                    )
                    if not right_unm and not down_unm:
                        nxt.add(_top_slide(lam, list(mk), (r, c)))
        states = nxt
    return {(lam, mk[-m_keep:]) for lam, mk in states}


def removable_chains(
    mu: tuple[int, ...],
    depth: int,
) -> list[tuple[tuple[int, int], ...]]:
    if depth == 0:
        return [()]
    out = []
    for r, rlen in enumerate(mu):
        if rlen > 0 and (r + 1 == len(mu) or mu[r + 1] < rlen):
            cell = (r, rlen - 1)
            nxt_mu = list(mu)
            nxt_mu[r] -= 1
            if nxt_mu[r] == 0:
                nxt_mu.pop(r)
            for tail in removable_chains(tuple(nxt_mu), depth - 1):
                out.append(tail + (cell,))
    return out


# ---------------------------------------------------------------------------
# Exact Hook Length Formula and involution SYT counts
# ---------------------------------------------------------------------------

def involution_count(n: int) -> int:
    a, b = 1, 1
    for m in range(2, n + 1):
        a, b = b, b + (m - 1) * a
    return b if n >= 1 else 1


def partitions_at_most(n: int, rows: int, top: int | None = None):
    top = n if top is None else top
    if n == 0:
        yield ()
        return
    if rows == 0:
        return
    for first in range(min(n, top), 0, -1):
        for rest in partitions_at_most(n - first, rows - 1, first):
            yield (first,) + rest


def syt_count_rows(n: int, rows: int) -> int:
    total = 0
    for lam in partitions_at_most(n, rows):
        conj = (
            [sum(1 for part in lam if part > j) for j in range(lam[0])]
            if lam else []
        )
        hooks = 1
        for i, part in enumerate(lam):
            for j in range(part):
                hooks *= part - j + conj[j] - i - 1
        total += math.factorial(n) // hooks
    return total


# ---------------------------------------------------------------------------
# Witness words and OEIS A335892 equal-s-deck pairs
# ---------------------------------------------------------------------------

W_K8_A = 'RRCCRCCCRRC'
W_K8_B = 'CCCRRCRCCCR'
W_K3_N10_A = 'TTBBTBTTBT'
W_K3_N10_B = 'TBTBTBTTBT'
W_K4_N12_A = 'TTBBTBTTBTBT'
W_K4_N12_B = 'TBTBTBTTBTBT'
MU_K3_N14 = (4, 4, 3, 2)

OEIS_PAIRS = {
    3: ('RCCRRRC', 'CRRRCCR'),
    4: ('CRRCCRCCCRRC', 'RCCCRRCRCCCR'),
    5: ('RCCCCRRRCCCCCRRC', 'CRRCCCCCRRRCCCCR'),
    6: ('RCCRRRRRCCCRRRRCRRRCCCRRRRRCCR', 'CRRRRCCCRRRRRCRCCRRRRRCCCRRRRC'),
}


def verify_box1_verbatim() -> None:
    """Execute the Section 1 Python witness box verbatim."""
    from itertools import product as prod
    from math import comb
    sc = lambda a, b: 1 if not b else sum(sc(a[i+1:], b[1:])
        for i, c in enumerate(a) if c == b[0])
    F = lambda x, u: sum((i + 1) * sc(x[i+1:], u[1:])
        for i, c in enumerate(x) if c == u[0])
    w1, w2 = "RRCCRCCCRRC", "CCCRRCRCCCR"
    U = [u for L in (1, 2, 3) for u in prod("RC", repeat=L)]
    assert all(F(w1, u) == F(w2, u) for u in U)
    assert sum(F(w1, u) for u in U if len(u)==3) == comb(12, 8)


def main() -> None:
    verify_box1_verbatim()
    em = Emitter()

    # 1. Trust-boundary claim counts & module tally
    tb = json.loads((ROOT / 'trust-boundary.json').read_text(encoding='utf-8'))
    claims = tb['claims']
    proved = [c for c in claims if c['tier'] != 'open']
    main_proved = [c for c in proved if c['in_main']]
    main_lean = sum(1 for c in main_proved if c['tier'] == 'lean_kernel')
    main_cert = sum(1 for c in main_proved if c['tier'] == 'cert_only')
    all_lean = sum(1 for c in proved if c['tier'] == 'lean_kernel')
    closure_hashes = tb.get('lean', {}).get('closure_hashes', {})
    lean_modules = sum(
        1 for k in closure_hashes
        if k.endswith('.lean') and not k.endswith('VerifyDraft4.lean')
    )
    em.emit('main_lean_ratio', main_lean, ratio=(main_lean, len(main_proved)))
    em.emit('all_lean_ratio', all_lean, ratio=(all_lean, len(proved)))
    em.emit('main_cert_count', main_cert)
    em.emit('lean_modules', lean_modules)
    em.check(
        'trust_manifest_tallies',
        (main_lean, len(main_proved), all_lean, len(proved), main_cert, lean_modules)
        == (9, 13, 17, 21, 4, 60),
    )

    # 2. Theorem 1 (k = 8, n = 12) F-weights, bare jeu de taquin, and 1-letter padding
    all_words_123 = [
        ''.join(t) for L in (1, 2, 3) for t in product('RC', repeat=L)
    ]
    fw_map_a = {u: f_weight(W_K8_A, u) for u in all_words_123}
    fw_map_b = {u: f_weight(W_K8_B, u) for u in all_words_123}
    assert fw_map_a == fw_map_b

    for u in ('R', 'C', 'RR', 'RC', 'CR', 'CC',
              'RRR', 'CRR', 'RRC', 'RCR', 'RCC', 'CCC', 'CRC', 'CCR'):
        em.emit(f'f_{u}', fw_map_a[u])

    words3 = [u for u in all_words_123 if len(u) == 3]
    k8_n_minors = sum(1 for u in words3 if fw_map_a[u] > 0)
    k8_subset_sum = sum(fw_map_a[u] for u in words3)
    k8_seq_sum = math.factorial(8) * k8_subset_sum
    assert k8_subset_sum == math.comb(12, 8)
    assert k8_seq_sum == math.perm(12, 8)

    t1, t2 = hook_from_word(W_K8_A), hook_from_word(W_K8_B)
    assert t1 != t2
    mm1 = minor_multiset_dp(t1, 8)
    mm2 = minor_multiset_dp(t2, 8)
    sm1 = subset_minor_multiset(t1, 8)
    sm2 = subset_minor_multiset(t2, 8)
    assert mm1 == mm2 and sum(mm1.values()) == k8_seq_sum and len(mm1) == k8_n_minors
    assert sm1 == sm2 and sum(sm1.values()) == k8_subset_sum

    for p in ('R', 'C'):
        wa, wb = W_K8_A + p, W_K8_B + p
        assert wa != wb
        for u in words3:
            assert f_weight(wa, u) == f_weight(wb, u)

    em.emit('k8_n_minors', k8_n_minors)
    em.emit('k8_subset_sum', k8_subset_sum)
    em.emit('k8_seq_sum', k8_seq_sum)
    em.check(
        'thm1_bare_jdt_and_padding',
        mm1 == mm2 and sm1 == sm2 and k8_subset_sum == 495 and k8_seq_sum == 19958400,
    )

    # 3. Theorem 2: OEIS A335892 equal-s-deck pairs & Thue-Morse doubling
    oeis_ok = True
    for s, (a, b) in sorted(OEIS_PAIRS.items()):
        L = len(a)
        k_onset = L - s
        ok = (a != b and len(b) == L and same_s_deck(a, b, s))
        oeis_ok = oeis_ok and ok
        em.emit(f'oeis_L{s}', L)
        em.emit(f'oeis_k{s}', k_onset)

    tm_ok = True
    for j in range(1, 6):
        aj, bj = thue_morse(j)
        L = len(aj)
        ok = (aj != bj and len(bj) == L == (1 << j) and same_s_deck(aj, bj, j))
        tm_ok = tm_ok and ok
        em.emit(f'tm_L{j}', L)

    em.check('thm2_oeis_and_thue_morse_decks', oeis_ok and tm_ok)

    # 4. Theorem 3: Two-row block family |S_k| for k = 2..6 via bare jeu de taquin
    block_ok = True
    for k in range(2, 7):
        w1 = 'T' * (k + 1) + 'B' * (k - 1) + 'T' * (k - 1)
        w2 = 'T' * (k + 1) + 'B' * k + 'T' * (k - 2)
        b1, b2 = ballot_from_word(w1), ballot_from_word(w2)
        m1, m2 = minor_set_dp(b1, k), minor_set_dp(b2, k)
        expected_sz = (k + 4) * (k - 1) // 2
        block_ok = block_ok and (b1 != b2 and m1 == m2 and len(m1) == expected_sz)
        em.emit(f'sk_{k}', len(m1))
    em.check('thm3_block_family_bare_jdt', block_ok)

    # 5. Theorems 4 & 6: k=3 n=10, k=3 n=14 Q_4 branches, k=4 n=12
    s10a = minor_set_dp(ballot_from_word(W_K3_N10_A), 3)
    s10b = minor_set_dp(ballot_from_word(W_K3_N10_B), 3)
    assert s10a == s10b
    k3_n10_common = len(s10a)

    chains = removable_chains(MU_K3_N14, 3)
    q4_sep_ok = True
    for ch in chains:
        qa = top_step_q((4, 4, 4, 2), ch + ((2, 3),), 3)
        qb = top_step_q((4, 4, 3, 3), ch + ((3, 2),), 3)
        q4_sep_ok = q4_sep_ok and (qa != qb)
    k3_n14_branches = len(chains)

    s12a = minor_set_dp(ballot_from_word(W_K4_N12_A), 4)
    s12b = minor_set_dp(ballot_from_word(W_K4_N12_B), 4)
    assert s12a == s12b
    k4_n12_common = len(s12a)

    em.emit('k3_n10_common', k3_n10_common)
    em.emit('k3_n14_branches', k3_n14_branches)
    em.emit('k4_n12_common', k4_n12_common)
    em.check(
        'thm4_thm6_and_q4_replay',
        q4_sep_ok and k3_n10_common == 22 and k3_n14_branches == 22 and k4_n12_common == 51,
    )

    # 6. Non-vacuity exhaustive replay: M_1 on YT(5) and M_2 on YT_2(8)
    tabs_yt5 = all_syt(5)
    seen_yt5 = {frozenset(minor_set_dp(t, 1)) for t in tabs_yt5}
    tabs_yt2_8 = all_syt(8, max_rows=2)
    seen_yt2_8 = {frozenset(minor_set_dp(t, 2)) for t in tabs_yt2_8}
    em.emit('yt5_count', len(tabs_yt5))
    em.emit('yt2_8_count', len(tabs_yt2_8))
    em.check(
        'nonvacuity_yt5_yt2_8',
        len(seen_yt5) == len(tabs_yt5) == 26 and len(seen_yt2_8) == len(tabs_yt2_8) == 70,
    )

    # 7. Exact combinatorial state-space sizes (involution recurrence & Hook Length Formula)
    yt11 = involution_count(11)
    yt13 = involution_count(13)
    yt14 = involution_count(14)
    yt17 = involution_count(17)
    yt2_18 = syt_count_rows(18, 2)
    yt2_20 = syt_count_rows(20, 2)
    yt2_21 = syt_count_rows(21, 2)
    yt2_23 = syt_count_rows(23, 2)
    yt2_24 = syt_count_rows(24, 2)
    em.emit('yt11_count', yt11)
    em.emit('yt13_count', yt13)
    em.emit('yt14_count', yt14)
    em.emit('yt17_count', yt17)
    em.emit('yt2_18_count', yt2_18)
    em.emit('yt2_20_count', yt2_20)
    em.emit('yt2_21_count', yt2_21)
    em.emit('yt2_23_count', yt2_23)
    em.emit('yt2_24_count', yt2_24)
    em.check(
        'combinatorial_state_space_counts',
        (yt11, yt13, yt14, yt17, yt2_18, yt2_20, yt2_21, yt2_23, yt2_24)
        == (35696, 568504, 2390480, 211799312, 48620, 184756, 352716, 1352078, 2704156),
    )

    # 8. Archived C certificate replay cross-reads (.out files pinned in trust-boundary.json)
    enum11_txt = (ROOT / 'certificates/replay_enum_n11.out').read_text(encoding='utf-8')
    fam_txt = (ROOT / 'certificates/ck_fam.out').read_text(encoding='utf-8')
    m_k5n8 = re.search(r'^k=5 n=8 .*?groups_ge2=(\d+)', enum11_txt, re.M)
    m_k3n6 = re.search(r'^k=3 n=6 .*?tableaux_in_classes=(\d+)', enum11_txt, re.M)
    m_k3n8 = re.search(r'^k=3 n=8 .*?classes_ge2=(\d+)', enum11_txt, re.M)
    m_k4n5 = re.search(r'^k=4 n=5 .*?tableaux_in_classes=(\d+)', enum11_txt, re.M)
    m_k7f3 = re.search(r'^k=7 n=20 .*?F3:equal\|M_k\|=(\d+)', fam_txt, re.M)
    assert all((m_k5n8, m_k3n6, m_k3n8, m_k4n5, m_k7f3))
    c_m5n8 = int(m_k5n8.group(1))
    c_m3n6 = int(m_k3n6.group(1))
    c_m3n8 = int(m_k3n8.group(1))
    c_m4n5 = int(m_k4n5.group(1))
    c_m7f3 = int(m_k7f3.group(1))
    em.emit('cert_m5_n8_mset_groups', c_m5n8)
    em.emit('cert_m3_n6_tabs', c_m3n6)
    em.emit('cert_m3_n8_classes', c_m3n8)
    em.emit('cert_m4_n5_tabs', c_m4n5)
    em.emit('cert_m7_f3_size', c_m7f3)
    em.check(
        'archived_cert_crossreads',
        (c_m5n8, c_m3n6, c_m3n8, c_m4n5, c_m7f3) == (71, 70, 39, 26, 57),
    )

    em.save()
    print(
        f'compute.py: {len(em.values)} values, {len(em.checks)} checks VERIFIED'
    )


if __name__ == '__main__':
    main()
