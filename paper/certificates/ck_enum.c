/* ck_enum.c : the checker's exhaustive computation of the classes of YT(n)
 * under M_k (sets, compared exactly) and under mM_k (multisets; an exact
 * 128-bit weighted sum per tableau, and exact count vectors for the groups
 * with equal sums).
 *
 * Written from the definition (Erickson et al., Section 2), without reading
 * the attack unit's sources.
 *
 * A tableau with m <= 16 entries is its rows-word, 4 bits per entry (the
 * row of the entry e in bits 4(e-1)..4e-1).  All tableaux of every size
 * m <= NMAX are listed, and child[m][i*m + e-1] is the index of T - e.
 * For a target size t, M_j(T) for T of size t + j is a set of tableaux of
 * size t, held as a row of bits:  M_j(T) = union over e of M_(j-1)(T - e).
 *
 * usage: ck_enum NMAX PREFIX t:jmin:jmax [t:jmin:jmax ...]
 *   for each task and each j in jmin..jmax with t + j <= NMAX it reports
 *   (k, n) = (j, t + j) and writes the set classes to PREFIX_k<k>_n<n>.txt
 *   and one pair of each multiset class to PREFIX_mset_k<k>_n<n>.txt
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NMM 16
typedef unsigned __int128 u128;

static const uint32_t FN[17] = {1,      1,      2,       4,       10,     26,
                                76,     232,    764,     2620,    9496,   35696,
                                140152, 568504, 2390480, 10349536, 46206736};
static int NMAX;
static uint64_t *keys[NMM + 1];
static uint32_t *child[NMM + 1];
static uint32_t *htab[NMM + 1];
static uint32_t hmask[NMM + 1];

static inline uint64_t mix(uint64_t x)
{
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static uint64_t *ek;
static uint32_t ec;
static int em;
static int rl[20];

static void rec(int e, uint64_t key, int nrows)
{
    if (e > em) {
        ek[ec++] = key;
        return;
    }
    for (int r = 0; r <= nrows; r++) {
        if (r == nrows) {
            rl[r] = 1;
            rec(e + 1, key | ((uint64_t)r << (4 * (e - 1))), nrows + 1);
            rl[r] = 0;
        } else if (r == 0 || rl[r] < rl[r - 1]) {
            rl[r]++;
            rec(e + 1, key | ((uint64_t)r << (4 * (e - 1))), nrows);
            rl[r]--;
        }
    }
}

static inline uint32_t lookup(int m, uint64_t key)
{
    uint32_t p = (uint32_t)mix(key) & hmask[m];
    for (;;) {
        uint32_t i = htab[m][p];
        assert(i != 0xffffffffu);
        if (keys[m][i] == key)
            return i;
        p = (p + 1) & hmask[m];
    }
}

typedef struct {
    uint8_t g[16][17];
    int len[17];
    int nr;
    uint8_t pr[17], pc[17];
} Grid;

static inline void unpack(uint64_t key, int m, Grid *G)
{
    G->nr = 0;
    for (int r = 0; r < 17; r++)
        G->len[r] = 0;
    for (int e = 1; e <= m; e++) {
        int r = (int)((key >> (4 * (e - 1))) & 15);
        G->pr[e] = (uint8_t)r;
        G->pc[e] = (uint8_t)G->len[r];
        G->g[r][G->len[r]++] = (uint8_t)e;
        if (r + 1 > G->nr)
            G->nr = r + 1;
    }
}

/* the rows-word of T - e */
static inline uint64_t del_key(uint64_t key, int e, const Grid *G)
{
    int r = G->pr[e], c = G->pc[e];
    for (;;) {
        int rex = c + 1 < G->len[r];
        int bex = (r + 1 < G->nr) && c < G->len[r + 1];
        if (!rex && !bex)
            break;
        if (!bex || (rex && G->g[r][c + 1] < G->g[r + 1][c])) {
            c++;
        } else {
            int v = G->g[r + 1][c];
            key -= (uint64_t)1 << (4 * (v - 1));
            r++;
        }
    }
    int sh = 4 * (e - 1);
    uint64_t low = sh ? (key & (((uint64_t)1 << sh) - 1)) : 0;
    uint64_t high = (sh + 4 >= 64) ? 0 : (key >> (sh + 4));
    return low | (high << sh);
}

static void word_of(uint64_t key, int m, char *w)
{
    for (int e = 1; e <= m; e++)
        w[e - 1] = (char)('a' + ((key >> (4 * (e - 1))) & 15));
    w[m] = 0;
}

typedef struct {
    uint64_t h1, h2;
    uint32_t idx;
} HRec;

static int cmp_hrec(const void *a, const void *b)
{
    const HRec *x = a, *y = b;
    if (x->h1 != y->h1)
        return x->h1 < y->h1 ? -1 : 1;
    if (x->h2 != y->h2)
        return x->h2 < y->h2 ? -1 : 1;
    return x->idx < y->idx ? -1 : (x->idx > y->idx);
}

static int cmpW;
static uint64_t *cmpbuf;
static int cmp_rows(const void *a, const void *b)
{
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    int c = memcmp(cmpbuf + (size_t)x * cmpW, cmpbuf + (size_t)y * cmpW,
                   (size_t)cmpW * 8);
    return c ? c : (x < y ? -1 : (x > y));
}

/* the row of bits of M_j(T), T = tableau i of size m = t + j */
static inline void row_bits(int m, uint32_t i, int j, int W,
                            const uint64_t *prev, uint64_t *buf)
{
    const uint32_t *ch = child[m] + (size_t)i * m;
    memset(buf, 0, (size_t)W * 8);
    if (j == 1) {
        for (int e = 0; e < m; e++)
            buf[ch[e] >> 6] |= (uint64_t)1 << (ch[e] & 63);
    } else {
        for (int e = 0; e < m; e++) {
            const uint64_t *p = prev + (size_t)ch[e] * W;
            for (int w = 0; w < W; w++)
                buf[w] |= p[w];
        }
    }
}

/* exact multiset of T (tableau i of size m) after j deletions: counts over
 * the tableaux of size m - j, in mc[m - j] on the touched entries */
static uint64_t *mc[NMM + 1];
static uint32_t *tch[NMM + 1];
static uint32_t ntch[NMM + 1];

static void exact_mset(int m, uint32_t i, int j)
{
    for (int l = m - j; l <= m; l++) {
        for (uint32_t q = 0; q < ntch[l]; q++)
            mc[l][tch[l][q]] = 0;
        ntch[l] = 0;
    }
    mc[m][i] = 1;
    tch[m][ntch[m]++] = i;
    for (int l = m; l > m - j; l--) {
        for (uint32_t q = 0; q < ntch[l]; q++) {
            uint32_t x = tch[l][q];
            uint64_t c = mc[l][x];
            const uint32_t *ch = child[l] + (size_t)x * l;
            for (int e = 0; e < l; e++) {
                if (mc[l - 1][ch[e]] == 0)
                    tch[l - 1][ntch[l - 1]++] = ch[e];
                mc[l - 1][ch[e]] += c;
            }
        }
    }
}

static int cmp_u32(const void *a, const void *b)
{
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return x < y ? -1 : (x > y);
}

static void run_task(int t, int jmin, int jmax, const char *prefix)
{
    int W = (int)((FN[t] + 63) / 64);
    uint64_t *prev = NULL;
    u128 *wprev = malloc((size_t)FN[t] * sizeof(u128));
    for (uint32_t i = 0; i < FN[t]; i++) {
        uint64_t a = mix(keys[t][i] ^ 0x5851f42d4c957f2dULL);
        uint64_t b = mix(keys[t][i] + 0x14057b7ef767814fULL);
        wprev[i] = ((u128)a << 23) ^ (u128)b; /* below 2^87: no overflow */
    }
    uint64_t *buf = malloc((size_t)W * 8);
    for (int j = 1; j <= jmax; j++) {
        int m = t + j;
        if (m > NMAX)
            break;
        clock_t t0 = clock();
        uint32_t cnt = FN[m];
        int store = (j < jmax && m < NMAX);
        uint64_t *cur = NULL;
        if (store) {
            size_t bytes = (size_t)cnt * W * 8;
            if (bytes > (size_t)1500 << 20) {
                printf("skip t=%d from j=%d: %zu MB for the level\n", t, j + 1,
                       bytes >> 20);
                store = 0;
                jmax = j;
            } else {
                cur = malloc(bytes);
                assert(cur);
            }
        }
        HRec *hr = malloc((size_t)cnt * sizeof(HRec));
        u128 *wcur = malloc((size_t)cnt * sizeof(u128));
        for (uint32_t i = 0; i < cnt; i++) {
            row_bits(m, i, j, W, prev, buf);
            uint64_t h1 = 0x243F6A8885A308D3ULL, h2 = 0x13198A2E03707344ULL;
            for (int w = 0; w < W; w++) {
                uint64_t x = buf[w];
                h1 = h1 * 0x9E3779B97F4A7C15ULL + mix(x + (uint64_t)w);
                h2 = (h2 ^ mix(x ^ ((uint64_t)w * 0xD6E8FEB86659FD93ULL))) *
                     0xA24BAED4963EE407ULL;
            }
            hr[i].h1 = h1;
            hr[i].h2 = h2;
            hr[i].idx = i;
            if (store)
                memcpy(cur + (size_t)i * W, buf, (size_t)W * 8);
            const uint32_t *ch = child[m] + (size_t)i * m;
            u128 s = 0;
            for (int e = 0; e < m; e++)
                s += wprev[ch[e]];
            wcur[i] = s;
        }
        if (j >= jmin) {
            /* set classes, exactly */
            qsort(hr, cnt, sizeof(HRec), cmp_hrec);
            long ncls = 0, ntab = 0, maxsz = 0, hashruns = 0;
            FILE *fo = NULL;
            char fn[512], w1[20];
            if (prefix) {
                snprintf(fn, sizeof fn, "%s_k%d_n%d.txt", prefix, j, m);
                fo = fopen(fn, "w");
            }
            for (uint32_t a = 0; a < cnt;) {
                uint32_t b = a + 1;
                while (b < cnt && hr[b].h1 == hr[a].h1 && hr[b].h2 == hr[a].h2)
                    b++;
                if (b - a >= 2) {
                    uint32_t len = b - a;
                    hashruns++;
                    uint64_t *tmp = malloc((size_t)len * W * 8);
                    uint32_t *ord = malloc((size_t)len * 4);
                    for (uint32_t q = 0; q < len; q++) {
                        row_bits(m, hr[a + q].idx, j, W, prev,
                                 tmp + (size_t)q * W);
                        ord[q] = q;
                    }
                    cmpbuf = tmp;
                    cmpW = W;
                    qsort(ord, len, 4, cmp_rows);
                    for (uint32_t x = 0; x < len;) {
                        uint32_t y = x + 1;
                        while (y < len &&
                               !memcmp(tmp + (size_t)ord[x] * W,
                                       tmp + (size_t)ord[y] * W, (size_t)W * 8))
                            y++;
                        if (y - x >= 2) {
                            ncls++;
                            ntab += y - x;
                            if ((long)(y - x) > maxsz)
                                maxsz = y - x;
                            if (fo) {
                                int nb = 0;
                                for (int w = 0; w < W; w++)
                                    nb += __builtin_popcountll(
                                        tmp[(size_t)ord[x] * W + w]);
                                for (uint32_t z = x; z < y; z++) {
                                    word_of(keys[m][hr[a + ord[z]].idx], m, w1);
                                    fprintf(fo, "%ld %d %s\n", ncls, nb, w1);
                                }
                            }
                        }
                        x = y;
                    }
                    free(tmp);
                    free(ord);
                }
                a = b;
            }
            if (fo)
                fclose(fo);
            /* multiset classes: groups with equal weighted sums, then exact */
            HRec *wr = malloc((size_t)cnt * sizeof(HRec));
            for (uint32_t i = 0; i < cnt; i++) {
                wr[i].h1 = (uint64_t)(wcur[i] >> 64);
                wr[i].h2 = (uint64_t)wcur[i];
                wr[i].idx = i;
            }
            qsort(wr, cnt, sizeof(HRec), cmp_hrec);
            long mcls = 0, mtab = 0, mexact = 0, mbad = 0;
            long members = 0;
            for (uint32_t a = 0; a < cnt;) {
                uint32_t b = a + 1;
                while (b < cnt && wr[b].h1 == wr[a].h1 && wr[b].h2 == wr[a].h2)
                    b++;
                if (b - a >= 2) {
                    mcls++;
                    mtab += b - a;
                }
                a = b;
            }
            FILE *fm = NULL;
            if (prefix && mcls) {
                snprintf(fn, sizeof fn, "%s_mset_k%d_n%d.txt", prefix, j, m);
                fm = fopen(fn, "w");
            }
            int do_exact = (mtab <= 60000);
            for (uint32_t a = 0; a < cnt;) {
                uint32_t b = a + 1;
                while (b < cnt && wr[b].h1 == wr[a].h1 && wr[b].h2 == wr[a].h2)
                    b++;
                if (b - a >= 2) {
                    if (fm) {
                        char w2[20];
                        word_of(keys[m][wr[a].idx], m, w1);
                        word_of(keys[m][wr[a + 1].idx], m, w2);
                        fprintf(fm, "%u %s %s\n", b - a, w1, w2);
                    }
                    if (do_exact) {
                        /* exact count vectors of every member */
                        uint32_t n0 = 0, *i0 = NULL;
                        uint64_t *c0 = NULL;
                        for (uint32_t q = a; q < b; q++) {
                            exact_mset(m, wr[q].idx, j);
                            members++;
                            uint32_t nn = ntch[t];
                            qsort(tch[t], nn, 4, cmp_u32);
                            if (q == a) {
                                n0 = nn;
                                i0 = malloc((size_t)nn * 4);
                                c0 = malloc((size_t)nn * 8);
                                for (uint32_t z = 0; z < nn; z++) {
                                    i0[z] = tch[t][z];
                                    c0[z] = mc[t][tch[t][z]];
                                }
                            } else {
                                int same = (nn == n0);
                                for (uint32_t z = 0; same && z < nn; z++)
                                    if (i0[z] != tch[t][z] ||
                                        c0[z] != mc[t][tch[t][z]])
                                        same = 0;
                                if (!same)
                                    mbad++;
                            }
                        }
                        free(i0);
                        free(c0);
                        mexact++;
                    }
                }
                a = b;
            }
            if (fm)
                fclose(fm);
            printf("k=%d n=%d tableaux=%u set: classes_ge2=%ld "
                   "tableaux_in_classes=%ld largest=%ld hash_runs=%ld | mset: "
                   "groups_ge2=%ld tableaux_in_groups=%ld exact_checked=%ld "
                   "exact_mismatch=%ld%s | cpu=%.2f\n",
                   j, m, cnt, ncls, ntab, maxsz, hashruns, mcls, mtab, mexact,
                   mbad, do_exact ? "" : " (exact check skipped: large)",
                   (double)(clock() - t0) / CLOCKS_PER_SEC);
            fflush(stdout);
            free(wr);
        }
        free(hr);
        free(prev);
        prev = cur;
        free(wprev);
        wprev = wcur;
    }
    free(prev);
    free(wprev);
    free(buf);
}

int main(int argc, char **argv)
{
    if (argc < 4) {
        fprintf(stderr, "usage: ck_enum NMAX PREFIX t:jmin:jmax ...\n");
        return 2;
    }
    NMAX = atoi(argv[1]);
    assert(NMAX >= 2 && NMAX <= 15);
    const char *prefix = strcmp(argv[2], "-") ? argv[2] : NULL;
    clock_t t0 = clock();
    for (int m = 1; m <= NMAX; m++) {
        keys[m] = malloc((size_t)FN[m] * 8);
        ek = keys[m];
        ec = 0;
        em = m;
        memset(rl, 0, sizeof rl);
        rec(1, 0, 0);
        assert(ec == FN[m]);
        uint32_t sz = 1;
        while (sz < 2 * FN[m])
            sz <<= 1;
        hmask[m] = sz - 1;
        htab[m] = malloc((size_t)sz * 4);
        memset(htab[m], 0xff, (size_t)sz * 4);
        for (uint32_t i = 0; i < FN[m]; i++) {
            uint32_t p = (uint32_t)mix(keys[m][i]) & hmask[m];
            while (htab[m][p] != 0xffffffffu)
                p = (p + 1) & hmask[m];
            htab[m][p] = i;
        }
        mc[m] = calloc(FN[m], 8);
        tch[m] = malloc((size_t)FN[m] * 4);
        ntch[m] = 0;
    }
    for (int m = 2; m <= NMAX; m++) {
        child[m] = malloc((size_t)FN[m] * m * 4);
        Grid G;
        for (uint32_t i = 0; i < FN[m]; i++) {
            unpack(keys[m][i], m, &G);
            for (int e = 1; e <= m; e++)
                child[m][(size_t)i * m + e - 1] =
                    lookup(m - 1, del_key(keys[m][i], e, &G));
        }
    }
    printf("levels 1..%d listed and one-minor tables built: cpu=%.2f\n", NMAX,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    fflush(stdout);
    for (int a = 3; a < argc; a++) {
        int t, j1, j2;
        if (sscanf(argv[a], "%d:%d:%d", &t, &j1, &j2) != 3) {
            fprintf(stderr, "bad task %s\n", argv[a]);
            return 2;
        }
        run_task(t, j1, j2, prefix);
    }
    return 0;
}
