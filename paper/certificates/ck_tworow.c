/* ck_tworow.c : the checker's exhaustive classes of the tableaux with at
 * most two rows under M_K (Theorem 8 of the attack unit's report).
 *
 * Written from the definition, without reading the attack unit's sources.
 * A tableau with at most two rows and m <= 26 entries is a mask: bit e-1 is
 * set when the entry e is in the bottom row.  A deletion is done by jeu de
 * taquin on the two rows themselves (not by the word rule of Lemma 7).
 * For the target size t = N - K, M_j(T) for T of size t + j is a row of
 * bits over the tableaux of size t:  M_j(T) = union over e of M_(j-1)(T-e).
 *
 * usage: ck_tworow K N OUT [PARTS PART HASHFILE]
 *   classes of YT_2(N) under M_K, written to OUT as "class |M_K| word"
 *   (word in the letters a = top row, b = bottom row).
 *   With PARTS > 1 only the slice PART of the target tableaux is used and a
 *   128-bit value per tableau of size N is combined into HASHFILE (created
 *   by PART 0, updated by the later parts); after the last part, tableaux
 *   with equal combined values are listed in OUT as candidates (equal sets
 *   always give equal values, so no class is missed).
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MM 27
static uint32_t *words[MM];
static int32_t *idx[MM];
static uint32_t cnt[MM];

static inline uint64_t mix(uint64_t x)
{
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static void gen(int m, int pos, uint32_t mask, int h, uint32_t *out,
                uint32_t *n)
{
    if (pos == m) {
        out[(*n)++] = mask;
        return;
    }
    gen(m, pos + 1, mask, h + 1, out, n);
    if (h > 0)
        gen(m, pos + 1, mask | ((uint32_t)1 << pos), h - 1, out, n);
}

typedef struct {
    int top[MM], bot[MM], p, q;
    int col[MM + 1]; /* column of the entry e */
} Rows;

static inline void rows_of(uint32_t mask, int m, Rows *R)
{
    R->p = R->q = 0;
    for (int e = 1; e <= m; e++) {
        if (mask >> (e - 1) & 1) {
            R->col[e] = R->q;
            R->bot[R->q++] = e;
        } else {
            R->col[e] = R->p;
            R->top[R->p++] = e;
        }
    }
}

/* the mask of T - e, by jeu de taquin on the two rows */
static inline uint32_t del_mask(uint32_t mask, int e, const Rows *R)
{
    if (!(mask >> (e - 1) & 1)) {
        int c = R->col[e];
        for (;;) {
            int rex = c + 1 < R->p, bex = c < R->q;
            if (!rex && !bex)
                break;
            if (bex && (!rex || R->bot[c] < R->top[c + 1])) {
                /* the entry below moves up; the hole then runs right along
                 * the bottom row, where no cell lies below it */
                mask &= ~((uint32_t)1 << (R->bot[c] - 1));
                break;
            }
            c++;
        }
    }
    uint32_t low = mask & (((uint32_t)1 << (e - 1)) - 1);
    uint32_t high = (e >= 32) ? 0 : (mask >> e);
    return low | (high << (e - 1));
}

typedef struct {
    uint64_t h1, h2;
    uint32_t i;
} HRec;

static int cmp_hrec(const void *a, const void *b)
{
    const HRec *x = a, *y = b;
    if (x->h1 != y->h1)
        return x->h1 < y->h1 ? -1 : 1;
    if (x->h2 != y->h2)
        return x->h2 < y->h2 ? -1 : 1;
    return x->i < y->i ? -1 : (x->i > y->i);
}

static int K, N, T0, W;
static uint32_t lo, hi; /* slice of the target indices */

/* the row of bits of M_j(T) for the tableau with this mask, size m = T0+j */
static void row_bits(uint32_t mask, int m, const uint64_t *prev,
                     uint64_t *buf)
{
    Rows R;
    rows_of(mask, m, &R);
    memset(buf, 0, (size_t)W * 8);
    for (int e = 1; e <= m; e++) {
        int32_t c = idx[m - 1][del_mask(mask, e, &R)];
        assert(c >= 0);
        if (m - 1 == T0) {
            if ((uint32_t)c >= lo && (uint32_t)c < hi) {
                uint32_t b = (uint32_t)c - lo;
                buf[b >> 6] |= (uint64_t)1 << (b & 63);
            }
        } else {
            const uint64_t *p = prev + (size_t)c * W;
            for (int w = 0; w < W; w++)
                buf[w] |= p[w];
        }
    }
}

static void word_of(uint32_t mask, int m, char *w)
{
    for (int e = 1; e <= m; e++)
        w[e - 1] = (mask >> (e - 1) & 1) ? 'b' : 'a';
    w[m] = 0;
}

int main(int argc, char **argv)
{
    if (argc != 4 && argc != 7) {
        fprintf(stderr, "usage: ck_tworow K N OUT [PARTS PART HASHFILE]\n");
        return 2;
    }
    K = atoi(argv[1]);
    N = atoi(argv[2]);
    T0 = N - K;
    assert(K >= 1 && T0 >= 1 && N <= 26);
    int parts = 1, part = 0;
    const char *hashfile = NULL;
    if (argc == 7) {
        parts = atoi(argv[4]);
        part = atoi(argv[5]);
        hashfile = argv[6];
    }
    clock_t t0 = clock();
    for (int m = T0; m <= N; m++) {
        uint32_t cap = 1;
        /* C(m, floor(m/2)) ballot words */
        {
            uint64_t c = 1;
            for (int i = 1; i <= m / 2; i++)
                c = c * (uint64_t)(m - m / 2 + i) / (uint64_t)i;
            cap = (uint32_t)c;
        }
        words[m] = malloc((size_t)cap * 4);
        cnt[m] = 0;
        gen(m, 0, 0, 0, words[m], &cnt[m]);
        assert(cnt[m] == cap);
        idx[m] = malloc(((size_t)1 << m) * 4);
        memset(idx[m], 0xff, ((size_t)1 << m) * 4);
        for (uint32_t i = 0; i < cnt[m]; i++)
            idx[m][words[m][i]] = (int32_t)i;
    }
    lo = (uint32_t)((uint64_t)cnt[T0] * (uint64_t)part / (uint64_t)parts);
    hi = (uint32_t)((uint64_t)cnt[T0] * (uint64_t)(part + 1) /
                    (uint64_t)parts);
    W = (int)((hi - lo + 63) / 64);
    if (W == 0)
        W = 1;
    uint64_t *prev = NULL, *buf = malloc((size_t)W * 8);
    for (int m = T0 + 1; m < N; m++) {
        uint64_t *cur = malloc((size_t)cnt[m] * W * 8);
        assert(cur);
        for (uint32_t i = 0; i < cnt[m]; i++)
            row_bits(words[m][i], m, prev, cur + (size_t)i * W);
        free(prev);
        prev = cur;
    }
    HRec *hr = malloc((size_t)cnt[N] * sizeof(HRec));
    for (uint32_t i = 0; i < cnt[N]; i++) {
        row_bits(words[N][i], N, prev, buf);
        uint64_t h1 = 0x243F6A8885A308D3ULL + (uint64_t)part,
                 h2 = 0x13198A2E03707344ULL;
        for (int w = 0; w < W; w++) {
            uint64_t x = buf[w];
            h1 = h1 * 0x9E3779B97F4A7C15ULL + mix(x + (uint64_t)w);
            h2 = (h2 ^ mix(x ^ ((uint64_t)w * 0xD6E8FEB86659FD93ULL))) *
                 0xA24BAED4963EE407ULL;
        }
        hr[i].h1 = h1;
        hr[i].h2 = h2;
        hr[i].i = i;
    }
    if (parts > 1) {
        /* combine with the earlier parts */
        uint64_t *acc = malloc((size_t)cnt[N] * 16);
        if (part == 0) {
            memset(acc, 0, (size_t)cnt[N] * 16);
        } else {
            FILE *f = fopen(hashfile, "rb");
            assert(f);
            size_t got = fread(acc, 16, cnt[N], f);
            assert(got == cnt[N]);
            fclose(f);
        }
        for (uint32_t i = 0; i < cnt[N]; i++) {
            acc[2 * i] = mix(acc[2 * i] ^ hr[i].h1) + hr[i].h2;
            acc[2 * i + 1] = mix(acc[2 * i + 1] + hr[i].h2) ^ (hr[i].h1 << 1);
            hr[i].h1 = acc[2 * i];
            hr[i].h2 = acc[2 * i + 1];
        }
        FILE *f = fopen(hashfile, "wb");
        fwrite(acc, 16, cnt[N], f);
        fclose(f);
        free(acc);
        if (part < parts - 1) {
            printf("k=%d n=%d part %d of %d done: words=%u slice=[%u,%u) "
                   "cpu=%.2f\n",
                   K, N, part, parts, cnt[N], lo, hi,
                   (double)(clock() - t0) / CLOCKS_PER_SEC);
            return 0;
        }
    }
    qsort(hr, cnt[N], sizeof(HRec), cmp_hrec);
    FILE *fo = fopen(argv[3], "w");
    long ncls = 0, ntab = 0, runs = 0;
    char wd[40];
    for (uint32_t a = 0; a < cnt[N];) {
        uint32_t b = a + 1;
        while (b < cnt[N] && hr[b].h1 == hr[a].h1 && hr[b].h2 == hr[a].h2)
            b++;
        if (b - a >= 2) {
            runs++;
            if (parts > 1) {
                /* candidates only: the exact comparison is done elsewhere */
                ncls++;
                ntab += b - a;
                for (uint32_t z = a; z < b; z++) {
                    word_of(words[N][hr[z].i], N, wd);
                    fprintf(fo, "%ld 0 %s\n", ncls, wd);
                }
            } else {
                uint32_t len = b - a;
                uint64_t *tmp = malloc((size_t)len * W * 8);
                int *grp = malloc(len * sizeof(int));
                for (uint32_t q = 0; q < len; q++) {
                    row_bits(words[N][hr[a + q].i], N, prev,
                             tmp + (size_t)q * W);
                    grp[q] = -1;
                }
                for (uint32_t q = 0; q < len; q++) {
                    if (grp[q] >= 0)
                        continue;
                    grp[q] = (int)q;
                    int members = 1;
                    for (uint32_t r = q + 1; r < len; r++)
                        if (grp[r] < 0 &&
                            !memcmp(tmp + (size_t)q * W, tmp + (size_t)r * W,
                                    (size_t)W * 8)) {
                            grp[r] = (int)q;
                            members++;
                        }
                    if (members >= 2) {
                        int nb = 0;
                        ncls++;
                        ntab += members;
                        for (int w = 0; w < W; w++)
                            nb += __builtin_popcountll(tmp[(size_t)q * W + w]);
                        for (uint32_t r = q; r < len; r++)
                            if (grp[r] == (int)q) {
                                word_of(words[N][hr[a + r].i], N, wd);
                                fprintf(fo, "%ld %d %s\n", ncls, nb, wd);
                            }
                    }
                }
                free(tmp);
                free(grp);
            }
        }
        a = b;
    }
    fclose(fo);
    printf("k=%d n=%d two-row tableaux=%u target size=%d (%u tableaux) "
           "parts=%d: %s=%ld tableaux_in_them=%ld cpu=%.2f\n",
           K, N, cnt[N], T0, cnt[T0], parts,
           parts > 1 ? "groups_with_equal_combined_values" : "classes_ge2",
           ncls, ntab, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
