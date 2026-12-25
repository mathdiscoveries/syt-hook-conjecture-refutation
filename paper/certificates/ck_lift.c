/* ck_lift.c : the checker's own program for Lemma 5(c) (lifting) and for
 * exact sets and multisets of k-minors of listed tableaux.
 *
 * Written from the definition, without reading the attack unit's sources.
 *
 * A tableau with n <= 25 entries is its rows-word, 5 bits per entry, in a
 * 128-bit integer.  M_k(T) is computed level by level from T itself (all
 * one-minors of the current level, duplicates merged, with the number of
 * deletion sequences that reach each minor), so the final level is the
 * exact multiset mM_k(T); its support is M_k(T).
 *
 * usage:
 *   ck_lift l K N INFILE OUTFILE [EXTRA]
 *       candidates = every S + N@c for S in INFILE (words of size N - 1,
 *       last token of each line) and every word of size N in EXTRA;
 *       classes under M_K written to OUTFILE as "class |M_K| word"
 *   ck_lift d K N INFILE OUTFILE
 *       the same for the words of size N in INFILE themselves
 *   ck_lift p K WORD1 WORD2
 *       one pair: |M_K|, the common part, set and multiset equality
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
#define RB 5
#define GM 27

static inline uint64_t mix(uint64_t x)
{
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static inline uint64_t hkey(u128 k)
{
    return mix((uint64_t)k) ^ mix((uint64_t)(k >> 64) + 0x9e3779b97f4a7c15ULL);
}

typedef struct {
    uint8_t g[GM][GM];
    int len[GM + 1];
    int nr;
    uint8_t pr[GM], pc[GM];
} Grid;

static inline void unpack(u128 key, int m, Grid *G)
{
    G->nr = 0;
    for (int r = 0; r <= GM; r++)
        G->len[r] = 0;
    for (int e = 1; e <= m; e++) {
        int r = (int)((key >> (RB * (e - 1))) & 31);
        assert(r < GM - 1);
        G->pr[e] = (uint8_t)r;
        G->pc[e] = (uint8_t)G->len[r];
        G->g[r][G->len[r]++] = (uint8_t)e;
        if (r + 1 > G->nr)
            G->nr = r + 1;
    }
}

static inline u128 del_key(u128 key, int e, const Grid *G)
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
            key -= (u128)1 << (RB * (v - 1));
            r++;
        }
    }
    int sh = RB * (e - 1);
    u128 low = sh ? (key & (((u128)1 << sh) - 1)) : 0;
    u128 high = key >> (sh + RB);
    return low | (high << sh);
}

static int parse_word(const char *w, int n, u128 *out)
{
    int len[GM + 1];
    u128 key = 0;
    if ((int)strlen(w) != n)
        return 0;
    memset(len, 0, sizeof len);
    for (int e = 1; e <= n; e++) {
        int r = w[e - 1] - 'a';
        if (r < 0 || r >= GM - 1)
            return 0;
        if (r > 0 && len[r] >= len[r - 1])
            return 0; /* not a standard tableau */
        len[r]++;
        key |= (u128)r << (RB * (e - 1));
    }
    *out = key;
    return 1;
}

static void word_of(u128 key, int m, char *w)
{
    for (int e = 1; e <= m; e++)
        w[e - 1] = (char)('a' + (int)((key >> (RB * (e - 1))) & 31));
    w[m] = 0;
}

/* a map key -> count with insertion order kept */
typedef struct {
    u128 *key;
    uint64_t *cnt;
    int *slot;
    int n, cap;
    int *tab;
    int tcap;
} Front;

static void fr_init(Front *F)
{
    F->cap = 1024;
    F->key = malloc(F->cap * sizeof(u128));
    F->cnt = malloc(F->cap * sizeof(uint64_t));
    F->slot = malloc(F->cap * sizeof(int));
    F->n = 0;
    F->tcap = 4096;
    F->tab = malloc(F->tcap * sizeof(int));
    memset(F->tab, 0xff, F->tcap * sizeof(int));
}

static void fr_clear(Front *F)
{
    for (int i = 0; i < F->n; i++)
        F->tab[F->slot[i]] = -1;
    F->n = 0;
}

static void fr_add(Front *F, u128 k, uint64_t c)
{
    if ((F->n + 1) * 2 > F->tcap) {
        int nc = F->tcap * 2;
        int *nt = malloc(nc * sizeof(int));
        memset(nt, 0xff, nc * sizeof(int));
        for (int i = 0; i < F->n; i++) {
            int p = (int)(hkey(F->key[i]) & (uint64_t)(nc - 1));
            while (nt[p] >= 0)
                p = (p + 1) & (nc - 1);
            nt[p] = i;
            F->slot[i] = p;
        }
        free(F->tab);
        F->tab = nt;
        F->tcap = nc;
    }
    int mask = F->tcap - 1;
    int p = (int)(hkey(k) & (uint64_t)mask), j;
    while ((j = F->tab[p]) >= 0) {
        if (F->key[j] == k) {
            F->cnt[j] += c;
            return;
        }
        p = (p + 1) & mask;
    }
    if (F->n == F->cap) {
        F->cap *= 2;
        F->key = realloc(F->key, F->cap * sizeof(u128));
        F->cnt = realloc(F->cnt, F->cap * sizeof(uint64_t));
        F->slot = realloc(F->slot, F->cap * sizeof(int));
    }
    F->key[F->n] = k;
    F->cnt[F->n] = c;
    F->slot[F->n] = p;
    F->tab[p] = F->n;
    F->n++;
}

static Front FA, FB;
static long ndel;

/* the multiset mM_k(T) for T of size n: returns the front holding it */
static Front *minors_of(u128 key, int n, int k)
{
    Front *cur = &FA, *nxt = &FB;
    Grid G;
    fr_clear(cur);
    fr_add(cur, key, 1);
    for (int j = 0; j < k; j++) {
        int m = n - j;
        fr_clear(nxt);
        for (int i = 0; i < cur->n; i++) {
            u128 kk = cur->key[i];
            uint64_t c = cur->cnt[i];
            unpack(kk, m, &G);
            for (int e = 1; e <= m; e++)
                fr_add(nxt, del_key(kk, e, &G), c);
            ndel += m;
        }
        Front *t = cur;
        cur = nxt;
        nxt = t;
    }
    return cur;
}

typedef struct {
    u128 k;
    uint64_t c;
} KC;

static int cmp_kc(const void *a, const void *b)
{
    const KC *x = a, *y = b;
    return x->k < y->k ? -1 : (x->k > y->k);
}

/* sorted (minor, multiplicity) list of T; the caller frees it */
static KC *sorted_minors(u128 key, int n, int k, int *cnt)
{
    Front *f = minors_of(key, n, k);
    KC *a = malloc((size_t)(f->n ? f->n : 1) * sizeof(KC));
    for (int i = 0; i < f->n; i++) {
        a[i].k = f->key[i];
        a[i].c = f->cnt[i];
    }
    qsort(a, f->n, sizeof(KC), cmp_kc);
    *cnt = f->n;
    return a;
}

typedef struct {
    uint64_t h1, h2; /* of the set */
    u128 w;          /* weighted sum over the multiset */
    u128 key;
    int size;
} Cand;

static int cmp_cand(const void *a, const void *b)
{
    const Cand *x = a, *y = b;
    if (x->h1 != y->h1)
        return x->h1 < y->h1 ? -1 : 1;
    if (x->h2 != y->h2)
        return x->h2 < y->h2 ? -1 : 1;
    return x->key < y->key ? -1 : (x->key > y->key);
}

static int cmp_u128(const void *a, const void *b)
{
    u128 x = *(const u128 *)a, y = *(const u128 *)b;
    return x < y ? -1 : (x > y);
}

static void summarize(Cand *c, u128 key, int n, int k)
{
    int cnt;
    KC *a = sorted_minors(key, n, k, &cnt);
    uint64_t h1 = 0x243F6A8885A308D3ULL, h2 = 0x13198A2E03707344ULL;
    u128 w = 0;
    for (int i = 0; i < cnt; i++) {
        uint64_t lo = (uint64_t)a[i].k, hi = (uint64_t)(a[i].k >> 64);
        h1 = h1 * 0x9E3779B97F4A7C15ULL + mix(lo + 3 * hi);
        h2 = (h2 ^ mix(lo ^ (hi * 0xD6E8FEB86659FD93ULL))) *
             0xA24BAED4963EE407ULL;
        w += (u128)a[i].c * (u128)(mix(lo ^ 0x5851f42d4c957f2dULL) ^
                                   mix(hi + 0x14057b7ef767814fULL));
    }
    c->h1 = h1;
    c->h2 = h2;
    c->w = w;
    c->key = key;
    c->size = cnt;
    free(a);
}

int main(int argc, char **argv)
{
    fr_init(&FA);
    fr_init(&FB);
    if (argc == 5 && argv[1][0] == 'p') {
        int k = atoi(argv[2]);
        int n = (int)strlen(argv[3]);
        u128 a, b;
        if (!parse_word(argv[3], n, &a) || !parse_word(argv[4], n, &b)) {
            fprintf(stderr, "bad word\n");
            return 2;
        }
        int ca, cb;
        KC *sa = sorted_minors(a, n, k, &ca);
        KC *sb = sorted_minors(b, n, k, &cb);
        int common = 0, i = 0, j = 0, mseq = (ca == cb);
        u128 ta = 0, tb = 0;
        while (i < ca && j < cb) {
            if (sa[i].k == sb[j].k) {
                common++;
                i++;
                j++;
            } else if (sa[i].k < sb[j].k)
                i++;
            else
                j++;
        }
        for (i = 0; i < ca; i++)
            ta += sa[i].c;
        for (j = 0; j < cb; j++)
            tb += sb[j].c;
        for (i = 0; mseq && i < ca; i++)
            if (sa[i].k != sb[i].k || sa[i].c != sb[i].c)
                mseq = 0;
        printf("pair k=%d n=%d distinct=%d |M_k|=%d,%d common=%d "
               "sets_equal=%d sequences=%llu,%llu multisets_equal=%d\n",
               k, n, a != b, ca, cb, common, common == ca && common == cb,
               (unsigned long long)ta, (unsigned long long)tb, mseq);
        return 0;
    }
    if (argc < 6 || (argv[1][0] != 'l' && argv[1][0] != 'd')) {
        fprintf(stderr, "usage: see the head of ck_lift.c\n");
        return 2;
    }
    int lift = argv[1][0] == 'l';
    int K = atoi(argv[2]), N = atoi(argv[3]);
    FILE *fi = fopen(argv[4], "r");
    if (!fi) {
        perror(argv[4]);
        return 2;
    }
    /* candidates, duplicates merged */
    Front C;
    fr_init(&C);
    char line[4096];
    long nin = 0;
    while (fgets(line, sizeof line, fi)) {
        char *tok = NULL, *last = NULL;
        for (tok = strtok(line, " \t\r\n"); tok; tok = strtok(NULL, " \t\r\n"))
            last = tok;
        if (!last)
            continue;
        u128 key;
        if (lift) {
            if (!parse_word(last, N - 1, &key))
                continue;
            nin++;
            Grid G;
            unpack(key, N - 1, &G);
            for (int r = 0; r <= G.nr; r++)
                if (r == 0 || G.len[r] < G.len[r - 1])
                    fr_add(&C, key | ((u128)r << (RB * (N - 1))), 1);
        } else {
            if (!parse_word(last, N, &key))
                continue;
            nin++;
            fr_add(&C, key, 1);
        }
    }
    fclose(fi);
    long nextra = 0;
    if (argc >= 7) {
        FILE *fe = fopen(argv[6], "r");
        if (!fe) {
            perror(argv[6]);
            return 2;
        }
        while (fgets(line, sizeof line, fe)) {
            for (char *tok = strtok(line, " \t\r\n"); tok;
                 tok = strtok(NULL, " \t\r\n")) {
                u128 key;
                if (parse_word(tok, N, &key)) {
                    fr_add(&C, key, 1);
                    nextra++;
                }
            }
        }
        fclose(fe);
    }
    int nc = C.n;
    Cand *cand = malloc((size_t)(nc ? nc : 1) * sizeof(Cand));
    clock_t t0 = clock();
    for (int i = 0; i < nc; i++)
        summarize(&cand[i], C.key[i], N, K);
    qsort(cand, nc, sizeof(Cand), cmp_cand);
    FILE *fo = fopen(argv[5], "w");
    long ncls = 0, ntab = 0, eqw_classes = 0, eqw_pairs_exact = 0;
    char w[40];
    for (int a = 0; a < nc;) {
        int b = a + 1;
        while (b < nc && cand[b].h1 == cand[a].h1 && cand[b].h2 == cand[a].h2)
            b++;
        if (b - a >= 2) {
            /* exact partition of the run */
            int len = b - a;
            KC **arr = malloc(len * sizeof(KC *));
            int *cnts = malloc(len * sizeof(int));
            int *grp = malloc(len * sizeof(int));
            for (int q = 0; q < len; q++) {
                arr[q] = sorted_minors(cand[a + q].key, N, K, &cnts[q]);
                grp[q] = -1;
            }
            for (int q = 0; q < len; q++) {
                if (grp[q] >= 0)
                    continue;
                grp[q] = q;
                int members = 1;
                for (int r = q + 1; r < len; r++) {
                    if (grp[r] >= 0 || cnts[r] != cnts[q])
                        continue;
                    int same = 1;
                    for (int z = 0; z < cnts[q]; z++)
                        if (arr[q][z].k != arr[r][z].k) {
                            same = 0;
                            break;
                        }
                    if (same) {
                        grp[r] = q;
                        members++;
                    }
                }
                if (members >= 2) {
                    ncls++;
                    ntab += members;
                    int eqw = 0;
                    for (int r = q; r < len; r++) {
                        if (grp[r] != q)
                            continue;
                        word_of(cand[a + r].key, N, w);
                        fprintf(fo, "%ld %d %s\n", ncls, cnts[q], w);
                        for (int s = r + 1; s < len; s++) {
                            if (grp[s] != q)
                                continue;
                            if (cand[a + r].w == cand[a + s].w) {
                                eqw = 1;
                                /* exact multiset comparison */
                                int same = 1;
                                for (int z = 0; z < cnts[q]; z++)
                                    if (arr[r][z].c != arr[s][z].c) {
                                        same = 0;
                                        break;
                                    }
                                if (same)
                                    eqw_pairs_exact++;
                            }
                        }
                    }
                    eqw_classes += eqw;
                }
            }
            for (int q = 0; q < len; q++)
                free(arr[q]);
            free(arr);
            free(cnts);
            free(grp);
        }
        a = b;
    }
    fclose(fo);
    /* distinct multiset weights over all candidates */
    u128 *ws = malloc((size_t)(nc ? nc : 1) * sizeof(u128));
    for (int i = 0; i < nc; i++)
        ws[i] = cand[i].w;
    qsort(ws, nc, sizeof(u128), cmp_u128);
    long wdup = 0;
    for (int i = 1; i < nc; i++)
        if (ws[i] == ws[i - 1])
            wdup++;
    printf("%s k=%d n=%d read=%ld extra=%ld candidates=%d classes_ge2=%ld "
           "tableaux_in_classes=%ld | mset: classes_with_equal_weights=%ld "
           "pairs_with_equal_multisets=%ld repeated_weights_over_all_"
           "candidates=%ld | deletions=%ld cpu=%.2f\n",
           lift ? "lift" : "direct", K, N, nin, nextra, nc, ncls, ntab,
           eqw_classes, eqw_pairs_exact, wdup, ndel,
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
