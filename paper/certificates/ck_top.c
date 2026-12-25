/* ck_top.c : the checker's own top-part search for track 7-SYT.
 *
 * Written from the statement of Lemmas 4, 5 and 6 of the attack unit's
 * report, without reading the attack unit's sources (topc.c, toppart.py).
 *
 * A state is (lambda; z_1 .. z_m): a diagram and the cells of its m largest
 * entries in increasing order.  One abstract step is
 *   (A) delete the i-th marked entry by jeu de taquin (only marked entries
 *       move), or
 *   (B) open a hole at an outer corner of the unmarked diagram, slide marked
 *       entries into it, and then forget the smallest marked entry;
 * either way the next state has m - 1 marked cells.  After k steps from the
 * top-J part of T the set of states reached is
 *       Q_J(T) = { top_(J-k)(U) : U in M_k(T) }.
 *
 * Modes
 *   ck_top s K N [M R]   search every ambiguous triple of size N for K
 *                        (only triples with index = R mod M when given);
 *                        transposed triples are done once and counted twice
 *   ck_top t K N1 N2     count the ambiguous triples for N1 <= N <= N2
 *   ck_top q K J WORD    print Q_J(T) for the tableau with rows-word WORD
 *                        (letters a, b, c, ... = rows 1, 2, 3, ... of the
 *                        entries 1, 2, ...), for the self-test
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define RMAX 26
#define JMAX 26

typedef struct {
    uint8_t nr, m;
    uint8_t len[RMAX];
    uint8_t cr[JMAX], cc[JMAX];
} State; /* 80 bytes, zero padded */

typedef struct {
    State *a;
    uint64_t *h;
    int *slot;
    int n, cap;
    int *tab;
    int tcap;
} Set;

static inline uint64_t mix(uint64_t x)
{
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static uint64_t hash_state(const State *s)
{
    uint64_t w[10], h = 0x9e3779b97f4a7c15ULL;
    memcpy(w, s, 80);
    for (int i = 0; i < 10; i++)
        h = mix(h ^ w[i]) + 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1);
    return h;
}

static void set_init(Set *S)
{
    S->cap = 1024;
    S->a = malloc(S->cap * sizeof(State));
    S->h = malloc(S->cap * sizeof(uint64_t));
    S->slot = malloc(S->cap * sizeof(int));
    S->n = 0;
    S->tcap = 4096;
    S->tab = malloc(S->tcap * sizeof(int));
    memset(S->tab, 0xff, S->tcap * sizeof(int));
}

static void set_clear(Set *S)
{
    for (int i = 0; i < S->n; i++)
        S->tab[S->slot[i]] = -1;
    S->n = 0;
}

static void set_grow(Set *S)
{
    int ncap = S->tcap * 2;
    int *nt = malloc(ncap * sizeof(int));
    memset(nt, 0xff, ncap * sizeof(int));
    for (int i = 0; i < S->n; i++) {
        int p = (int)(S->h[i] & (uint64_t)(ncap - 1));
        while (nt[p] >= 0)
            p = (p + 1) & (ncap - 1);
        nt[p] = i;
        S->slot[i] = p;
    }
    free(S->tab);
    S->tab = nt;
    S->tcap = ncap;
}

static int set_find(const Set *S, const State *s, uint64_t hv)
{
    int mask = S->tcap - 1;
    int p = (int)(hv & (uint64_t)mask), j;
    while ((j = S->tab[p]) >= 0) {
        if (S->h[j] == hv && !memcmp(&S->a[j], s, sizeof(State)))
            return j;
        p = (p + 1) & mask;
    }
    return -1 - p;
}

static int set_add(Set *S, const State *s)
{
    uint64_t hv = hash_state(s);
    if ((S->n + 1) * 2 > S->tcap)
        set_grow(S);
    int f = set_find(S, s, hv);
    if (f >= 0)
        return 0;
    int p = -1 - f;
    if (S->n == S->cap) {
        S->cap *= 2;
        S->a = realloc(S->a, S->cap * sizeof(State));
        S->h = realloc(S->h, S->cap * sizeof(uint64_t));
        S->slot = realloc(S->slot, S->cap * sizeof(int));
    }
    S->a[S->n] = *s;
    S->h[S->n] = hv;
    S->slot[S->n] = p;
    S->tab[p] = S->n;
    S->n++;
    return 1;
}

static int sets_equal(const Set *A, const Set *B)
{
    if (A->n != B->n)
        return 0;
    for (int i = 0; i < A->n; i++)
        if (set_find(B, &A->a[i], A->h[i]) < 0)
            return 0;
    return 1;
}

static uint8_t G[RMAX + 2][RMAX + 2]; /* rank + 1 of a marked cell, else 0 */

/* Slide marked entries into the hole at (*pr, *pc) of the diagram of s;
 * the moved ranks get their new cells in t; the hole's last cell is
 * returned. */
static inline void slide(const State *s, State *t, int *pr, int *pc)
{
    int r = *pr, c = *pc, nr = s->nr;
    for (;;) {
        int rex = (c + 1 < s->len[r]);
        int bex = (r + 1 < nr && c < s->len[r + 1]);
        if (!rex && !bex)
            break;
        int rv = rex ? G[r][c + 1] : 0;
        int bv = bex ? G[r + 1][c] : 0;
        assert((!rex || rv) && (!bex || bv));
        if (!bex || (rex && rv < bv)) {
            t->cr[rv - 1] = (uint8_t)r;
            t->cc[rv - 1] = (uint8_t)c;
            c++;
        } else {
            t->cr[bv - 1] = (uint8_t)r;
            t->cc[bv - 1] = (uint8_t)c;
            r++;
        }
    }
    *pr = r;
    *pc = c;
}

static inline void drop_cell(State *t, int r, int nr)
{
    t->len[r]--;
    if (t->len[r] == 0) {
        assert(r == nr - 1);
        t->nr--;
    }
}

static inline void drop_rank(State *t, int i, int m)
{
    for (int q = i; q < m - 1; q++) {
        t->cr[q] = t->cr[q + 1];
        t->cc[q] = t->cc[q + 1];
    }
    t->cr[m - 1] = 0;
    t->cc[m - 1] = 0;
    t->m = (uint8_t)(m - 1);
}

static void expand(const State *s, Set *out)
{
    int m = s->m, nr = s->nr;
    int cnt[RMAX + 1];
    State t;
    for (int r = 0; r <= nr; r++)
        cnt[r] = 0;
    for (int i = 0; i < m; i++) {
        G[s->cr[i]][s->cc[i]] = (uint8_t)(i + 1);
        cnt[s->cr[i]]++;
    }
    /* (A): delete the marked entry of rank i */
    for (int i = 0; i < m; i++) {
        int r = s->cr[i], c = s->cc[i];
        t = *s;
        slide(s, &t, &r, &c);
        drop_cell(&t, r, nr);
        drop_rank(&t, i, m);
        set_add(out, &t);
    }
    /* (B): a hole at an outer corner of the unmarked diagram, then cut */
    for (int r0 = 0; r0 < nr; r0++) {
        int nl = s->len[r0] - cnt[r0];
        int nb = (r0 + 1 < nr) ? s->len[r0 + 1] - cnt[r0 + 1] : 0;
        if (nl <= 0 || nb >= nl)
            continue;
        int r = r0, c = nl - 1;
        t = *s;
        slide(s, &t, &r, &c);
        drop_cell(&t, r, nr);
        drop_rank(&t, 0, m);
        set_add(out, &t);
    }
    for (int i = 0; i < m; i++)
        G[s->cr[i]][s->cc[i]] = 0;
}

static long nstates; /* states expanded, for the log */

/* Q after k steps from init; the result is W[k % 2]. */
static Set *comp_q(const State *init, int k, Set *W)
{
    set_clear(&W[0]);
    set_add(&W[0], init);
    for (int j = 0; j < k; j++) {
        Set *cur = &W[j % 2], *nxt = &W[(j + 1) % 2];
        set_clear(nxt);
        for (int i = 0; i < cur->n; i++) {
            State s = cur->a[i];
            expand(&s, nxt);
        }
        nstates += cur->n;
    }
    return &W[k % 2];
}

/* ---- the search over the largest entries of S ---- */
static int K, N;
static uint8_t mu[RMAX];
static int munr;
static uint8_t rem[RMAX];
static uint8_t pr_[64], pc_[64];
static int ca_r, ca_c, cb_r, cb_c;
static long closedJ[64], equal_cnt, nodes;
static Set WA[2], WB[2];
static int weight;

static void build(State *s, int d, int cr, int cc)
{
    memset(s, 0, sizeof *s);
    for (int r = 0; r < munr; r++)
        s->len[r] = mu[r];
    s->nr = (uint8_t)munr;
    if (cr == munr)
        s->nr++;
    s->len[cr]++;
    s->m = (uint8_t)(d + 1);
    for (int i = 0; i < d; i++) {
        s->cr[i] = pr_[d - 1 - i];
        s->cc[i] = pc_[d - 1 - i];
    }
    s->cr[d] = (uint8_t)cr;
    s->cc[d] = (uint8_t)cc;
}

/* rows-word and columns-word of S + N@(cr, cc), all of S placed */
static void words(int cr, int cc, char *rw, char *cw)
{
    for (int i = 0; i < N - 1; i++) { /* placed cell i holds the entry N-1-i */
        int e = N - 1 - i;
        rw[e - 1] = (char)('a' + pr_[i]);
        cw[e - 1] = (char)('a' + pc_[i]);
    }
    rw[N - 1] = (char)('a' + cr);
    cw[N - 1] = (char)('a' + cc);
    rw[N] = cw[N] = 0;
}

static void dfs(int d)
{
    if (d >= K) {
        State a, b;
        nodes++;
        build(&a, d, ca_r, ca_c);
        build(&b, d, cb_r, cb_c);
        Set *qa = comp_q(&a, K, WA);
        Set *qb = comp_q(&b, K, WB);
        if (!sets_equal(qa, qb)) {
            closedJ[d + 1] += weight;
            return;
        }
        if (d == N - 1) {
            char rw1[64], cw1[64], rw2[64], cw2[64];
            equal_cnt += weight;
            words(ca_r, ca_c, rw1, cw1);
            words(cb_r, cb_c, rw2, cw2);
            printf("E k=%d n=%d %s %s\n", K, N, rw1, rw2);
            if (weight == 2)
                printf("E k=%d n=%d %s %s\n", K, N, cw1, cw2);
            return;
        }
    }
    for (int r = 0; r < munr; r++) {
        if (rem[r] == 0 || (r + 1 < munr && rem[r + 1] >= rem[r]))
            continue;
        pr_[d] = (uint8_t)r;
        pc_[d] = (uint8_t)(rem[r] - 1);
        rem[r]--;
        dfs(d + 1);
        rem[r]++;
    }
}

/* partitions of n in weakly decreasing rows, each handed to fn */
static uint8_t part[64];
static int partnr;
static void (*part_fn)(void);

static void gen_part(int left, int mx)
{
    if (left == 0) {
        part_fn();
        return;
    }
    for (int a = (left < mx ? left : mx); a >= 1; a--) {
        part[partnr++] = (uint8_t)a;
        gen_part(left - a, a);
        partnr--;
    }
}

static long ntriples, ncanon, tindex;
static int piece_m = 1, piece_r = 0, count_only = 0;

static void conj(const uint8_t *p, int nr, uint8_t *q, int *qnr)
{
    int nc = nr ? p[0] : 0;
    for (int j = 0; j < nc; j++) {
        int c = 0;
        for (int i = 0; i < nr; i++)
            if (p[i] > j)
                c++;
        q[j] = (uint8_t)c;
    }
    *qnr = nc;
}

static void on_partition(void)
{
    /* addable cells of part: (i, part[i]) for rows with part[i] < part[i-1],
     * and (partnr, 0) */
    int ar[RMAX], ac[RMAX], na = 0;
    if (partnr >= RMAX - 1 || part[0] >= RMAX - 1) {
        /* such a diagram has no ambiguous triple for K <= 8, N <= 80 */
        int ok = 0;
        for (int i = 0; i <= partnr; i++) {
            int ln = i < partnr ? part[i] : 0;
            if (i == 0 || ln < part[i - 1])
                if ((i + 1) * (ln + 1) > N - K)
                    ok++;
        }
        assert(ok < 2);
        return;
    }
    for (int i = 0; i <= partnr; i++) {
        int ln = i < partnr ? part[i] : 0;
        if (i == 0 || ln < part[i - 1]) {
            ar[na] = i;
            ac[na] = ln;
            na++;
        }
    }
    uint8_t ct[RMAX];
    int ctnr;
    conj(part, partnr, ct, &ctnr);
    int cmp = 0; /* part against its conjugate */
    for (int i = 0; i < partnr || i < ctnr; i++) {
        int x = i < partnr ? part[i] : 0, y = i < ctnr ? ct[i] : 0;
        if (x != y) {
            cmp = x < y ? -1 : 1;
            break;
        }
    }
    for (int u = 0; u < na; u++)
        for (int v = u + 1; v < na; v++) {
            /* cell u is the upper one */
            if ((ar[u] + 1) * (ac[u] + 1) <= N - K ||
                (ar[v] + 1) * (ac[v] + 1) <= N - K)
                continue;
            ntriples++;
            /* the transposed triple is (conj, (ac[v], ar[v]), (ac[u], ar[u])) */
            int w;
            if (cmp < 0)
                continue; /* done as the transpose of another triple */
            if (cmp > 0)
                w = 2;
            else {
                /* self-conjugate diagram */
                int tu_r = ac[v], tu_c = ar[v];
                if (tu_r == ar[u] && tu_c == ac[u])
                    w = 1;
                else if (ar[u] < tu_r || (ar[u] == tu_r && ac[u] < tu_c))
                    w = 2;
                else
                    continue;
            }
            ncanon++;
            if (count_only)
                continue;
            if (tindex++ % piece_m != piece_r)
                continue;
            munr = partnr;
            memset(mu, 0, sizeof mu);
            memset(rem, 0, sizeof rem);
            for (int i = 0; i < partnr; i++)
                mu[i] = rem[i] = part[i];
            ca_r = ar[u];
            ca_c = ac[u];
            cb_r = ar[v];
            cb_c = ac[v];
            weight = w;
            long c0[64], e0 = equal_cnt, n0 = nodes;
            memcpy(c0, closedJ, sizeof c0);
            clock_t t0 = clock();
            dfs(0);
            printf("T k=%d n=%d mu=", K, N);
            for (int i = 0; i < partnr; i++)
                printf("%s%d", i ? "," : "", part[i]);
            printf(" c=(%d,%d) c'=(%d,%d) weight=%d closed=", ar[u] + 1,
                   ac[u] + 1, ar[v] + 1, ac[v] + 1, w);
            int first = 1;
            for (int j = 0; j < 64; j++)
                if (closedJ[j] != c0[j]) {
                    printf("%s%d:%ld", first ? "" : ";", j,
                           closedJ[j] - c0[j]);
                    first = 0;
                }
            printf(" equal=%ld nodes=%ld cpu=%.2f\n", equal_cnt - e0,
                   nodes - n0, (double)(clock() - t0) / CLOCKS_PER_SEC);
            fflush(stdout);
        }
}

int main(int argc, char **argv)
{
    if (argc < 2) {
        fprintf(stderr, "usage: see the head of ck_top.c\n");
        return 2;
    }
    for (int i = 0; i < 2; i++) {
        set_init(&WA[i]);
        set_init(&WB[i]);
    }
    if (argv[1][0] == 'q' && argc == 5) {
        int k = atoi(argv[2]), J = atoi(argv[3]);
        const char *w = argv[4];
        int n = (int)strlen(w);
        State s;
        memset(&s, 0, sizeof s);
        int ccol[RMAX];
        memset(ccol, 0, sizeof ccol);
        for (int e = 0; e < n; e++) {
            int r = w[e] - 'a';
            if (e >= n - J) {
                s.cr[e - (n - J)] = (uint8_t)r;
                s.cc[e - (n - J)] = (uint8_t)ccol[r];
            }
            ccol[r]++;
            if (r + 1 > s.nr)
                s.nr = (uint8_t)(r + 1);
        }
        for (int r = 0; r < s.nr; r++)
            s.len[r] = (uint8_t)ccol[r];
        s.m = (uint8_t)J;
        Set *q = comp_q(&s, k, WA);
        for (int i = 0; i < q->n; i++) {
            const State *t = &q->a[i];
            for (int r = 0; r < t->nr; r++)
                printf("%s%d", r ? "," : "", t->len[r]);
            printf(" |");
            for (int j = 0; j < t->m; j++)
                printf(" %d,%d", t->cr[j], t->cc[j]);
            printf("\n");
        }
        return 0;
    }
    if (argv[1][0] == 't' && argc == 5) {
        K = atoi(argv[2]);
        int n1 = atoi(argv[3]), n2 = atoi(argv[4]);
        count_only = 1;
        part_fn = on_partition;
        for (N = n1; N <= n2; N++) {
            ntriples = ncanon = 0;
            partnr = 0;
            gen_part(N - 1, N - 1);
            printf("triples k=%d n=%d all=%ld up_to_transposition=%ld\n", K,
                   N, ntriples, ncanon);
        }
        return 0;
    }
    if (argv[1][0] == 's' && argc >= 4) {
        K = atoi(argv[2]);
        N = atoi(argv[3]);
        if (argc >= 6) {
            piece_m = atoi(argv[4]);
            piece_r = atoi(argv[5]);
        }
        part_fn = on_partition;
        partnr = 0;
        clock_t t0 = clock();
        gen_part(N - 1, N - 1);
        printf("N n=%d k=%d triples=%ld up_to_transposition=%ld piece=%d/%d "
               "closed=",
               N, K, ntriples, ncanon, piece_r, piece_m);
        int first = 1;
        for (int j = 0; j < 64; j++)
            if (closedJ[j]) {
                printf("%s%d:%ld", first ? "" : ";", j, closedJ[j]);
                first = 0;
            }
        printf(" equal=%ld nodes=%ld states=%ld cpu=%.2f\n", equal_cnt, nodes,
               nstates, (double)(clock() - t0) / CLOCKS_PER_SEC);
        return 0;
    }
    fprintf(stderr, "usage: see the head of ck_top.c\n");
    return 2;
}
