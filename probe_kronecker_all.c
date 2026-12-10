#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

static uint64_t rng = 0xfeedfacecafebeefULL;
static inline uint64_t xr(void) { uint64_t x = rng; x^=x<<13; x^=x>>7; x^=x<<17; return rng=x; }

static double S1_exact(int m) {
    double S1 = 0.0, C = 1.0, Pm1 = 1.0, Pm = 1.0;
    for (int j = 0; j <= m - 1; j++) {
        double term = C * Pm1 / (Pm * Pm);
        S1 += (j & 1) ? -term : term;
        C *= (double)(m - j) / (double)(j + 1);
        Pm1 *= (double)(m - 1 - j);
        Pm *= (double)(m - j);
    }
    return S1;
}

typedef struct {
    int m;
    int N;
    int *s1; // [N * m]
    int *s2; // [N * m]
} Fam;

static void free_fam(Fam *f) { free(f->s1); free(f->s2); }

// Cyclic Z_m (m odd): N = m shifts, s1(y) = (y + c) % m, s2(y) = (2y + c) % m
static Fam make_Z(int m) {
    Fam f = {m, m, malloc(m*m*sizeof(int)), malloc(m*m*sizeof(int))};
    for (int c = 0; c < m; c++)
        for (int y = 0; y < m; y++) {
            int x = (y + c) % m;
            f.s1[c*m + y] = x;
            f.s2[c*m + y] = (y + x) % m;
        }
    return f;
}

// AGL(1, F_p) for prime p >= 5: 3-phase pencil, N = p*(p-2)
// Wait: in Latin-transversal form for L(y, x) = (x + y) mod p:
// s1(y) = u*y + v with u != 0 and u+1 != 0 mod p (so p-2 choices of u, p choices of v -> N = p*(p-2))!
// s2(y) = (u+1)*y + v!
// Check: t1(x) = u^{-1}(x - v), t2(x) = (u+1)^{-1}(x - v) -> EXACTLY the 3-phase affine pencil!!
static Fam make_AGL_prime(int p) {
    int N = p * (p - 2);
    Fam f = {p, N, malloc(N*p*sizeof(int)), malloc(N*p*sizeof(int))};
    int idx = 0;
    for (int u = 1; u <= p - 2; u++) {
        for (int v = 0; v < p; v++) {
            for (int y = 0; y < p; y++) {
                int x = (u * y + v) % p;
                f.s1[idx*p + y] = x;
                f.s2[idx*p + y] = (y + x) % p;
            }
            idx++;
        }
    }
    return f;
}

// AGL(1, F_4): m=4, N = 4*(4-2) = 8!
static Fam make_AGL_F4(void) {
    int mul[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
    int N = 8;
    Fam f = {4, N, malloc(N*4*sizeof(int)), malloc(N*4*sizeof(int))};
    int idx = 0;
    for (int u = 2; u <= 3; u++) { // u != 0, u != 1 (since in char 2, u+1 != 0 iff u != 1!)
        for (int v = 0; v < 4; v++) {
            for (int y = 0; y < 4; y++) {
                int x = mul[u][y] ^ v;
                f.s1[idx*4 + y] = x;
                f.s2[idx*4 + y] = y ^ x;
            }
            idx++;
        }
    }
    return f;
}

// AGL(1, F_8): m=8, poly x^3 + x + 1, N = 8 * 6 = 48
static int f8_mul(int a, int b) {
    int r = 0;
    for (int i = 0; i < 3; i++) {
        if (b & (1 << i)) r ^= a;
        int hi = a & 4;
        a = (a << 1) & 7;
        if (hi) a ^= 3; // x + 1
    }
    return r;
}
static Fam make_AGL_F8(void) {
    int N = 48;
    Fam f = {8, N, malloc(N*8*sizeof(int)), malloc(N*8*sizeof(int))};
    int idx = 0;
    for (int u = 2; u < 8; u++) {
        for (int v = 0; v < 8; v++) {
            for (int y = 0; y < 8; y++) {
                int x = f8_mul(u, y) ^ v;
                f.s1[idx*8 + y] = x;
                f.s2[idx*8 + y] = y ^ x;
            }
            idx++;
        }
    }
    return f;
}

// MC6_05 (m=6, 24 transversals)
static Fam make_MC6_05(void) {
    int L[6][6] = {
        {0,1,2,3,4,5},
        {1,0,3,4,5,2},
        {2,3,0,5,1,4},
        {3,5,4,0,2,1},
        {4,2,5,1,0,3},
        {5,4,1,2,3,0}
    };
    // Enumerate all transversals of MC6_05 (known: 24)
    int N = 0;
    int s1_buf[64][6], s2_buf[64][6];
    int p[6] = {0,1,2,3,4,5};
    // Backtrack
    int used_col = 0, used_sym = 0;
    void bt(int r, int cur[6]) {
        if (r == 6) {
            for (int i = 0; i < 6; i++) { s1_buf[N][i] = cur[i]; s2_buf[N][i] = L[i][cur[i]]; }
            N++;
            return;
        }
        for (int c = 0; c < 6; c++) {
            if (used_col & (1 << c)) continue;
            int sym = L[r][c];
            if (used_sym & (1 << sym)) continue;
            used_col |= (1 << c); used_sym |= (1 << sym);
            cur[r] = c;
            bt(r + 1, cur);
            used_col ^= (1 << c); used_sym ^= (1 << sym);
        }
    }
    bt(0, p);
    Fam f = {6, N, malloc(N*6*sizeof(int)), malloc(N*6*sizeof(int))};
    for (int i = 0; i < N; i++)
        for (int y = 0; y < 6; y++) { f.s1[i*6+y] = s1_buf[i][y]; f.s2[i*6+y] = s2_buf[i][y]; }
    return f;
}

static Fam make_kron(const Fam *A, const Fam *B) {
    int m = A->m * B->m;
    int N = A->N * B->N;
    Fam f = {m, N, malloc((size_t)N*m*sizeof(int)), malloc((size_t)N*m*sizeof(int))};
    int idx = 0;
    for (int i = 0; i < A->N; i++) {
        for (int j = 0; j < B->N; j++) {
            for (int y1 = 0; y1 < A->m; y1++) {
                int x1 = A->s1[i*A->m + y1], z1 = A->s2[i*A->m + y1];
                for (int y2 = 0; y2 < B->m; y2++) {
                    int x2 = B->s1[j*B->m + y2], z2 = B->s2[j*B->m + y2];
                    int y = y1 * B->m + y2;
                    f.s1[idx*m + y] = x1 * B->m + x2;
                    f.s2[idx*m + y] = z1 * B->m + z2;
                }
            }
            idx++;
        }
    }
    return f;
}

static void eval_fam(const char *name, const Fam *f, int samples) {
    int m = f->m, N = f->N;
    int *t1 = malloc((size_t)N*m*sizeof(int));
    int *t2 = malloc((size_t)N*m*sizeof(int));
    for (int i = 0; i < N; i++)
        for (int y = 0; y < m; y++) {
            t1[i*m + f->s1[i*m + y]] = y;
            t2[i*m + f->s2[i*m + y]] = y;
        }
    // Check cell balance!
    int *cnt = calloc((size_t)m*m, sizeof(int));
    for (int i = 0; i < N; i++)
        for (int y = 0; y < m; y++) cnt[y*m + f->s1[i*m + y]]++;
    int mn = cnt[0], mx = cnt[0];
    for (int i = 0; i < m*m; i++) { if (cnt[i]<mn) mn=cnt[i]; if (cnt[i]>mx) mx=cnt[i]; }
    free(cnt);

    // Exact E[|E|] and Var(|E|) over first 200k random pairs, and S3 over `samples`!
    double sumE = 0.0, sumE2 = 0.0;
    int64_t surv = 0;
    int pi[128];
    for (int s = 0; s < samples; s++) {
        int ia = (int)(xr() % (uint64_t)N);
        int ib = (int)(xr() % (uint64_t)N);
        const int *a1 = t1 + ia*m, *a2 = t2 + ia*m;
        const int *b1 = t1 + ib*m, *b2 = t2 + ib*m;
        if (s < 200000) {
            int E = 0;
            for (int y = 0; y < m; y++) {
                int e1 = b1[f->s1[ia*m + y]];
                int e2 = b2[f->s2[ia*m + y]];
                E += 1 + (e1 != y) + (e2 != y && e2 != e1);
            }
            sumE += E; sumE2 += (double)E * E;
        }
        pi[0] = 0;
        for (int i = 1; i < m; i++) pi[i] = i + 1;
        for (int i = m - 1; i > 0; i--) {
            int j = (int)(xr() % (uint64_t)(i + 1));
            int tmp = pi[i]; pi[i] = pi[j]; pi[j] = tmp;
        }
        int met = 0;
        for (int step = 0; step < m; step++) {
            if (pi[step] == step + 1 || pi[b1[step]] == a1[step] + 1 || pi[b2[step]] == a2[step] + 1) {
                met = 1; break;
            }
        }
        if (!met) surv++;
    }
    double S1 = S1_exact(m), S1_3 = S1*S1*S1;
    double S3 = (double)surv / samples;
    double se = sqrt(S3 * (1.0 - S3) / samples);
    double meanE = sumE / 200000.0;
    double varE = sumE2 / 200000.0 - meanE * meanE;
    double m_ratio = m * (S1_3 - S3) / S1_3;
    printf("%-22s m=%2d N=%4d bal=[%d,%d] E|E|=%6.2f(3m-2=%2d) Var=%5.2f | S3=%.6f vs S1^3=%.6f (se=%.6f) | m*dS/S1^3=%+.3f\n",
           name, m, N, mn, mx, meanE, 3*m-2, varE, S3, S1_3, se, m_ratio);
    free(t1); free(t2);
}

int main(void) {
    Fam Z3 = make_Z(3);
    Fam F4 = make_AGL_F4();
    Fam F5 = make_AGL_prime(5);
    Fam F7 = make_AGL_prime(7);
    Fam F8 = make_AGL_F8();
    Fam M6 = make_MC6_05();

    Fam K12 = make_kron(&Z3, &F4);
    Fam K15 = make_kron(&Z3, &F5);
    Fam K18 = make_kron(&Z3, &M6);
    Fam K20 = make_kron(&F4, &F5);
    Fam K21 = make_kron(&Z3, &F7);
    Fam K24 = make_kron(&Z3, &F8);
    Fam K30 = make_kron(&M6, &F5);

    eval_fam("Z3 x AGL(F4)", &K12, 4000000);
    eval_fam("Z3 x AGL(F5)", &K15, 4000000);
    eval_fam("Z3 x MC6_05",  &K18, 4000000);
    eval_fam("AGL(F4)xAGL(F5)", &K20, 4000000);
    eval_fam("Z3 x AGL(F7)", &K21, 4000000);
    eval_fam("Z3 x AGL(F8)", &K24, 4000000);
    eval_fam("MC6_05 x AGL(F5)", &K30, 4000000);

    free_fam(&Z3); free_fam(&F4); free_fam(&F5); free_fam(&F7); free_fam(&F8); free_fam(&M6);
    free_fam(&K12); free_fam(&K15); free_fam(&K18); free_fam(&K20); free_fam(&K21); free_fam(&K24); free_fam(&K30);
    return 0;
}
