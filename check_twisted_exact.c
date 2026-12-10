#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

// Fast exact evaluation of S3 for a fixed pair (a, b) via rook polynomial / permanent?
// Even faster for m=10..38: measure exact mean |E(H)|, Var(|E(H)|), and high-precision S3 by
// sampling (a, b) and random perm pi (10,000,000 samples in < 0.8s!).
static uint64_t rng = 0x123456789abcdef1ULL;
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

static void check_twisted(int p, int samples) {
    int m = 2 * p;
    int k = (p - 1) / 2;
    int L[64][64];
    for (int b1 = 0; b1 < 2; b1++)
      for (int x = 0; x < p; x++)
        for (int b2 = 0; b2 < 2; b2++)
          for (int y = 0; y < p; y++)
            L[b1*p + x][b2*p + y] = ((b1 ^ b2 ^ (x == y)) * p) + ((x + y) % p);

    int t1_base[64], tp_base[64];
    t1_base[0] = 0;
    for (int x = 1; x <= k; x++) t1_base[x] = p + (x - 1);
    for (int x = k + 1; x < p; x++) t1_base[x] = x - k;
    t1_base[p + 0] = 2 * k;
    for (int x = 1; x <= k + 1; x++) t1_base[p + x] = p + (x + k - 1);
    for (int x = k + 2; x < p; x++) t1_base[p + x] = x - 1;
    for (int x = 0; x < p; x++) { tp_base[x] = x; tp_base[p + x] = p + ((x + 1) % p); }

    int orb_sz = 4 * p * (p - 1);
    int n_dist = orb_sz + orb_sz;
    int *s1_all = malloc((size_t)n_dist * m * sizeof(int));
    int *s2_all = malloc((size_t)n_dist * m * sizeof(int));
    int *t1_all = malloc((size_t)n_dist * m * sizeof(int));
    int *t2_all = malloc((size_t)n_dist * m * sizeof(int));

    int idx = 0;
    for (int kind = 0; kind < 2; kind++) {
        int *base = (kind == 0) ? t1_base : tp_base;
        for (int u = 1; u < p; u++)
          for (int c = 0; c < p; c++)
            for (int d1 = 0; d1 < 2; d1++)
              for (int d2 = 0; d2 < 2; d2++) {
                  int *s1 = s1_all + idx * m;
                  int *s2 = s2_all + idx * m;
                  int *t1 = t1_all + idx * m;
                  int *t2 = t2_all + idx * m;
                  for (int i = 0; i < m; i++) {
                      int b1 = i / p, x = i % p;
                      int b2 = base[i] / p, y = base[i] % p;
                      s1[(b1 ^ d1) * p + ((u * x + c) % p)] = (b2 ^ d2) * p + ((u * y + c) % p);
                  }
                  for (int y = 0; y < m; y++) {
                      s2[y] = L[y][s1[y]];
                      t1[s1[y]] = y;
                      t2[s2[y]] = y;
                  }
                  idx++;
              }
    }

    // Weight: kind=0 gets (p-2), kind=1 gets 1 -> total weight (p-1)*orb_sz
    // Sample (a, b) with these exact weights and measure exact |E(H)| mean, Var, and S3!
    // Also test PURE kind=0 (ONLY 1-hit orbit, weight 1 each — NO p-hit orbit at all!)
    for (int mode = 0; mode < 2; mode++) {
        int64_t surv = 0;
        double sumE = 0.0, sumE2 = 0.0;
        int pi[64];
        for (int s = 0; s < samples; s++) {
            int ia, ib;
            if (mode == 0) {
                int ra = (int)(xr() % (uint64_t)(p - 1));
                int rb = (int)(xr() % (uint64_t)(p - 1));
                ia = (ra < p - 2 ? 0 : orb_sz) + (int)(xr() % (uint64_t)orb_sz);
                ib = (rb < p - 2 ? 0 : orb_sz) + (int)(xr() % (uint64_t)orb_sz);
            } else {
                ia = (int)(xr() % (uint64_t)orb_sz);
                ib = (int)(xr() % (uint64_t)orb_sz);
            }
            const int *a1 = t1_all + ia * m, *a2 = t2_all + ia * m;
            const int *b1 = t1_all + ib * m, *b2 = t2_all + ib * m;
            // Measure |E(H)| on first 100k samples
            if (s < 100000) {
                int E = 0;
                for (int x = 0; x < m; x++) {
                    int y0 = x, y1 = b1[a1[x]], y2 = b2[a2[x]];
                    // Wait: forbidden edges are (x, x), (a1[step], b1[step]), (a2[step], b2[step])
                    // i.e. (y, y), (y, b1[s1a[y]]), (y, b2[s2a[y]])!
                    int sa1 = s1_all[ia * m + x], sa2 = s2_all[ia * m + x];
                    int e1 = b1[sa1], e2 = b2[sa2];
                    int deg = 1 + (e1 != y0) + (e2 != y0 && e2 != e1);
                    E += deg;
                }
                sumE += E; sumE2 += (double)E * E;
            }
            // Random bijection pi: {0..m-1} -> {0..m-1}, with vertex 0 of Bob = Alice's start (never meets Alice!),
            // wait: Alice visits {1..m}, Bob visits {0, 2..m}.
            // Map Bob's labels via pi: Alice's label x is vertex x+1 (in 1..m).
            // Bob's label z is vertex pi[z] where pi is a uniform perm of {0, 2..m} (with 0 never matching 1..m!).
            // So Alice at a[step] meets Bob at b[step] iff pi[b[step]] == a[step] + 1!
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
        double S1 = S1_exact(m);
        double S1_3 = S1 * S1 * S1;
        double S3 = (double)surv / samples;
        double se = sqrt(S3 * (1.0 - S3) / samples);
        double dS = S1_3 - S3;
        double meanE = sumE / 100000.0;
        double varE = sumE2 / 100000.0 - meanE * meanE;
        // Asymptotic R gain ~ (m * dS / S1_3) * 0.0170944! (since pencil has m * dS / S1_3 = 1 -> gain 0.0170944)
        double est_m_ratio = m * dS / S1_3;
        printf("p=%2d m=%2d %-10s: E[|E|]=%6.3f (3m-2=%2d) Var=%5.2f | S1^3=%.6f S3=%.6f +/- %.6f | m*(S1^3-S3)/S1^3 = %+.3f\n",
               p, m, mode == 0 ? "BALANCED" : "1-HIT-ONLY", meanE, 3*m - 2, varE, S1_3, S3, se, est_m_ratio);
    }
    free(s1_all); free(s2_all); free(t1_all); free(t2_all);
}

int main(void) {
    check_twisted(5, 4000000);
    check_twisted(7, 4000000);
    check_twisted(11, 2000000);
    check_twisted(13, 2000000);
    return 0;
}
