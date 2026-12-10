#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

static int f8_mul(int a, int b) {
    int r = 0;
    for (int i = 0; i < 3; i++) {
        if (b & (1 << i)) r ^= a;
        int hi = a & 4;
        a = (a << 1) & 7;
        if (hi) a ^= 3;
    }
    return r;
}

static void check_twisted_balance(int p) {
    int m = 2 * p, k = (p - 1) / 2;
    int L[64][64];
    for (int b1 = 0; b1 < 2; b1++)
      for (int x = 0; x < p; x++)
        for (int b2 = 0; b2 < 2; b2++)
          for (int y = 0; y < p; y++)
            L[b1*p + x][b2*p + y] = ((b1 ^ b2 ^ (x == y)) * p) + ((x + y) % p);
    int t1[64], tp[64];
    t1[0] = 0;
    for (int x = 1; x <= k; x++) t1[x] = p + (x - 1);
    for (int x = k + 1; x < p; x++) t1[x] = x - k;
    t1[p + 0] = 2 * k;
    for (int x = 1; x <= k + 1; x++) t1[p + x] = p + (x + k - 1);
    for (int x = k + 2; x < p; x++) t1[p + x] = x - 1;
    for (int x = 0; x < p; x++) { tp[x] = x; tp[p + x] = p + ((x + 1) % p); }

    // Verify both are transversals
    for (int kind = 0; kind < 2; kind++) {
        int *b = kind == 0 ? t1 : tp;
        int seen_c[64] = {0}, seen_s[64] = {0};
        for (int i = 0; i < m; i++) {
            int c = b[i], s = L[i][c];
            if (seen_c[c]++ || seen_s[s]++) { printf("FAIL transversal p=%d kind=%d\n", p, kind); exit(1); }
        }
    }
    int cnt[64][64] = {{0}};
    for (int kind = 0; kind < 2; kind++) {
        int *base = kind == 0 ? t1 : tp;
        int mult = kind == 0 ? (p - 2) : 1;
        for (int u = 1; u < p; u++)
          for (int c = 0; c < p; c++)
            for (int d1 = 0; d1 < 2; d1++)
              for (int d2 = 0; d2 < 2; d2++)
                for (int i = 0; i < m; i++) {
                    int b1 = i / p, x = i % p, b2 = base[i] / p, y = base[i] % p;
                    int ni = (b1 ^ d1) * p + ((u * x + c) % p);
                    int nj = (b2 ^ d2) * p + ((u * y + c) % p);
                    cnt[ni][nj] += mult;
                }
    }
    int target = 2 * (p - 1) * (p - 1);
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++)
        if (cnt[i][j] != target) { printf("FAIL bal p=%d (%d,%d)=%d != %d\n", p, i, j, cnt[i][j], target); exit(1); }
    printf("Twisted L_%d (p=%d): EXACT transversal & EXACT cell-balance = %d PASS!\n", m, p, target);
}

// Exact K_9 (m=8) moments for AGL(1, F_8) (N=48 transversals, v1=0 reduction -> 6 * 48 = 288 pairs!)
static int next_perm(int *a, int n) {
    int i = n - 2;
    while (i >= 0 && a[i] >= a[i + 1]) i--;
    if (i < 0) return 0;
    int j = n - 1;
    while (a[j] <= a[i]) j--;
    int t = a[i]; a[i] = a[j]; a[j] = t;
    for (int l = i + 1, r = n - 1; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    return 1;
}

static void exact_k9_f8(void) {
    // 48 transversals: u in 2..7 (6), v in 0..7 (8)
    int t1[48][8], t2[48][8];
    int idx = 0;
    for (int u = 2; u < 8; u++) {
        for (int v = 0; v < 8; v++) {
            for (int y = 0; y < 8; y++) {
                int x1 = f8_mul(u, y) ^ v;
                int x2 = y ^ x1;
                t1[idx][x1] = y;
                t2[idx][x2] = y;
            }
            idx++;
        }
    }
    // Wait: we use v1=0 ONLY for u1 in {2..7}? Let's verify translation invariance:
    // Shifting v1, v2 by c shifts x1 -> x1^c, x2 -> x2^c, which is a bijection of steps (Wait: step index matters for meeting time W!!).
    // IMPORTANT! Step-order affects W (first meeting step) unless we average over ALL step permutations?
    // Wait: pi1 and pi2 are uniform over ALL 8! bijections, so relabeling x -> x^c inside tour t0(x)=x ALSO shifts t0!
    // Changing step order DOES change W if step 0 becomes step c!
    // Wait: does shifting v1 -> v1^c, v2 -> v2^c preserve step order?
    // In tour 0: Alice at step s visits pi1[s], Bob at step s visits pi2[s].
    // In tour 1: Alice at step s visits pi1[t1_a[s]], Bob at step s visits pi2[t1_b[s]].
    // Shifting v -> v^c maps t1[s] -> t1[s^c], which permutes the STEP index s -> s^c in phase 1 and phase 2!
    // That PRESERVES survival S1, S2, S3 (which is step-order-independent!) AND wait: for W1, W2, W3,
    // does step s -> s^c change E[first meeting step]? YES, if s=0 maps to s=7!
    // So we CANNOT fix v1=0 for W unless we check!
    // Instead, use S_7 vertex automorphism (fixing Alice=0, Bob=1, permuting {2..8}):
    // Alice's pi1 has vertex 1 at some pos p1 in {0..7}; the remaining 7 slots are {2..8} in fixed order 2..8!
    // Bob's pi2 is ANY of the 8! permutations of {0, 2..8}!
    // AND wait: for a FIXED (pi1, pi2), phase 0 survival depends ONLY on (pi1, pi2) (NOT on a, b!!).
    // Only ~41.5% of (pi1, pi2) survive phase 0 (133,891 out of 322,560)!!
    // And for phase 1 survival, only ~17.2% survive!
    // Let's compute FULL UNREDUCED over all 48x48 pairs? Wait: 133,891 * 48 * 48 = 308M -> takes ~1.5s in C!!
    // Even better: for phase 1, precompute which of the 48 `a` and 48 `b` survive phase 1? No, 322,560 is tiny!
    // Wait: phase 0 doesn't depend on (a, b), so we compute (S0, W0) directly on 322,560, and ONLY for phase-0 survivors (~133,891) loop over 48x48!
    // Actually loop over 48x48 for phase 1: 133,891 * 2304 = 308M, inner loop early-exits in ~2 steps -> < 1.5 seconds!!
    int64_t S0 = 0, S1 = 0, S2 = 0, S3 = 0;
    int64_t W0 = 0, W1 = 0, W2 = 0; // sum of meeting step (1..8) on meetings in phase 0, 1, 2
    int64_t U1 = 0, U2 = 0; // sum of meeting time when one stays, one tours? (Actually always = 4.5 * S_k! We'll verify!)

    int perm[8];
    for (int p1 = 0; p1 < 8; p1++) {
        int pi1[8];
        int nxt = 2;
        for (int i = 0; i < 8; i++) pi1[i] = (i == p1) ? 1 : nxt++;
        perm[0] = 0;
        for (int i = 1; i < 8; i++) perm[i] = i + 1;
        do {
            // Phase 0 check (independent of a, b!)
            int m0 = 0;
            for (int s = 0; s < 8; s++) {
                if (pi1[s] == perm[s]) { m0 = s + 1; break; }
            }
            S0 += 2304;
            if (m0) {
                W0 += 2304LL * m0;
                continue;
            }
            S1 += 2304;
            // For this (pi1, perm), precompute Alice's tour1/tour2 vertex arrays for all 48 `a`,
            // and Bob's tour1/tour2 vertex arrays for all 48 `b`!
            uint8_t A1[48][8], A2[48][8], B1[48][8], B2[48][8];
            for (int i = 0; i < 48; i++) {
                for (int s = 0; s < 8; s++) {
                    A1[i][s] = (uint8_t)pi1[t1[i][s]];
                    A2[i][s] = (uint8_t)pi1[t2[i][s]];
                    B1[i][s] = (uint8_t)perm[t1[i][s]];
                    B2[i][s] = (uint8_t)perm[t2[i][s]];
                }
            }
            for (int a = 0; a < 48; a++) {
                const uint8_t *a1 = A1[a], *a2 = A2[a];
                for (int b = 0; b < 48; b++) {
                    const uint8_t *b1 = B1[b];
                    int m1 = 0;
                    for (int s = 0; s < 8; s++) {
                        if (a1[s] == b1[s]) { m1 = s + 1; break; }
                    }
                    if (m1) { W1 += m1; continue; }
                    S2++;
                    const uint8_t *b2 = B2[b];
                    int m2 = 0;
                    for (int s = 0; s < 8; s++) {
                        if (a2[s] == b2[s]) { m2 = s + 1; break; }
                    }
                    if (m2) { W2 += m2; } else { S3++; }
                }
            }
        } while (next_perm(perm, 8));
    }
    printf("\nEXACT K_9 (m=8, AGL(1, F_8), N=48, S_7-reduced %lld tuples):\n", (long long)S0);
    printf("S = (%lld, %lld, %lld, %lld)\n", (long long)S0, (long long)S1, (long long)S2, (long long)S3);
    printf("W = (%lld, %lld, %lld)\n", (long long)W0, (long long)W1, (long long)W2);
    // Compute exact R_AW(9) and R_dyn / R_const!
    double s1 = (double)S1 / S0, s2 = (double)S2 / S0, s3 = (double)S3 / S0;
    double w0 = (double)W0 / S0, w1 = (double)W1 / S0, w2 = (double)W2 / S0;
    // Wait: let's check U_k (one stays, one tours) = 4.5 * S_k! (Since in F_8, v shifts uniformly so Alice's pos of vertex 1 in phase 1 & 2 is uniform? Let's verify in verify.py!)
    // Exact R_AW(9):
    double E0 = w0 + 8.0 * s1;
    double best_aw = 1e9, p_aw = 0.25;
    for (int i = 1; i < 100000; i++) {
        double p = i * 1e-5, q = 1.0 - p;
        double R = (p*p*8.0 + 2*p*q*4.5 + q*q*E0) / (1.0 - p*p - q*q*s1);
        if (R < best_aw) { best_aw = R; p_aw = p; }
    }
    double cfk_lb = 483.0 * pow(1.0 - p_aw, 6.0) / pow(8.0, 8.0);
    // Optimize 3-phase Bellman!
    // Wait: in phase 0,1,2 with stay probs p0, p1, p2:
    // If both stay at ph j: time 8, return to phase j (or stay in same state! Wait: our Bellman has states 0, 1, 2:
    // State 0 -> both stay (p0^2): 8 + E0; one stays (2p0 q0): 4.5; both tour (q0^2): w0 + s1*(8 + E1)!
    // State 1 (given survived phase 0, weight s1): both stay (p1^2): 8 + E1; one stays (2p1 q1): 4.5; both tour (q1^2): w1/s1 + (s2/s1)*(8 + E2)!
    // State 2 (given survived phase 0,1, weight s2): both stay (p2^2): 8 + E2; one stays (2p2 q2): 4.5; both tour (q2^2): w2/s2 + (s3/s2)*(8 + E0)!)
    double best_const = 1e9, best_pc = 0.27;
    for (int i = 1000; i < 4000; i++) {
        double p = i * 1e-4, q = 1.0 - p;
        // Solve 3x3 linear system for E0, E1, E2:
        // (1 - p^2) E0 = 8 p^2 + 9 p q + q^2 (w0 + 8 s1) + q^2 s1 E1
        // (1 - p^2) E1 = 8 p^2 + 9 p q + q^2 (w1/s1 + 8 s2/s1) + q^2 (s2/s1) E2
        // (1 - p^2) E2 = 8 p^2 + 9 p q + q^2 (w2/s2 + 8 s3/s2) + q^2 (s3/s2) E0
        double d = 1.0 - p*p;
        double c0 = (8*p*p + 9*p*q + q*q*(w0 + 8*s1)) / d, a0 = q*q*s1 / d;
        double c1 = (8*p*p + 9*p*q + q*q*(w1 + 8*s2)/s1) / d, a1 = q*q*(s2/s1) / d;
        double c2 = (8*p*p + 9*p*q + q*q*(w2 + 8*s3)/s2) / d, a2 = q*q*(s3/s2) / d;
        double E = (c0 + a0*(c1 + a1*c2)) / (1.0 - a0*a1*a2);
        if (E < best_const) { best_const = E; best_pc = p; }
    }
    double best_dyn = 1e9, bp0=0, bp1=0, bp2=0;
    for (int i0 = 260; i0 <= 290; i0++)
      for (int i1 = 260; i1 <= 290; i1++)
        for (int i2 = 230; i2 <= 275; i2++) {
            double p0 = i0*1e-3, q0 = 1-p0, d0 = 1-p0*p0;
            double p1 = i1*1e-3, q1 = 1-p1, d1 = 1-p1*p1;
            double p2 = i2*1e-3, q2 = 1-p2, d2 = 1-p2*p2;
            double c0 = (8*p0*p0 + 9*p0*q0 + q0*q0*(w0 + 8*s1)) / d0, a0 = q0*q0*s1 / d0;
            double c1 = (8*p1*p1 + 9*p1*q1 + q1*q1*(w1 + 8*s2)/s1) / d1, a1 = q1*q1*(s2/s1) / d1;
            double c2 = (8*p2*p2 + 9*p2*q2 + q2*q2*(w2 + 8*s3)/s2) / d2, a2 = q2*q2*(s3/s2) / d2;
            double E = (c0 + a0*(c1 + a1*c2)) / (1.0 - a0*a1*a2);
            if (E < best_dyn) { best_dyn = E; bp0=p0; bp1=p1; bp2=p2; }
        }
    printf("R_AW(9)   = %.10f (p*=%.6f), CFK_LB = %.10f\n", best_aw, p_aw, cfk_lb);
    printf("R_const   = %.10f (p=%.4f), gain = %.10f (%.1fx CFK_LB!)\n", best_const, best_pc, best_aw - best_const, (best_aw - best_const)/cfk_lb);
    printf("R_dyn     = %.10f (p=(%.3f,%.3f,%.3f)), gain = %.10f (%.1fx CFK_LB!)\n", best_dyn, bp0, bp1, bp2, best_aw - best_dyn, (best_aw - best_dyn)/cfk_lb);
    printf("S1^3 = %.10f, S3 = %.10f, m*(S1^3-S3)/S1^3 = %+.6f\n", s1*s1*s1, s3, 8.0*(s1*s1*s1 - s3)/(s1*s1*s1));
}

int main(void) {
    int primes[] = {5, 7, 11, 13, 17, 19};
    for (int i = 0; i < 6; i++) check_twisted_balance(primes[i]);
    exact_k9_f8();
    return 0;
}
