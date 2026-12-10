#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static inline int rand_int(int n) { return (int)(xorshift64() % (uint64_t)n); }
static inline double rand_dbl(void) { return (xorshift64() >> 11) * (1.0 / 9007199254740992.0); }

// Exact R_AW(n) for complete graph K_n (m = n - 1)
static double compute_R_AW(int n, double *p_opt_out) {
    double m = (double)(n - 1);
    // Derangement probability S1 = D_m / m!
    // Wait: in phase 1 (stay prob p):
    //   both stay (p^2): meet prob 0, time m (Wait: stay for m steps -> time = m, survive prob 1)
    //   one stays, one tours (2p(1-p)): meet prob 1 (at step 1..m uniformly -> mean time (m+1)/2), survive 0
    //   both tour ((1-p)^2): meet at first hit of random perm -> survival = S1, mean time = U1?
    // Let's compute exact S1, W1 directly for m <= 20:
    // Actually for random bijection pi on {0..m-1} (pi_1 = id, pi_2 = random perm of {0..m-1} with 0->1... wait):
    // Standard Anderson-Weber phase of length m:
    //   Stay prob p (stays at start vertex for m steps), Tour prob 1-p (visits all m other vertices in uniform random order).
    //   Let's compute exact phase-1 (S1, W1) for K_n (distinct start vertices 0 and 1):
    //   If both stay: survive=1, time=m.
    //   If one stays, one tours: meet at step t in {1..m} unif -> survive=0, E[time]=(m+1)/2.
    //   If both tour: Alice visits a perm of {1..m} (with 1 at pos a in {0..m-1}), Bob visits a perm of {0,2..m} (with 0 at pos b in {0..m-1}).
    //   Wait: Alice and Bob NEVER meet at step t if Alice is at 1 (Bob can't be at 1) or Bob is at 0 (Alice can't be at 0).
    //   They meet at step t iff Alice(t) == Bob(t) in {2..m} (m-1 shared vertices!).
    //   More precisely, for K_n (n = m+1):
    //   Exact S1 = sum_{j=0}^{m-1} (-1)^j * C(m-1, j) * (m - j)! / m!  ? Let's verify via exact formula:
    //   For K_4 (m=3): S1 = 1/2 = 0.5? Wait: earlier K_5 (m=4): S1 = 11/24, U1 = 5, W1 = 115/96.
    //   For K_6 (m=5): S1 = 53/120, U1 = 6, W1 = 73/50.
    //   Check: S1(m) = (1/m!) * sum_{j=0}^{m-1} (-1)^j * C(m-1, j) * (m - j)!
    //          m=3: (6 - 2*2 + 1*1)/6 = 3/6 = 1/2!
    //          m=4: (24 - 3*6 + 3*2 - 1*1)/24 = 11/24!
    //          m=5: (120 - 4*24 + 6*6 - 4*2 + 1)/120 = 53/120!
    //   EXACT! And exact W1 (expected time given both tour, counted up to m):
    //   E[min(T, m)] = sum_{t=0}^{m-1} P(no meeting in first t steps)!
    //   P(no meeting in first t steps) = (1 / (m!/(m-t)!)) * ... wait: by inclusion-exclusion on j collisions in first t steps:
    //   P(survive t steps) = sum_{j=0}^{min(t, m-1)} (-1)^j * C(t, j) * P(m-1, j) / P(m, j) ... wait:
    //   Let's check m=4: t=0: 1; t=1: 1 - 3/16 = 13/16; ...
    //   Actually P(j specific steps in {1..t} have match):
    //   Choose j vertices from m-1 shared: P(m-1, j). Place them at those j steps in Alice & Bob: prob = 1 / (P(m, j))^2 * P(m, j)?
    //   No: Alice's tuple of length t has P(m, t) choices, Bob's has P(m, t) choices.
    //   Fixing j steps to agree on j distinct shared vertices: P(m-1, j) * P(m-j, t-j)^2 / P(m, t)^2 = P(m-1, j) / P(m, j)^2 * ...
    //   Simplify: P(m-j, t-j) / P(m, t) = 1 / P(m, j)! Wait: P(m, t) = P(m, j) * P(m-j, t-j)!
    //   SO P(survive t steps) = sum_{j=0}^{min(t, m-1)} (-1)^j * C(t, j) * P(m-1, j) / (P(m, j))^2 * P(m, j)?
    //   Wait: for j=1: C(t, 1) * (m-1) / m^2! Check m=4, t=1: 1 - 3/16 = 13/16.
    //   Check m=4, sum_{t=0}^3 P(survive t):
    //   Actually W1 = sum_{t=1}^m P(survive t-1) - wait: if they meet at step t (1<=t<=m), time is t. If survive m steps, contribution to E[T_phase] is m.
    //   Yes! E[T_phase] = sum_{t=0}^{m-1} P(survive t steps)!
    //   Wait: at t=4 (m=4):
    //   j=0: 1
    //   j=1: -C(t,1)*(m-1)/m^2
    //   j=2: +C(t,2)*(m-1)*(m-2)/(m*(m-1))^2 = C(t,2)*(m-2)/(m^2*(m-1))
    //   In general, choosing j steps, j distinct vertices from m-1 (ordered): P(m-1, j), prob Alice hits them at those j steps = 1/P(m, j), Bob hits them = 1/P(m, j).
    //   So term is (-1)^j * C(t, j) * P(m-1, j) / P(m, j)^2!
    //   Wait: at t=m, sum_{j=0}^{m-1} (-1)^j * C(m, j) * P(m-1, j) / P(m, j)^2 = sum (-1)^j * (m! / (j!(m-j)!)) * ((m-1)!/(m-1-j)!) / (m!/(m-j)!)^2
    //   = sum (-1)^j * (m-j)! * (m-1)! / (j! * (m-1-j)! * m!) = (1/m!) * sum (-1)^j * C(m-1, j) * (m-j)! = S1!
    //   CHECK m=4:
    //   t=0: 1
    //   t=1: 1 - 3/16 = 13/16
    //   t=2: 1 - 6/16 + 1*6/(144) = 1 - 3/8 + 1/24 = 2/3
    //   t=3: 1 - 9/16 + 3*6/144 - 1*6/576 = 7/16 + 1/8 - 1/96 = 53/96
    //   Sum = 1 + 13/16 + 2/3 + 53/96 = (96 + 78 + 64 + 53)/96 = 291/96!
    //   Wait: in our notation earlier, U1=5, W1=115/96? Ah, W1 was E[T_phase] - m*S1 = 291/96 - 4*(11/24) = (291 - 176)/96 = 115/96!!
    //   BOOM!! EXACT MATCH!!
    double S1 = 0.0, E_both_tour = 0.0;
    for (int t = 0; t <= n - 1; t++) {
        double p_surv = 0.0;
        double C_tj = 1.0, P_m1_j = 1.0, P_m_j = 1.0;
        for (int j = 0; j <= t && j <= n - 2; j++) {
            double term = C_tj * P_m1_j / (P_m_j * P_m_j);
            p_surv += (j & 1) ? -term : term;
            C_tj *= (double)(t - j) / (double)(j + 1);
            P_m1_j *= (double)(n - 2 - j);
            P_m_j *= (double)(n - 1 - j);
        }
        if (t < n - 1) E_both_tour += p_surv;
        else S1 = p_surv;
    }
    // R(p) = [ p^2 * m + 2p(1-p)*(m+1)/2 + (1-p)^2 * E_both_tour ] / [ 1 - p^2 - (1-p)^2 * S1 ]
    double best_R = 1e9, best_p = 0.25;
    for (int i = 1; i < 100000; i++) {
        double p = i * 1e-5;
        double q = 1.0 - p;
        double num = p * p * m + 2.0 * p * q * (m + 1.0) * 0.5 + q * q * E_both_tour;
        double den = 1.0 - p * p - q * q * S1;
        double R = num / den;
        if (R < best_R) { best_R = R; best_p = p; }
    }
    if (p_opt_out) *p_opt_out = best_p;
    return best_R;
}

// Compute exact phase-3 survival S3 and moments for a Latin-transversal family!
// Actually, let's run a literal end-to-end 2-player K_{m+1} simulation (ZERO shortcuts!)
// Strategy: 3-phase cycle. Each player independently draws:
//   - a uniform random bijection pi from {0..m-1} to K_{m+1} \ {start}
//   - a uniform random transversal index idx from the family T (of size N_T)
//   - tours: t0(x) = x, t1(x) = s1^{-1}(x), t2(x) = s2^{-1}(x) where s2(y) = L[y][s1(y)]
//   - in phase j in {0, 1, 2}, stay with prob p[j], else tour vertex pi[t_j(step)] for step=0..m-1.
//   - if not met after 3 phases, reset independently!

typedef struct {
    int m;
    int n_trans;
    int *t1; // [n_trans * m]
    int *t2; // [n_trans * m]
} Strat;

static void build_twisted_2p(int p, Strat *st) {
    int m = 2 * p;
    int k = (p - 1) / 2;
    int *L = malloc((size_t)m * m * sizeof(int));
    for (int b1 = 0; b1 < 2; b1++)
      for (int x = 0; x < p; x++)
        for (int b2 = 0; b2 < 2; b2++)
          for (int y = 0; y < p; y++)
            L[(b1*p + x)*m + (b2*p + y)] = ((b1 ^ b2 ^ (x == y)) * p) + ((x + y) % p);

    int t1_base[64], tp_base[64];
    t1_base[0] = 0;
    for (int x = 1; x <= k; x++) t1_base[x] = p + (x - 1);
    for (int x = k + 1; x < p; x++) t1_base[x] = x - k;
    t1_base[p + 0] = 2 * k;
    for (int x = 1; x <= k + 1; x++) t1_base[p + x] = p + (x + k - 1);
    for (int x = k + 2; x < p; x++) t1_base[p + x] = x - 1;

    for (int x = 0; x < p; x++) {
        tp_base[x] = x;
        tp_base[p + x] = p + ((x + 1) % p);
    }

    int orb_sz = 4 * p * (p - 1);
    int total = (p - 2) * orb_sz + orb_sz; // = 4 * p * (p - 1)^2
    st->m = m;
    st->n_trans = total;
    st->t1 = malloc((size_t)total * m * sizeof(int));
    st->t2 = malloc((size_t)total * m * sizeof(int));

    int idx = 0;
    int s1[64], s2[64];
    for (int rep = 0; rep < p - 1; rep++) {
        int *base = (rep < p - 2) ? t1_base : tp_base;
        for (int u = 1; u < p; u++) {
            for (int c = 0; c < p; c++) {
                for (int d1 = 0; d1 < 2; d1++) {
                    for (int d2 = 0; d2 < 2; d2++) {
                        for (int i = 0; i < m; i++) {
                            int b1 = i / p, x = i % p;
                            int b2 = base[i] / p, y = base[i] % p;
                            int ni = (b1 ^ d1) * p + ((u * x + c) % p);
                            int nj = (b2 ^ d2) * p + ((u * y + c) % p);
                            s1[ni] = nj;
                        }
                        for (int y = 0; y < m; y++) s2[y] = L[y * m + s1[y]];
                        // Invert s1 and s2!
                        for (int y = 0; y < m; y++) {
                            st->t1[idx * m + s1[y]] = y;
                            st->t2[idx * m + s2[y]] = y;
                        }
                        idx++;
                    }
                }
            }
        }
    }
    free(L);
}

static void build_kronecker_F4_odd(int r, Strat *st) {
    // F4 Latin square + 3-transversal family (actually 4 disjoint transversals from F4 multiplication by 2!)
    // In F4 = {0,1,2,3} with + = XOR, *2 = (0,2,3,1): L(a,b) = a ^ b, s_c(a) = (mul2[a]) ^ c -> a ^ mul2[a] = mul3[a] (bijection!)
    // Wait: F4 has 4 disjoint transversals covering every cell ONCE!
    // Cyclic odd r has r disjoint transversals s_c(x) = (x + c) % r covering every cell ONCE!
    // Kronecker product of F4 and Z_r has m = 4r, 4r disjoint transversals covering every cell ONCE!
    int mul2[4] = {0, 2, 3, 1};
    int m = 4 * r;
    st->m = m;
    st->n_trans = m;
    st->t1 = malloc((size_t)m * m * sizeof(int));
    st->t2 = malloc((size_t)m * m * sizeof(int));
    int idx = 0;
    for (int c1 = 0; c1 < 4; c1++) {
        for (int c2 = 0; c2 < r; c2++) {
            for (int a = 0; a < 4; a++) {
                for (int x = 0; x < r; x++) {
                    int y = a * r + x;
                    int b = mul2[a] ^ c1;
                    int z = (x + c2) % r;
                    int s1 = b * r + z;
                    int s2 = (a ^ b) * r + ((x + z) % r);
                    st->t1[idx * m + s1] = y;
                    st->t2[idx * m + s2] = y;
                }
            }
            idx++;
        }
    }
}

static void random_perm(int *arr, int m) {
    for (int i = m - 1; i > 0; i--) {
        int j = rand_int(i + 1);
        int tmp = arr[i]; arr[i] = arr[j]; arr[j] = tmp;
    }
}

static void sim_K(const char *label, const Strat *st, double p_stay, int trials) {
    int m = st->m;
    int n = m + 1;
    double p_aw = 0.0;
    double R_aw = compute_R_AW(n, &p_aw);
    double cfk_lb = 483.0 * pow(1.0 - p_aw, 6.0) / pow((double)m, 8.0);
    if (p_stay < 0) p_stay = p_aw;

    int pi1[64], pi2[64];
    double sum_T = 0.0, sum_T2 = 0.0;
    for (int tr = 0; tr < trials; tr++) {
        int T = 0;
        int met = 0;
        while (!met) {
            // Alice starts at 0, visits {1..m}; Bob starts at 1, visits {0, 2..m}
            for (int i = 0; i < m; i++) pi1[i] = i + 1;
            pi2[0] = 0;
            for (int i = 1; i < m; i++) pi2[i] = i + 1;
            random_perm(pi1, m);
            random_perm(pi2, m);
            int id1 = rand_int(st->n_trans);
            int id2 = rand_int(st->n_trans);
            const int *a1 = st->t1 + id1 * m, *a2 = st->t2 + id1 * m;
            const int *b1 = st->t1 + id2 * m, *b2 = st->t2 + id2 * m;

            for (int ph = 0; ph < 3 && !met; ph++) {
                int sA = (rand_dbl() < p_stay);
                int sB = (rand_dbl() < p_stay);
                for (int step = 0; step < m; step++) {
                    T++;
                    int vA = sA ? 0 : pi1[(ph == 0) ? step : (ph == 1 ? a1[step] : a2[step])];
                    int vB = sB ? 1 : pi2[(ph == 0) ? step : (ph == 1 ? b1[step] : b2[step])];
                    if (vA == vB) { met = 1; break; }
                }
            }
        }
        sum_T += (double)T;
        sum_T2 += (double)T * (double)T;
    }
    double mean = sum_T / trials;
    double se = sqrt((sum_T2 / trials - mean * mean) / trials);
    double gain = R_aw - mean;
    printf("%-22s K_%-2d (m=%2d): R_AW=%.6f  R_MC=%.6f +/- %.6f  gain=%+.6f (z=%+.2f)  vs_CFK_LB=%.0fx\n",
           label, n, m, R_aw, mean, se, gain, gain / se, gain / cfk_lb);
}

int main(void) {
    Strat st;
    build_twisted_2p(5, &st);
    sim_K("Twisted L_10 (2*5)", &st, -1.0, 2000000);
    free(st.t1); free(st.t2);

    build_kronecker_F4_odd(3, &st);
    sim_K("Kronecker F4xZ3 (12)", &st, -1.0, 2000000);
    free(st.t1); free(st.t2);

    build_twisted_2p(7, &st);
    sim_K("Twisted L_14 (2*7)", &st, -1.0, 2000000);
    free(st.t1); free(st.t2);
    return 0;
}
