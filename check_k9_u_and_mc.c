#include <stdio.h>
#include <stdint.h>
#include <math.h>
static int f8_mul(int a, int b) {
    int r = 0;
    for (int i = 0; i < 3; i++) {
        if (b & (1 << i)) r ^= a;
        int hi = a & 4; a = (a << 1) & 7; if (hi) a ^= 3;
    }
    return r;
}
static int next_perm(int *a, int n) {
    int i = n - 2; while (i >= 0 && a[i] >= a[i + 1]) i--; if (i < 0) return 0;
    int j = n - 1; while (a[j] <= a[i]) j--;
    int t = a[i]; a[i] = a[j]; a[j] = t;
    for (int l = i + 1, r = n - 1; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    return 1;
}
static uint64_t rng = 0xabcdef0123456789ULL;
static inline uint64_t xr(void) { uint64_t x = rng; x^=x<<13; x^=x>>7; x^=x<<17; return rng=x; }
int main(void) {
    int t1[48][8], t2[48][8], s1[48][8], s2[48][8], idx = 0;
    for (int u = 2; u < 8; u++)
      for (int v = 0; v < 8; v++) {
          for (int y = 0; y < 8; y++) {
              int x1 = f8_mul(u, y) ^ v, x2 = y ^ x1;
              s1[idx][y] = x1; s2[idx][y] = x2;
              t1[idx][x1] = y; t2[idx][x2] = y;
          }
          idx++;
      }
    int64_t S0=0,S1=0,S2=0,S3=0,U0=0,U1=0,U2=0;
    int perm[8];
    for (int p1 = 0; p1 < 8; p1++) {
        int pi1[8], nxt = 2;
        for (int i = 0; i < 8; i++) pi1[i] = (i == p1) ? 1 : nxt++;
        perm[0] = 0; for (int i = 1; i < 8; i++) perm[i] = i + 1;
        do {
            int p0b = 0; for (int i = 0; i < 8; i++) if (perm[i] == 0) { p0b = i; break; }
            S0 += 2304; U0 += 2304LL * ((p1 + 1) + (p0b + 1));
            int m0 = 0; for (int s = 0; s < 8; s++) if (pi1[s] == perm[s]) { m0 = 1; break; }
            if (m0) continue;
            S1 += 2304;
            uint8_t A1[48][8], B1[48][8];
            int hitA1[48], hitB1[48], hitA2[48], hitB2[48];
            for (int i = 0; i < 48; i++) {
                hitA1[i] = s1[i][p1] + 1; hitB1[i] = s1[i][p0b] + 1;
                hitA2[i] = s2[i][p1] + 1; hitB2[i] = s2[i][p0b] + 1;
                for (int s = 0; s < 8; s++) { A1[i][s] = pi1[t1[i][s]]; B1[i][s] = perm[t1[i][s]]; }
            }
            for (int a = 0; a < 48; a++) {
                const uint8_t *a1 = A1[a];
                for (int b = 0; b < 48; b++) {
                    U1 += hitA1[a] + hitB1[b];
                    const uint8_t *b1 = B1[b];
                    int m1 = 0; for (int s = 0; s < 8; s++) if (a1[s] == b1[s]) { m1 = 1; break; }
                    if (m1) continue;
                    S2++; U2 += hitA2[a] + hitB2[b];
                }
            }
        } while (next_perm(perm, 8));
    }
    printf("U0 == 9*S0? %s (%lld vs %lld)\n", U0 == 9*S0 ? "EXACT" : "DIFF", (long long)U0, (long long)(9*S0));
    printf("U1 == 9*S1? %s (%lld vs %lld)\n", U1 == 9*S1 ? "EXACT" : "DIFF", (long long)U1, (long long)(9*S1));
    printf("U2 == 9*S2? %s (%lld vs %lld)\n", U2 == 9*S2 ? "EXACT" : "DIFF", (long long)U2, (long long)(9*S2));
    // Literal 500k K_9 Monte Carlo (dyn 11/40, 10/37, 1/4)
    double ps[3] = {11.0/40.0, 10.0/37.0, 0.25};
    double sumT=0, sumT2=0; int trials = 500000;
    for (int tr = 0; tr < trials; tr++) {
        int T = 0, met = 0;
        while (!met) {
            int pi1[8] = {1,2,3,4,5,6,7,8}, pi2[8] = {0,2,3,4,5,6,7,8};
            for (int i = 7; i > 0; i--) { int j = xr()%(i+1), tmp=pi1[i]; pi1[i]=pi1[j]; pi1[j]=tmp; }
            for (int i = 7; i > 0; i--) { int j = xr()%(i+1), tmp=pi2[i]; pi2[i]=pi2[j]; pi2[j]=tmp; }
            int a = xr() % 48, b = xr() % 48;
            for (int ph = 0; ph < 3 && !met; ph++) {
                int sA = ((xr() >> 11) * (1.0/9007199254740992.0)) < ps[ph];
                int sB = ((xr() >> 11) * (1.0/9007199254740992.0)) < ps[ph];
                for (int s = 0; s < 8; s++) {
                    T++;
                    int vA = sA ? 0 : pi1[ph==0 ? s : (ph==1 ? t1[a][s] : t2[a][s])];
                    int vB = sB ? 1 : pi2[ph==0 ? s : (ph==1 ? t1[b][s] : t2[b][s])];
                    if (vA == vB) { met = 1; break; }
                }
                if (sA && sB && !met) ph--;
                if (0) {
                }
            }
        }
        sumT += T; sumT2 += (double)T * T;
    }
    double mT = sumT / trials, se = sqrt((sumT2/trials - mT*mT)/trials);
    printf("Literal K_9 MC (500k): %.6f +/- %.6f (exact = 7.522946, z = %+.2f)\n", mT, se, (mT - 7.52294637)/se);
    return 0;
}
