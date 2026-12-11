# Adversarial Alpöge B.6 Blind-Critic Audit: DOI-75 (Symmetric Rendezvous on Complete Graphs $K_n$)

**Date:** 2026-12-11  
**Target Manuscript Venue:** *SIAM Journal on Discrete Mathematics (SIDMA)*  
**Audited Repositories:**
- Primary: [`/home/jrob1/projects/symmetric-rendezvous-all-n`](file:///home/jrob1/projects/symmetric-rendezvous-all-n) (`SymmetricRendezvousAllN.lean`, `verify.py`, C verifiers)
- Companions:
  - [`symmetric-rendezvous-latin-all-n`](file:///home/jrob1/projects/symmetric-rendezvous-latin-all-n) ($K_7$, $K_8$ 133-orthomorphisms, all-odd collapse)
  - [`symmetric-rendezvous-agl-family`](file:///home/jrob1/projects/symmetric-rendezvous-agl-family) ($\mathrm{AGL}(1, \mathbb{F}_q)$ $k$-phase pencils, $K_8$ $\mathbb{F}_7$ record, $\Omega(1)$ asymptotics)
  - [`symmetric-rendezvous-k4-record`](file:///home/jrob1/projects/symmetric-rendezvous-k4-record) ($K_4$ 4-phase 28-sequence record)
  - [`symmetric-rendezvous-k5-record`](file:///home/jrob1/projects/symmetric-rendezvous-k5-record) ($K_5$ 3-phase 8-sequence $A_4$ record)
  - [`symmetric-rendezvous-k6-record`](file:///home/jrob1/projects/symmetric-rendezvous-k6-record) ($K_6$ 3-phase 15-sequence $\mathrm{AGL}(1, \mathbb{F}_5)$ record)

---

## Executive Verdict: **CONDITIONAL SIGN-OFF**

**Summary:** Every single Lean 4.36.0 proof across all six repositories compiles cleanly with `0` errors, `0` `sorry`, `0` `native_decide`, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]` or empty), and all six independent `verify.py` suites pass 100% of checks (exact moments, Bellman fixed points, 60-digit Decimal baselines, and literal unreduced Monte Carlo with `0` phase desynchronizations). The mathematical core — Three-Way Collapse, cell-balanced $3m - 2$ exact mean, Kronecker closure, the twisted $L_{2p}$ 2-orbit family, the $\mathrm{AGL}(1,\mathbb{F}_q)$ affine pencil-collapse theorem, and the exact rational world records on $K_4, K_5, K_6, K_7, K_8, K_9$ — is **mathematically sound and verified**.

However, **four substantive P1 caveats** (and two P2 editorial items) MUST be stated accurately in the *SIDMA* manuscript to survive hostile peer review without overclaiming:

1. **[P1 — CRITICAL FOR SIDMA] Gap between $\mathbb{E}[|E(H)|] = 3m - 2$ (`universal_all_m_ge_3_latin_collapse`) and beating Anderson–Weber ($S_3 < S_1^3$):**  
   The Lean theorem `universal_all_m_ge_3_latin_collapse` proves the **combinatorial** existence of a cell-balanced family achieving exact mean forbidden edges $\mathbb{E}[|E(H)|] = 3m - 2$ for every $m \ge 3$. It does **not** by itself imply $S_3 < S_1^3$ or $R(K_{m+1}) < R_{\mathrm{AW}}(K_{m+1})$ for the specific $c = 1$ witnesses used in the base case (`oddCellBalanced`, `f4CellBalanced`)! Because $c = 1$ has $|\mathcal{T}| = m$ and repeat probability $\Pr[a = b] = 1/m$, the Jensen variance penalty from $\exp(-|E(H)|/m)$ yields
   $$S_3(\text{oddCellBalanced}) = \frac{1}{m} S_1 + \left(1 - \frac{1}{m}\right) S_3^{\text{3-reg}} \approx e^{-3} + \frac{e^{-1} - e^{-3}}{m} \approx e^{-3} + \frac{0.3181}{m} > S_1^3 \approx e^{-3},$$
   which **loses** to Anderson–Weber as $m \to \infty$ despite having $\mathbb{E}[|E(H)|] = 3m - 2$!  
   *Resolution for SIDMA:* State clearly that `universal_all_m_ge_3_latin_collapse` establishes the universal combinatorial $+1$ forbidden-edge mean theorem for all $m \ge 3$, while translating $\mathbb{E}[|E(H)|] = 3m - 2$ into a strict asymptotic rendezvous improvement ($\Omega(1)$ constant gain over `AW(n)`) additionally requires **bounded overlap second moment** $\mathbb{E}[\mathrm{eq}(a,b)^2] = o(m)$ (equivalently, vanishing repeat atom $\Pr[a = b] = o(1/m)$) — which IS achieved by the multi-orbit / high-multiplicity families (`AGL(1, F_q)` with $c = q - k + 1$, `Z_7` 133-orthomorphisms with $c = 19$, `MC6_05` with $c = 4$, `AGL(1, F_8)` with $c = 6$, and `twisted_2p_cell_balanced` with $\Pr[a=b] = O(p^{-2})$, verified by exact orbit-invariant rook-DP on $K_{11}$ to yield $S_3 = 0.0625327 < S_1^3 = 0.0662666$, $m(S_1^3-S_3)/S_1^3 = +0.5635$).

2. **[P1 — LITERATURE ACCURACY] Do not repeat the `agl-family` README overclaim regarding $n = 4$:**  
   `symmetric-rendezvous-agl-family/README.md` (line 5) states *"For 35 years, the Anderson–Weber (1990) i.i.d. tour strategy $R_{\mathrm{AW}}(K_n)$ stood unbeaten for all $n \ge 4$."* This is **false for $n = 4$**: Richard Weber (2009, `arXiv:0912.0670`, *"The Anderson-Weber strategy is not optimal for symmetric rendezvous search on $K_4$"*) already beat `AW(4)` (`3.4245180421` vs `3.4246647251`). Notice `k4-record/README.md` correctly cites Weber (2009). The *SIDMA* manuscript must credit Weber (2009) for $n = 4$ and Cembrano–Fischer–Klimm (2026, `arXiv:2604.02058`) for the first uniform construction beating `AW(n)` for all finite $n \ge 4$ (and first disproof for all $n \ge 5$).

3. **[P1 — STAY-VS-MOVE IDENTITY $U_j \equiv n S_j$] Exact for shift-closed families, FALSE in general (specifically fails at Phase 2 for `MC6_05` on $K_7$):**  
   The manuscript must **not** claim $U_j \equiv n S_j$ universally for arbitrary cell-balanced Latin-transversal families.
   - **When it holds identically:** Whenever the transversal family is closed under a transitive step-index shift action $(s \mapsto s + c$ or $s \oplus c)$ applied simultaneously to both players (which preserves phase-0 and phase-1 survival while cycling each player's home-visit step uniformly over $\{1, \dots, m\}$). This covers `AGL(1, F_q)` ($K_5, K_6, K_8, K_9$), shift-closed $\mathbb{Z}_m$ orthomorphisms ($K_8$ 133-orth), and the $S_3$-symmetrized $K_4$ family.
   - **Explicit counterexample in our own dataset:** For `MC6_05` on $K_7$ ($m = 6$, non-group Latin square), $U_0 = 7 S_0$ and $U_1 = 7 S_1$ hold, **but at Phase 2** $U_2 = 3{,}264{,}384 \neq 3{,}265{,}584 = 7 S_2$ (smaller by `1,200`, i.e., $U_2 / S_2 \approx 6.997428 < 7$). Encouragingly, `SymmetricRendezvousLatinAllN.lean` and `verify.py` **already use the exact value `k7U2 = 3264384`** rather than $7 S_2$, so the $K_7$ record is 100% exact!

4. **[P1 — TRUST BOUNDARY & FORMALIZATION SCOPE] Sharp split between $K_4$–$K_6$ (full moment enumeration inside Lean) vs $K_7$–$K_9$ (external exact moment enumeration):**  
   - **End-to-end finite-combinatorial certification inside Lean ($K_4, K_5, K_6$):** `SymmetricRendezvousK4.lean`, `SymmetricRendezvousK5.lean`, and `SymmetricRendezvousK6.lean` prove `totalStats_eq` **inside the Lean kernel** (covering all `46,656`, `36,864`, and `3,240,000` tuples respectively, via proved algebraic group/block reductions with `0 native_decide`), along with `pi1`/`pi2` bijections, $S_m$-relabeling bijections, zero-communication synchronization, Bellman existence/uniqueness, and record inequalities.
   - **Hybrid certification ($K_7, K_8, K_9$):** `SymmetricRendezvousAllN.lean`, `SymmetricRendezvousLatinAllN.lean`, and `SymmetricRendezvousAglFamily.lean` prove the general algebraic/combinatorial theorems (`latin_three_way_collapse`, `cell_balanced_exact_mean_edges`, `universal_all_m_ge_3_latin_collapse`, `universal_affine_pencil_all_primes`), the global rational `AW(n)` lower bounds, Bellman fixed-point existence/uniqueness, and record inequalities **inside Lean**, while the integer moment counts `S, W, U` (`2.49M` tuples for $K_7$, `43.2M` / `89.2M` for $K_8$, `743.2M` for $K_9$) are computed **externally** by exact C/Python enumerators (and for $K_9$, independently cross-checked for `S0..S3` and `W0` by a pure-Python rook-polynomial DP with zero tuple-enumeration dependence).
   - **Minor asymmetry on `p*_AW` monotonicity in Lean:** Only `SymmetricRendezvousAllN.lean` (`K_9`) proves the derivative sign lemma `k9_aw_deriv_neg_le_027525` certifying $p^*_{\mathrm{AW}}(9) > 0.27525$ inside Lean; `SymmetricRendezvousLatinAllN.lean` ($K_7, K_8$) and `SymmetricRendezvousAglFamily.lean` ($K_8$) verify $p^*_{\mathrm{AW}}(7) > 0.2842$ and $p^*_{\mathrm{AW}}(8) > 0.2791$ externally to 60 decimal digits in `verify.py` (which is already transparently noted in `agl-family/README.md` line 56, though not explicitly called out in `latin-all-n/README.md`).

---

## 1. Exact Bibliographic & Literature Audit

Verified via web search and exact algebraic cross-check:

| Citation | Exact Bibliographic Metadata | Verified Mathematical Content & Model Convention |
|---|---|---|
| **Anderson & Weber (1990)** | E. J. Anderson & R. R. Weber, *"The Rendezvous Problem on Discrete Locations"*, *Journal of Applied Probability*, Vol. 27, No. 4 (Dec. 1990), pp. 839–851. | Introduces the $n$-location symmetric rendezvous problem and the canonical block-of-$(n-1)$ **Anderson–Weber (AW)** strategy (stay at home with prob $p$, else uniformly tour the other $n-1$ locations). Achieves asymptotic $c_{\mathrm{AW}} n$ with $c_{\mathrm{AW}} \approx 0.828885 < 0.829$. Note convention: under $t=1,2,\dots$ uniform-start placement, $E[T_{\mathrm{AW90}}] = 1 + \frac{n-1}{n} R_{\text{distinct}}$, giving $2$ for $n=2$ and $8/3$ for $n=3$; under distinct-start $t=1,2,\dots$, $R_{\text{distinct}}(K_2) = 2$ and $R_{\text{distinct}}(K_3) = 5/2$. |
| **Alpern (1995)** | S. Alpern, *"The Rendezvous Search Problem"*, *SIAM Journal on Control and Optimization*, Vol. 33, No. 3 (1995), pp. 673–683. | Formalizes general symmetric/asymmetric rendezvous search on compact metric spaces with isometry group $G$ (extending Alpern 1976 informal formulation). |
| **Alpern & Gal (2003)** | S. Alpern & S. Gal, *The Theory of Search Games and Rendezvous*, Kluwer Academic Publishers (later Springer), International Series in Operations Research & Management Science, Vol. 55, 2003 (ISBN 0-7923-7468-1). | Standard reference monograph; Book II covers symmetric and asymmetric rendezvous search including $K_n$. |
| **Weber (2009)** | R. R. Weber, *"The Anderson-Weber strategy is not optimal for symmetric rendezvous search on $K_4$"*, `arXiv:0912.0670` [math.OC, cs.GT], Dec. 2009 (6 pp.). | First disproof of AW optimality on $K_4$, achieving $R_{\text{distinct}} \approx 3.4245180421 < R_{\mathrm{AW}}(4) = \frac{15+\sqrt{681}}{12} \approx 3.4246647251$ ($\Delta \approx 0.000146683$). |
| **Weber (2012)** | R. R. Weber, *"Optimal Symmetric Rendezvous Search on Three Locations"*, *Mathematics of Operations Research*, Vol. 37, No. 1 (Jan. 2012), pp. 111–122. | Proves optimality of `AW(3)` ($p = 1/3$, $R_{\text{distinct}} = 5/2$) on $K_3$ — the first fully solved non-trivial symmetric rendezvous game. |
| **Cembrano, Fischer & Klimm (2026)** | J. Cembrano, F. A. Fischer & M. Klimm, *"Faster Symmetric Rendezvous on Four or More Locations"*, `arXiv:2604.02058` [math.OC; cs.GT], submitted **April 2, 2026**. | Proves `AW(n)` is suboptimal for every finite $n \ge 4$ via an explicit uniform 3-tour correlated strategy (`FSD(n)`) exploiting cliques in the complement of the derangement graph. Exact $n=4$ improvement: $\frac{8(1-\theta)^6}{81(8 - (3\theta^2 - 2\theta + 1)^3)}$ (algebraically verified here to match $R_{\text{distinct}}^{\mathrm{AW}}(4;\theta) - R_{\text{distinct}}^{\mathrm{FSD}}(4;\theta)$ with ratio `1.000000000000` identically!). For all $n \ge 5$, **Theorem 2** gives the analytical improvement lower bound $\Delta \ge \frac{483(1-\theta)^6}{(n-1)^8}$ ($\theta \in [0, 1)$). |

---

## 2. Adversarial Audit Across Shards A–D

### Shard A: Model Equivalence
- **Distinct-start vs. uniform-start convention:** Verified directly by computing `FSD(4)` from scratch in exact rational arithmetic (`fractions.Fraction`):
  - For $\theta \in \{1/3, 3/10, 1/4\}$, `R_distinct(AW(4); theta) - R_distinct(FSD(4); theta)` equals `32/28431`, `134456/89091171`, `8/3493`, matching CFK's exact expression $\frac{8(1-\theta)^6}{81(8-(3\theta^2-2\theta+1)^3)}$ with ratio **`1.000000000000`** (whereas $R_{\text{uncond}} = \frac{3}{4} R_{\text{distinct}}$ gives ratio `0.750000000000`).
  - Thus all six repositories use the **exact distinct-start $R_{\text{distinct}}$ convention** of Weber (2012) and Cembrano–Fischer–Klimm (2026), and cleanly report the unconditioned $t = 0, 1, 2, \dots$ conversion $R_{\text{uncond}} = \frac{n-1}{n} R_{\text{distinct}}$ (note: under the Anderson–Weber 1990 $t = 1, 2, \dots$ uniform-start indexing, $R_{\mathrm{AW90}} = 1 + \frac{n-1}{n} R_{\text{distinct}}$, so strategy differences $\Delta R$ are identical between $t \ge 0$ and $t \ge 1$ uniform-start models and equal to $\frac{n-1}{n}\Delta R_{\text{distinct}}$).
- **Zero-communication symmetry & phase synchronization:**
  - Players start at distinct vertices $h_1 \neq h_2$ with independent uniformly random private bijections $\pi_1, \pi_2$ fixing their respective homes.
  - Because each tour visits all $m = n - 1$ non-home locations, `(STAY, TOUR)` and `(TOUR, STAY)` meet with probability `1` during the $m$-step block, while `(STAY, STAY)` meets with probability `0`.
  - Conditional on **no meeting** in a block, a player who stayed deduces with probability `1` that the other player also stayed (both remain in phase $j$), and a player who toured deduces with probability `1` that the other player also toured (both advance to $(j+1) \bmod k$, drawing fresh independent $S_m$-relabelings and strategy parameters upon wrapping to phase $0$).
  - Every `verify.py` Monte Carlo simulation independently tracks `ph1` and `ph2` locally per player with zero shared state and confirms `0 desyncs` across `100,000`–`500,000` trials.
- **No hidden relabeling leak:** In `K4`, `K5`, `K6`, `verify.py` Check 3 explicitly expands the canonical strategy by all $m!$ permutations in $S_m$ (`168`, `192`, `1,800` sequences) and evaluates on **arbitrary fixed** $(\pi_1, \pi_2)$, recovering bit-for-bit identical canonical moments.

### Shard B: Multiset / `twisted_2p_cell_balanced` Validity
We audited `twisted_2p_cell_balanced` (`SymmetricRendezvousAllN.lean`, lines 918–2248) algebraically and numerically for $p = 5$ ($m = 10$, $K_{11}$) and $p = 7$ ($m = 14$, $K_{15}$):
1. **Valid symmetric mixed strategy:** The Lean list `T := (List.replicate (p - 2) orb1).flatten ++ orbp` is intentionally non-`Nodup` for two distinct reasons:
   - explicit `(p - 2)` replication of `orb1`, and
   - non-trivial stabilizer of `twistedTp` (size $p$: additive $c$-shifts fix `twistedTp` as a transversal, whereas `twistedT1` has trivial stabilizer size $1$ due to its unique diagonal cell $(0,0)$).
   - Sampling an index uniformly from `T` is **mathematically identical** to sampling from the **disjoint union of distinct transversals** with strictly positive rational probabilities summing to `1`:
     - **$p = 5$ ($m = 10$):** $|T| = 320$, `96` distinct transversals (`80` in `orb1` each with weight $3/320$, `16` in `orbp` each with weight $5/320$; `overlap = 0`).
     - **$p = 7$ ($m = 14$):** $|T| = 1{,}008$, `192` distinct transversals (`168` in `orb1` each with weight $5/1008$, `24` in `orbp` each with weight $7/1008$; `overlap = 0`).
   - Both players sample independently from this identical rational probability distribution $\mu_p$, which is a 100% valid symmetric mixed strategy on $K_{2p+1}$.
2. **Exactness of `latin_exact_forb_edges` and `cell_balanced_exact_mean_edges` (including self-pairs $a = b$):**
   - For any self-pair $a = b$ (whether identical list index or distinct list indices holding equal transversals), `a.s₁ y = b.s₁ y` holds for all $y \in \mathrm{Fin}\,m$, giving `forbDeg a a y = 1`, `totalForbEdges a a = m`, `eqCount a a = m`, and `m + 2*m = 3*m` identically.
   - Re-evaluating directly over the **distinct** transversal support with rational probability weights $\mu_p(a)\mu_p(b)$ confirms:
     - $p = 5$ ($m = 10$): $\Pr[a = b] = 7/640 \approx 0.010938$, $\mathbb{E}[\mathrm{eq}(a,b)] = 1$ (exact), $\mathbb{E}[|E(H_{a,b})|] = 28 = 3m - 2$ (exact), $\mathrm{Var}(|E(H_{a,b})|) = 777/80 = 9.7125$.
     - $p = 7$ ($m = 14$): $\Pr[a = b] = 1/189 \approx 0.005291$, $\mathbb{E}[\mathrm{eq}(a,b)] = 1$ (exact), $\mathbb{E}[|E(H_{a,b})|] = 40 = 3m - 2$ (exact).
3. **Actual 3-phase survival on $K_{11}$ ($m = 10$):** Using exact orbit-invariant rook-polynomial DP (verified invariant across multiple representatives of both orbits):
   - $S_1^{\mathrm{AW}}(11) = 1{,}468{,}457 / 3{,}628{,}800 \approx 0.4046673832$, $(S_1^{\mathrm{AW}})^3 \approx 0.0662665870$.
   - $S_2^{\text{tw}} \approx 0.1653825878$ (slightly above $(S_1^{\mathrm{AW}})^2 \approx 0.1637556910$ by $+0.001627$),
   - $S_3^{\text{tw}} \approx 0.0625326615 < (S_1^{\mathrm{AW}})^3 \approx 0.0662665870$ (diff $-0.0037339254$, scaled gain $m(S_1^3 - S_3)/S_1^3 = +0.563470 > 0$).
   - Unlike the $c = 1$ cyclic family (`oddCellBalanced`), `twisted_2p_cell_balanced` has $\Pr[a = b] = O(p^{-2})$, avoiding the $1/m$ repeat-atom catastrophe!

### Shard C: Bellman Renewal Equations, $U_j \equiv n S_j$, and Trust Boundary
- **3-Phase Cyclic Bellman Renewal Equations:** Audited line-by-line against the stochastic process.
  - At phase $j \in \{0, 1, 2\}$ (conditioned on event $\mathcal{E}_j$ of surviving phases $0, \dots, j-1$ in the current cycle, with count $S_j$):
    - `(STAY, STAY)` (prob $p_j^2$): adds $m$ steps; crucially, because no tour vertices are compared, the posterior distribution over $(\pi_1, \pi_2, a, b)$ conditioned on $\mathcal{E}_j$ is **invariant**, so the remaining expectation is identically $E_j$.
    - `(STAY, TOUR)` + `(TOUR, STAY)` (prob $p_j q_j$ each): meets with probability `1` with combined contribution $p_j q_j \cdot (U_j / S_j)$, where $U_j = \sum_{\omega \in \mathcal{E}_j} (T_{\mathrm{ST}}^{(j)}(\omega) + T_{\mathrm{TS}}^{(j)}(\omega))$.
    - `(TOUR, TOUR)` (prob $q_j^2$): contributes $q_j^2 \bigl(W_j / S_j + (S_{j+1} / S_j)(m + E_{(j+1) \bmod 3})\bigr)$.
  - Rearranging yields $(1 - p_j^2) S_j E_j = m p_j^2 S_j + p_j q_j U_j + q_j^2 (W_j + m S_{j+1}) + q_j^2 S_{j+1} E_{(j+1) \bmod 3}$, which matches `GenBellmanEq` in `SymmetricRendezvousAllN.lean`, `SymmetricRendezvousLatinAllN.lean`, `SymmetricRendezvousAglFamily.lean`, and `BellmanDyn`/`BellmanConst` in `K4`, `K5`, `K6` **verbatim**.
  - At $j = 2 \to 0$, fresh independent $S_m$-relabeling makes the entry into phase $0$ an exact renewal point. Since $0 < \prod_{j=0}^2 \frac{q_j^2 S_{j+1}}{(1-p_j^2)S_j} < 1$, the system has a unique positive fixed point (proved algebraically inside Lean via `lin_elim`/`lin_close`).
- **Stay-vs-Move Identity $U_j \equiv n S_j$:**
  - Proved algebraically above for shift-closed families (`AGL(1, F_q)` via $(v_1, v_2) \mapsto (v_1 + c, v_2 + c)$, and $\mathbb{Z}_m$ shift-closed orthomorphisms). Verified directly for `AGL(1, F_7)` on $K_8$ (`U1 = 9800 = 8*S1`, `U2 = 2800 = 8*S2` on a fixed phase-0 surviving pair), and verified exhaustively over all `743,178,240` tuples for $K_9$ (`check_k9_u_and_mc.c`: `U0 == 9*S0`, `U1 == 9*S1`, `U2 == 9*S2` exact) and `89,152,560` tuples for $K_8$ (`eval_k7_k8_ortho.c`).
  - **Crucial exception:** For `MC6_05` ($K_7$), $U_2 = 3{,}264{,}384 < 7 S_2 = 3{,}265{,}584$, properly handled without assuming $U_2 = 7 S_2$.
- **Exact Trust-Boundary Matrix:**

| Repository / Result | Proved Inside Lean 4.36.0 Kernel | Verified Externally (Python / C) |
|---|---|---|
| `K4` (`SymmetricRendezvousK4.lean`) | `pi1`/`pi2` bijections, $S_3$ relabeling, zero-comm sync, `meetST`/`meetTS` soundness, **full `46,656`-tuple `totalStats_eq`**, `BellmanDyn`/`BellmanConst` existence & uniqueness, rational bounds vs `AW(4)` and `> 2x` CFK `FSD(4)` (`0.00124873`). | $S_4$ edge-transitivity, full `168`-seq $S_3$-expansion on fixed $(\pi_1, \pi_2)$, renewal bridge, exact `FSD(4)` optimization $\Delta_{\mathrm{CFK}}^* < 0.00124873$, 100k MC (`0` desyncs). |
| `K5` (`SymmetricRendezvousK5.lean`) | $S_4$ bijections & relabeling, sync, `meetTT_sound`, **full `36,864`-tuple `totalStats_eq`**, `BellmanDyn`/`BellmanConst` existence & uniqueness, bounds vs `AW(5)` and `> 5.2x` exact `FSD(5)` (`0.00365882`). | $S_5$ edge-transitivity, `192`-seq $S_4$-expansion on fixed $(\pi_1, \pi_2)$, exact `FSD(5)` opt ($S_3 = 5/54$), 100k MC (`0` desyncs). |
| `K6` (`SymmetricRendezvousK6.lean`) | $S_5$ completeness & relabeling, sync, `meetTT_sound`, **full `3,240,000`-tuple `totalStats_eq`** (via proved $S_4$ orbit reduction), `BellmanDyn`/`BellmanConst` existence & uniqueness, bounds vs `AW(6)`, `> 5.55x` `FSD(6)`, `> 4.32x` `FSD(6)-adv`. | $S_6$ edge-transitivity, `1,800`-seq $S_5$-expansion on fixed $(\pi_1, \pi_2)$, exact `FSD(6)` & `FSD(6)-adv` opts, 100k MC (`0` desyncs). |
| `K7` & `K8` (`SymmetricRendezvousLatinAllN.lean`) | Universal 3-way collapse, `cell_balanced_exact_mean_edges`, all-odd family, `mc6_05` Latin & 24-transversal balance (`9216`), `AW(7)`/`AW(8)` global rational LBs, Bellman existence/uniqueness, record & CFK ratio inequalities. | `2,488,320`-tuple $K_7$ exact enumeration (pure Python), `89,152,560`-tuple $K_8$ exact enumeration (C), $p^*_{\mathrm{AW}}(7) > 0.2842$ & $p^*_{\mathrm{AW}}(8) > 0.2791$ (60-digit Decimal), literal MC (`0` desyncs). |
| `AGL` & `K8` (`SymmetricRendezvousAglFamily.lean`) | Universal $k$-phase affine pencil-collapse over arbitrary `FinField`, constructive `FinField (Fin p)` for all primes $p$, concrete $\mathbb{F}_4, \mathbb{F}_7$, `AW(8)` global LB, Bellman existence/uniqueness, record & CFK bounds. | `43,218,000`-tuple $K_8$ moments (pure Python bitmask), $U_j = 8 S_j$ check, $p^*_{\mathrm{AW}}(8) > 0.2791$ (60-digit Decimal), 200k MC (`0` desyncs), asymptotic $\Omega(1)$ limits. |
| `AllN` & `K9` (`SymmetricRendezvousAllN.lean`) | Universal 3-way collapse, Kronecker closure, all 5 base families (`odd`, `F4`, `MC6_05`, `F8`, `twisted_2p` for all odd primes $p \ge 5$), master `universal_all_m_ge_3_latin_collapse` for all $m \ge 3$, `f8_agl_exact_mean_edges` (`50688`), `AW(9)` global LB **AND** derivative proof `k9_aw_deriv_neg_le_027525` ($p^*_{\mathrm{AW}}(9) > 0.27525$), Bellman existence/uniqueness, `k9_record_bounds` (`> 3,700x` CFK LB). | `743,178,240`-tuple $K_9$ moments (`S, W, U == 9*S` via compiled C) + independent pure-Python rook-DP for `S0..S3` & `W0`, 60-digit Decimal `AW(9)`/`CFK`, 25k Python & 500k C literal MC (`0` desyncs). |

### Shard D: Lean Kernel & Axiom Hygiene
- **Zero unsafe constructs across all 6 `.lean` files:** `rg -n '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b'` returned **only** docstring comments (`0` code occurrences).
- **Direct execution with `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean <file>`:** All 6 files compiled with exit code `0` and zero warnings.
- **Axiom footprints (`#print axioms`):** Every printed theorem across all 6 files depends **exclusively** on subsets of `[propext, Classical.choice, Quot.sound]` (or empty `does not depend on any axioms`).
- **Vacuous-hypothesis check:** Audited `universal_all_m_ge_3_latin_collapse` (`hm : 3 ≤ m` -> inhabited `CellBalancedFamily m` with `0 < c`, `T.length = m * c`, exact cell count `c`, exact sum `|T|^2 * (3m - 2)`), `twisted_2p_cell_balanced` (`hk : 2 ≤ k`, `hp : IsPrime (2*k+1)` — instantiated for all odd primes $p \ge 5$ inside `exists_cell_balanced_all_m` via `exists_prime_dvd`), `k9_aw_strict_lower_bound` (`0 < pn`, `pn < pd`), `k9_aw_deriv_neg_le_027525` (`0 < pn`, `100000 * pn ≤ 27525 * pd`), and all `bellman_*_unique` theorems (accompanied by explicit `bellman_*_witness` theorems proving non-vacuous existence with positive denominators). **Zero vacuous hypotheses found.**

---

## 3. Master Verified Results Table ($K_4$ through $K_9$ & All-$n$)

All values independently verified by Lean 4.36.0 and `verify.py` (distinct-start convention $R_{\text{distinct}}$; unconditioned $t \ge 0$ is $R_{\text{uncond}} = \frac{n-1}{n} R_{\text{distinct}}$):

| Graph ($m$) | Family / Strategy | Stay Probs $p$ | Exact Rational $R_{\text{distinct}}$ | Decimal $R_{\text{distinct}}$ | $R_{\mathrm{AW}}(n)$ | Gain $\Delta$ vs AW | Multiple vs Exact CFK `FSD(n)` / Thm 2 LB |
|---|---|---|---|---:|---:|---:|---|
| $K_4$ ($m=3$) | 28-seq 4-phase ($S_3$-sym) dyn | $(9/28, 8/25, 6/19, 11/35)$ | `312453938641307 / 91303431424192` | `3.4221489134` | `3.4246647251` | `+0.0025158117` | **`2.015×` exact `FSD(4)` opt** (`17.15×` Weber 2009) |
| $K_4$ ($m=3$) | 28-seq 4-phase const | $9/28$ | `707748591659 / 206812825735` | `3.4221697283` | `3.4246647251` | `+0.0024949968` | `1.998×` `FSD(4)` opt (`2.003×` at $\theta_{\mathrm{AW}}$) |
| $K_5$ ($m=4$) | 8-seq $A_4$ 3-phase dyn | $(3/10, 7/24, 4/17)$ | `2979812177 / 708631196` | `4.2050253980` | `4.2241467547` | `+0.0191213566` | **`5.23×` exact `FSD(5)` opt** (`22.28×` CFK Thm 2 LB) |
| $K_5$ ($m=4$) | 8-seq $A_4$ 3-phase const | $5/17$ | `132797 / 31566` | `4.2069631882` | `4.2241467547` | `+0.0171835664` | `4.70×` exact `FSD(5)` opt (`20.02×` CFK Thm 2 LB) |
| $K_6$ ($m=5$) | 15-seq $\mathrm{AGL}(1,\mathbb{F}_5)$ 3-ph dyn | $(9/31, 2/7, 13/50)$ | `41333092222 / 8192557945` | `5.0451998630` | `5.0559803003` | `+0.0107804372` | **`5.56×` exact `FSD(6)` opt** (`4.32×` adv, `68.86×` LB) |
| $K_6$ ($m=5$) | 15-seq $\mathrm{AGL}(1,\mathbb{F}_5)$ 3-ph const | $2/7$ | `186671 / 36995` | `5.0458440330` | `5.0559803003` | `+0.0101362673` | `5.22×` exact `FSD(6)` opt (`64.75×` CFK Thm 2 LB) |
| $K_7$ ($m=6$) | `MC6_05` (24 trans, non-MOLS) dyn | $(2/7, 7/25, 1/4)$ | `7208267 / 1227465` | `5.8724827184` | `5.8824685421` | `+0.0099858237` | **`258.2×` CFK Thm 2 LB** (`> 257×` Lean) |
| $K_7$ ($m=6$) | `MC6_05` (24 trans) const | $11/39$ | `6576083993 / 1119747664` | `5.8728267130` | `5.8824685421` | `+0.0096418291` | `249.3×` CFK Thm 2 LB (`> 249×` Lean) |
| $K_8$ ($m=7$) | $\mathrm{AGL}(1,\mathbb{F}_7)$ ($M=35$) dyn | $(5/18, 14/51, 13/51)$ | `5490134642504829 / 819937972882756` | `6.6957926381` | `6.7103635668` | `+0.0145709288` | `1,239.2×` CFK Thm 2 LB (`> 1,238×` Lean) |
| $K_8$ ($m=7$) | $\mathbb{Z}_7$ 133-orth ($M=133$) dyn | $(5/18, 3/11, 5/21)$ | `19716330334455 / 2947990619392` | `6.6880573516` | `6.7103635668` | `+0.0223062152` | **`1,897.1×` CFK Thm 2 LB** (`> 1,896×` Lean) |
| $K_8$ ($m=7$) | $\mathbb{Z}_7$ 133-orth const | $11/40$ | `2267293440579847 / 338968933467227` | `6.6887942131` | `6.7103635668` | `+0.0215693537` | `1,834.4×` CFK Thm 2 LB (`> 1,833×` Lean) |
| $K_9$ ($m=8$) | $\mathrm{AGL}(1,\mathbb{F}_8)$ ($M=48$) dyn | $(11/40, 10/37, 1/4)$ | `6918440021831 / 919645000704` | `7.5229463723` | `7.5383856251` | `+0.0154392528` | **`3,700.77×` CFK Thm 2 LB** (`> 3,700×` Lean) |
| $K_9$ ($m=8$) | $\mathrm{AGL}(1,\mathbb{F}_8)$ ($M=48$) const | $3/11$ | `616785437 / 81983232` | `7.5233120475` | `7.5383856251` | `+0.0150735776` | `3,613.12×` CFK Thm 2 LB (`> 3,612×` Lean) |
| All $K_{m+1}$ ($m \ge 3$) | Universal Latin-Transversal Family | — | Lean `universal_all_m_ge_3_latin_collapse` | Exact mean `3m - 2` | — | $+1$ edge (combinatorial); $\Omega(1)$ rendezvous gain for high-multiplicity / $\mathrm{AGL}(1,\mathbb{F}_q)$ families (`+0.0170944` at $k=3$ up to `+0.0279258` at $k=10$) | $\Theta(n^8)\times$ CFK Thm 2 LB on prime powers $q \to \infty$ (and product rings $\mathbb{F}_{q_1}\times\mathbb{F}_{q_2}$) |

---

## 4. Minor P2 Editorial Findings (For Manuscript / Repo Hygiene)

1. **`SymmetricRendezvousAllN.lean` line count in `README.md`:** `README.md` line 61 reports `2,639` lines, whereas the actual file has `2,674` lines.
2. **Non-`Nodup` presentation in SIDMA:** When presenting `twisted_2p_cell_balanced` ($L_{2p}$) in the *SIDMA* paper, formulate it cleanly as a **rational-weighted probability distribution over two disjoint autotopism orbits** of sizes $4p(p-1)$ (orbit of $T_1$, weight $\frac{p-2}{p-1}$, each transversal weight $\frac{p-2}{4p(p-1)^2}$) and $4(p-1)$ (orbit of $T_p$ with stabilizer of order $p$, weight $\frac{1}{p-1}$, each transversal weight $\frac{1}{4(p-1)^2}$), noting that Lean encodes these rational weights directly via an integer-multiplicity transversal list of length $4p(p-1)^2$.

---

## 5. Checklist of Required Guardrails Before Submitting to *SIDMA*

- [ ] State explicitly that `universal_all_m_ge_3_latin_collapse` proves the **combinatorial** $+1$ forbidden-edge mean ($\mathbb{E}[|E(H)|] = 3m - 2$) for every $m \ge 3$, and distinguish it cleanly from the **second-moment / vanishing-repeat-atom condition** ($\Pr[a=b] = o(1/m)$, $\mathbb{E}[\mathrm{eq}^2] = o(m)$) required to guarantee strict rendezvous gain ($S_3 < S_1^3$ and $\Omega(1)$ asymptotic improvement over `AW(n)`).
- [ ] Credit Weber (2009, `arXiv:0912.0670`) for the first disproof of `AW(4)` on $K_4$ (avoid repeating `agl-family/README.md`'s "unbeaten for all $n \ge 4$" phrasing).
- [ ] Prove (or state the exact symmetry hypothesis for) $U_j \equiv n S_j$ on shift-closed families, and explicitly highlight `MC6_05` on $K_7$ ($U_2 = 3{,}264{,}384 = 7 S_2 - 1{,}200$) as a concrete non-group example where conditional stay-vs-move expectation deviates slightly from $n/2$ and is tracked exactly.
- [ ] Include a transparent Formalization & Verification Boundary table separating Lean-internal full enumerations ($K_4, K_5, K_6$) from externally verified exact moment enumerations + independent rook-DP ($K_7, K_8, K_9$).
