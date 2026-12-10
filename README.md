# Symmetric Rendezvous on Complete Graphs $K_n$ (ALL $n \ge 4$): Universal Cell-Balanced Latin-Transversal Three-Way Collapse Theorem & Exact $K_9$ World-Record Certificate

A standalone **Lean 4.36.0** formalization (`Init` only — `0` Mathlib, `0` `sorry`, `0` `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) together with a zero-dependency Python/C exact verification suite proving:

1. **Universal All-$m \ge 3$ Cell-Balanced Latin-Transversal Three-Way Collapse Theorem (`universal_all_m_ge_3_latin_collapse`):**
   For **every** integer $m \ge 3$ — i.e., **every complete graph $K_n$ with $n = m + 1 \ge 4$** (prime, prime-power, even, odd, Euler's non-MOLS order $m = 6$, and **every** composite $m \equiv 2 \pmod 4$!) — there constructively exists a nonempty cell-balanced Latin-transversal family $(L, \mathcal{T}, c)$ of order $m$ satisfying:
   - Exact three-way fixed-point collapse (`latin_three_way_collapse`): for every pair $a, b \in \mathcal{T}$ and every $y \in \mathrm{Fin}\,m$,
     $$\tau_1(y) = y \iff \tau_2(y) = y \iff \tau_1(y) = \tau_2(y),$$
     where $t_1 = s_1^{-1}$, $t_2 = s_2^{-1}$, $s_2(y) = L(y, s_1(y))$, $\tau_1 = t_1^{(b)} \circ s_1^{(a)}$, $\tau_2 = t_2^{(b)} \circ s_2^{(a)}$.
   - Exact pairwise forbidden-edge law (`latin_exact_forb_edges`): $|E(H_{a,b})| + 2\,\mathrm{eq}(a, b) = 3m$.
   - Exact cell-balanced mean forbidden edges (`cell_balanced_exact_mean_edges`):
     $$\sum_{a, b \in \mathcal{T}} |E(H_{a,b})| = |\mathcal{T}|^2 (3m - 2),$$
     strictly beating the independent 3-phase baseline $3m - 3$ by **a full $+1$ edge** with zero repeat penalty.

2. **Constructive Resolution of the $m \equiv 2 \pmod 4$ Barrier (`twisted_2p_cell_balanced` + `kronecker_cell_balanced`):**
   - **Kronecker product closure (`kronecker_cell_balanced`):** $(L_1 \otimes L_2, \mathcal{T}_1 \otimes \mathcal{T}_2)$ preserves cell balance with multiplicity $c_1 c_2$.
   - **Five base families covering every congruence class of $m \ge 3$:**
     - All odd $m = 2r+1 \ge 3$: cyclic Latin square (`oddCellBalanced`, $c = 1$).
     - $m = 4$: $\mathbb{F}_4$ affine orthomorphism family (`f4CellBalanced`, $c = 1$).
     - $m = 6$: Euler's non-MOLS order-6 square `MC6_05` (`mc6_05_CellBalanced`, $24$ transversals, $c = 4$).
     - $m = 8$: full 48-element $\mathrm{AGL}(1, \mathbb{F}_8)$ family (`f8CellBalanced`, $c = 6$).
     - **All $m = 2p$ for every odd prime $p \ge 5$ (`twisted_2p_cell_balanced`):** explicit twisted Latin square
       $$L_{2p}((b_1, x), (b_2, y)) = \bigl(b_1 \oplus b_2 \oplus \mathbf{1}_{x = y},\; x + y \bmod p\bigr)$$
       with an explicit 2-orbit autotopism transversal multiset ($(p-2)$ copies of the 1-diagonal-hit orbit + $1$ copy of the $p$-diagonal-hit orbit, group order $4p(p-1)$) covering **every** cell — diagonal and off-diagonal — exactly $2(p-1)^2$ times!

3. **Exact $K_9$ ($m = 8$, $\mathrm{AGL}(1, \mathbb{F}_8)$, 48 Transversals) World-Record Certificate:**
   Using the exact $S_7$-reduced `743,178,240`-tuple 3-phase moments (verified independently by pure-Python rook-DP, compiled C full enumeration, exact integer stay-vs-move identity $U_j \equiv 9 S_j$, and literal two-player Monte Carlo):

   | Strategy on $K_9$ ($m = 8$) | Stay Probabilities $p$ | Exact Rational $R_{\text{distinct}}$ | Decimal Value | Gain vs. $R_{\mathrm{AW}}(9)$ | Multiple of CFK (2026) Thm 2 LB |
   | --- | --- | --- | --- | --- | --- |
   | Anderson–Weber `AW(9)` | $p^* \approx 0.2752563399$ | Algebraic (`k9_aw_strict_lower_bound`: $> 7.538385$) | `7.5383856251` | `0` | `0×` |
   | CFK (2026, `arXiv:2604.02058`) Thm 2 LB | $p^*$ | $\frac{483(1-p^*)^6}{8^8} < \frac{41722}{10^{10}}$ | $\ge 7.5383814532$ | $\ge 0.0000041719$ | `1×` |
   | **$\mathrm{AGL}(1, \mathbb{F}_8)$ Constant-$p$ (Certified)** | $p = 3/11$ | `616785437 / 81983232` | `7.5233120475` (`< 7.52332`) | `+0.0150735776` (`> 0.015072`) | **`3,613.12×`** (`> 3,612×` in Lean) |
   | **$\mathrm{AGL}(1, \mathbb{F}_8)$ Dynamic-$p$ (Certified)** | $(11/40,\, 10/37,\, 1/4)$ | `6918440021831 / 919645000704` | `7.5229463723` (`< 7.52295`) | `+0.0154392528` (`> 0.015438`) | **`3,700.77×`** (`> 3,700×` in Lean) |

## Quick Verification

```bash
# 1. Standalone Lean 4.36.0 kernel verification (~4.9s, 0 Mathlib, 0 sorry, 0 native_decide)
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean SymmetricRendezvousAllN.lean

# 2. Zero-dependency Python + C 6-part verification suite
python3 verify.py
```

## Formalization Scope & Verification Boundary

To keep the trust boundary completely transparent:

- **Formally proved in Lean 4.36.0 (`SymmetricRendezvousAllN.lean`):**
  1. Complete combinatorial/algebraic theory of Latin squares, transversals, three-way fixed-point collapse (`latin_three_way_collapse`), pairwise forbidden edges (`latin_exact_forb_edges`), and exact mean forbidden edges (`cell_balanced_exact_mean_edges`).
  2. Kronecker product closure (`kronecker_cell_balanced`), all five base families (`oddCellBalanced`, `f4CellBalanced`, `mc6_05_CellBalanced`, `f8CellBalanced`, `twisted_2p_cell_balanced`), and the master theorem `universal_all_m_ge_3_latin_collapse` for **all** $m \ge 3$.
  3. Exact $K_9$ Phase-1 `AW(9)` identities (`k9_phase1_aw_exact`), global rational lower bound `AW(9) > 7.538385` for all $0 < p_n < p_d$ (`k9_aw_strict_lower_bound`), strict derivative negativity on `(0, 0.27525]` certifying the global `AW(9)` minimizer satisfies `p* > 0.27525` (`k9_aw_deriv_neg_le_027525`), exact 3-phase Bellman fixed-point existence and uniqueness (`k9_bellman_dyn_witness`, `k9_bellman_dyn_unique`, `k9_bellman_const_witness`, `k9_bellman_const_unique`), and all strict rational record inequalities (`k9_record_bounds`, comparing against the CFK 2026 Thm 2 analytical lower-bound formula $483(1 - p^*)^6 / 8^8$ cited from `arXiv:2604.02058` and proved $< 41722 / 10^{10}$ for $p^* > 0.27525$).
- **Verified externally in `verify.py` and compiled C (`exact_twisted_and_k9.c`, `check_k9_u_and_mc.c`):**
  1. Computation of the $S_7$-reduced `743,178,240`-tuple integer moment counts `S = (743178240, 307574784, 127958016, 47775744)`, `W = (1680756480, 691584768, 299022912)`, and exact integer stay-vs-move expectations `U_j = 9 * S_j` ($j = 0, 1, 2$), independently cross-checked for `S_0..S_3` and `W_0` by a completely separate pure-Python rook-polynomial DP (`check_2_k9_rook_polynomials_and_w0`).
  2. End-to-end probabilistic equivalence between the 3-phase cyclic Bellman renewal equations and the literal unreduced two-player symmetric rendezvous process on $K_9$, validated by both C and pure-Python literal Monte Carlo simulations (`0` desyncs).
  3. Note that `twisted_2p_cell_balanced` uses a weighted multiset (`(p-2)` copies of the 1-diagonal orbit plus `1` copy of the $p$-diagonal orbit), corresponding directly to a rational-weighted probability distribution over the autotopism orbits; Lean proves exact cell balance and exact mean forbidden edges $3m - 2$ for the resulting transversal list `T` without requiring `T.Nodup`.

## Files

- `SymmetricRendezvousAllN.lean` — Standalone Lean 4.36.0 proof (`2,639` lines, compiles in `~4.9s`).
- `verify.py` — Zero-dependency Python 6-check verification suite (all $m = 3..24$, twisted $L_{10}..L_{38}$, pure-Python rook-DP, compiled C 743M-tuple check, exact `Fraction` Bellman, 60-digit `Decimal` `AW(9)`/`CFK`, literal MC).
- `exact_twisted_and_k9.c`, `check_k9_u_and_mc.c`, `check_twisted_exact.c`, `probe_kronecker_all.c`, `test_all_n.c` — Compiled C (`gcc -O3`) discovery and exact moment verification programs.
- `CITATION.cff`, `LICENSE`, `.gitignore`.
