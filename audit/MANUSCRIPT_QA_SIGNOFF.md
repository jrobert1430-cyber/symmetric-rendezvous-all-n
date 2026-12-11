# Manuscript QA Signoff Report — DOI-75 (SIDMA Manuscript)

- **Target Manuscript:** `/home/jrob1/projects/symmetric-rendezvous-all-n/paper/main.tex` & `main.pdf` (`28` pages, A4)
- **Baseline Audit:** `/home/jrob1/projects/symmetric-rendezvous-all-n/audit/BLIND_CRITIC_AUDIT.md`
- **Citation Audit:** `/home/jrob1/projects/symmetric-rendezvous-all-n/audit/CITATION_AUDIT.md` (`17 / 17` verified)
- **QA Date:** 2026-12-11
- **Reviewer Role:** Academic Exposition Studio Dual-Critic QA Referee (Rigor Referee + Blind Comprehension Critic) + Visual PDF Inspector
- **Verdict:** **`PASS`** (`0` P0 blockers, `0` unresolved P1 defects)

---

## 1. Check Summary

| QA Dimension | Status | Notes |
|---|---|---|
| **LaTeX Build & Log Hygiene** | **PASS** | `pdflatex` + `bibtex` + `pdflatex` × 2 exited `0`: `28` pages, `0` errors, `0` warnings (all 13 section titles wrapped with `\texorpdfstring`, all 6 `T1/lmr/m/scit` font warnings eliminated via `\act`, float-too-large resolved), `0` overfull/underfull `\hbox`es. |
| **Rule 6 Prose & Voice Hygiene** | **PASS** | `0` stray `!` in prose; `0` banned hype/cheerleading words (removed `breakthrough` and `remarkably clean`); `0` internal workflow jargon (`DOI-75`); `0` unresolved `??` or `[?]` in `pdftotext`. |
| **Mathematical Rigor & Exact Arithmetic** | **PASS** | Independently verified all 14 rows of Tables 1 & 2 (`K_4`–`K_9` dynamic/constant rational fixed points, decimals, `R_uncond`, AW 60-digit closed forms, gains, CFK/Weber/FSD multiples), `MC6_05` + 24 transversals (`c=4`, sum `9,216`), $K_5$ $A_4$ exact tuple stats, $K_6$ 15-seq mean edges, Table 3 asymptotic gains, and all 6 Lean file line counts (`8,137` total). Fixed 7 Dual-Critic P1 proof/precision items (below). |
| **Audit Guardrail Closure (`BLIND_CRITIC_AUDIT.md`)** | **PASS** | All 4 P1 guardrails closed: Weber (2009) $K_4$ credit & Weber (2012) $K_3$ credit + CFK (2026) exact attribution; sharp Theorem 1.2 threshold separating combinatorial $3m-2$ mean from strict survival gain $S_3 < S_1^3$; Proposition 2.3 & Remark 2.4 transitive shift-invariance scope for $U_j \equiv n S_j$ with explicit `MC6_05` $K_7$ exception ($U_2 = 7S_2 - 1{,}200$); transparent Lean vs. C/Python trust boundary (Section 7.1 & Table 6). |
| **Visual PDF Inspection (`pp. 4, 12, 15, 20, 26, 27, 28`)** | **PASS** | Inspected rendered PNGs (`pdftoppm -r 140`) for Figure 1, Figure 2, and Tables 1–6; fixed two minor Figure 1(a) label clearances (`(T,T) no-meet` centered inside 19mm arrow gap; absorbing note centered strictly between vertical return arrows) and re-verified clean on rendered Page 4. |

---

## 2. Dual-Critic P1 Defects Caught & Resolved

1. **Exact $p^*_{\mathrm{AW}}(\infty)$ constant:** Corrected `0.2474894272` to the 60-digit root `0.2474894218` (`0.247489421794...`).
2. **Proposition 2.3 (`U_j = n S_j`) proof:** Replaced inverted $\tau_r$ step formula with an airtight fixed-$(\pi_1, \pi_2)$ transitive step-shift proof covering $\mathrm{AGL}(1,\mathbb{F}_q)$ and shift-closed $\mathbb{Z}_m$-orthomorphisms, noting $K_4$ is kernel-verified across all `46,656` tuples.
3. **Twisted $L_{2p}$ construction (`s_2^{(T_1)}(0, x)`):** Added missing `\bmod p` on the branch $k+1 \le x \le 2k$ (verified in Python for $p \in \{5, 7, 11\}$).
4. **Theorem 1.2(i) $S_2$ penalty:** Corrected `+(e^{-1} - 3e^{-2})/m` to exact `+(e^{-1} - 2e^{-2})/m \approx +0.09721/m` (verified via exact bitmask DP on $m \in \{7, 9, 11, 13\}$).
5. **Theorem 1.2(ii) $S_2$ asymptotic error:** Aligned proof statement to exact `S_2 = S_1^2(1 + o(1/m))` under the stated $o(1/m)$ hypothesis.
6. **Section 6.2 phase-$j$ expansion:** Restored exact AW baseline offset `(w_1(q) + q s_1(q))/q - \max(0, j-1)/q \cdot (1 - 2e^{-1}) + O(q^{-2})` so the $O(q^{-1})$ discrete term cancels cleanly against AW.
7. **Figure 1(a) visual clearance & layout polish:** Centered `(T,T) no-meet` labels and absorbing-state note strictly inside arrow spans; eliminated all 15 overfull hboxes, 1 oversized float, 6 font warnings, and all `hyperref` PDF-string warnings.

---

## 3. Final Signoff
**`PASS`** (`0` P0, `0` P1, `28` pages, `0` warnings/overfull hboxes, `17/17` verified references). Ready for *SIAM Journal on Discrete Mathematics* submission.
