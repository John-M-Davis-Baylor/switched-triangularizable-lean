# Simultaneously Triangularizable Switched Systems on Hybrid Domains in Lean 4

Lean 4 (`v4.36.0`) formalization of **Geoffrey Eisenbarth, John M. Davis and Ian Gravagne**, *Stability of simultaneously triangularizable switched systems on hybrid domains*, *Electronic Journal of Differential Equations* **2014** (2014), No. 63, pp. 1–19 ([journal page](https://ejde.math.txstate.edu/Volumes/2014/63/)), built on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) and Mathlib.

- **Revised version of the paper, with the corrections in blue:** [doi:10.5281/zenodo.25576334](https://doi.org/10.5281/zenodo.25576334)
- **Summary of corrections:** [`notes/corrections.md`](notes/corrections.md)
- **Interactive blueprint:** https://john-m-davis-baylor.github.io/switched-triangularizable-lean/blueprint/
- **API documentation:** https://john-m-davis-baylor.github.io/switched-triangularizable-lean/docs/
- **Blueprint source:** [`blueprint/src/content.tex`](blueprint/src/content.tex)
- **Licenses:** Code Apache-2.0 (`LICENSE`); Blueprint exposition CC-BY-4.0 (`blueprint/LICENSE`). The article itself is not reproduced here.

The paper constructs a common quadratic Lyapunov function $x^TU^*DUx$, with $D$ diagonal, for a switched system $x^\Delta\in\{A_ix\}$ on a time scale whose matrices are simultaneously triangularizable and Hilger. It treats arbitrary switching (Section 4) and constrained switching (Section 5). The construction is correct, and all main results hold after small changes to the hypotheses. Two changes matter most:

- The Hilger condition is assumed for an upper bound of the graininess. The printed pointwise condition is enough when the graininess attains its maximum (`theorem_4_9_attained`), and not enough in general (`counterexample_4_3`).
- For a single switching signal, $g(\lambda,\mu(t))$ must be bounded away from $0$ (`corollary_5_3`, `counterexample_5_3`).

## Traceability

Names are in the namespace `SwitchedTri`. The names in the rows for Examples 4.12 and 5.4 are in `SwitchedTri.Example412` and `SwitchedTri.Example54`.

| Paper | Lean declarations | Module |
| --- | --- | --- |
| Definition 2.2, Definition 5.6 | `hilgerCircle`, `hilgerCircle_anti` | `Hilger` |
| Definition 2.5, Lemma 2.6 | `lemma_2_6`, `mem_hilgerCircle_iff`; smallest Hilger circle: `hilger_iff_min`; regressivity is not implied: `center_mem_hilgerCircle` | `Hilger` |
| Definition 2.3 (uniformly regressive), Definition 2.8 (the set $\mathcal S_{\mathbb C}(\mathbb T)$) | `UniformlyRegressive`, `SC`, `growth`, `tendsto_growth` | `Region` |
| Theorem 2.9 (2) | `theorem_2_9_2`; as printed: `counterexample_2_9`; with one $\gamma$ for all $t_0$: `counterexample_2_9_uniform`; bounded graininess: `mu_le_of_posRegressive` | `Region`, `Counterexamples`, `MoreCounterexamples` |
| Definition 3.1 | `IsSol`, `arbitrary`, `signal`, `IsComplete` | `Lyapunov` |
| Definition 2.7, Definition 3.2 | `GUES`; without $t\ge t_0$: `counterexample_backward` | `Lyapunov`, `MoreCounterexamples` |
| Definition 3.3, equations (3.3)–(3.6) | `IsQLF`, `quad_deriv`, `lyapMatrix`, `LTa` | `Lyapunov` |
| A Lyapunov function gives stability | `quad_antitone`, `gues_of_uniform` | `Lyapunov` |
| Lemma 3.4 | `lemma_3_4`; the printed proof: `counterexample_proof_3_4` | `Lyapunov`, `Counterexamples` |
| Theorem 4.1 (Schur) | `schur` | `Triangular` |
| Theorem 4.2 (Sylvester) | `sylvester`; for a matrix that is not Hermitian: `counterexample_sylvester` | `Minors`, `MoreCounterexamples` |
| Theorem 4.3 | `theorem_4_3`; maximum not attained: `counterexample_4_3` | `Arbitrary`, `Counterexamples` |
| Proof of Theorem 4.3, equation (4.1) | `neg_LTa_apply`, `J`, `det_neg_LTa`, `det_pos_iff_J`, `posDef_step`, `exists_diag_minors` | `Minors` |
| Definition 4.4, Lemma 4.5 | `SimTri`, `SimTriU`, `lemma_4_5` | `Triangular` |
| Definitions 4.6 and 4.7, Theorem 4.8 | `S1`, `MutuallyDeflatable`, `theorem_4_8`; converse: `mutuallyDeflatable_of_simTriU` | `Triangular` |
| Theorem 4.9 | `theorem_4_9`, `theorem_4_9_attained` | `Arbitrary` |
| Corollary 4.10 | `corollary_4_10`, `simTriU_of_commute` | `Arbitrary`, `Classes` |
| Simultaneously diagonalizable families | `cqlf_of_simDiag` | `Arbitrary` |
| Lie's theorem, Corollary 4.11 | `simTriU_of_solvable`, `corollary_4_11`; compactness is needed: `counterexample_4_11` | `Classes`, `Arbitrary`, `Counterexamples` |
| Example 4.12 | `U_mem`, `conj_eq`, `simTri`, `not_commute`, `hilger`, `minors`, `det_N`, `det_neg_LTa_Tr`, `conj_diag`, `negDef`, `stable` | `Example412` |
| Definition 5.1 | `Admissible`, `CompletelyAdmissible`, `isUnit_of_hurwitz` | `Constrained` |
| Theorem 5.2 | `theorem_5_2`; complete version: `theorem_5_2_complete`; the printed one: `counterexample_5_2_complete`, `counterexample_5_2_finite` | `Constrained`, `Counterexamples` |
| Corollary 5.3 | `corollary_5_3`, `corollary_5_3_finite`; pointwise condition: `counterexample_5_3` | `Constrained`, `Counterexamples` |
| Example 5.4 | `U_mem`, `A_printed`, `conj_eq`, `mem_spec_A`, `stable_sets`, `J_values`, `P_eq`, `negDef_A`, `posDef_A2`, `stable`, `A2_not_stable` | `Example54` |
| One matrix is Hilger everywhere (after Example 5.4) | `exists_hilger_everywhere` | `Constrained` |
| Definition 5.5 | `shift`, `Associated` | `Constrained` |
| Theorem 5.7 | `theorem_5_7`; the time scale: `grid` | `Constrained`, `Grid` |
| Figure 3 | `solvable_of_commute`, `simTriU_of_solvable`, `simUnitDiag_of_commute_normal`, `SimUnitDiag.simDiag`, `SimDiag.simTri`, `SimDiag.commute` | `Classes` |

Not formalized: the set $\mathcal S_{\mathbb R}(\mathbb T)$ in Definition 2.8 and Theorem 2.9 (1), which are quoted background and are not used in the proofs; the implication "pairwise commuting and diagonalizable implies simultaneously diagonalizable" and the nilpotent class in Figure 3, both quoted; and the approximate spectra listed at the end of Examples 4.12 and 5.4. Lean proves the definiteness that those spectra are meant to show.

## Build & Verification

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

All declarations compile with **0 `sorry`s** and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Citation

```bibtex
@article{eisenbarth2014stability,
  author  = {Eisenbarth, Geoffrey and Davis, John M. and Gravagne, Ian},
  title   = {Stability of simultaneously triangularizable switched systems on hybrid domains},
  journal = {Electronic Journal of Differential Equations},
  year    = {2014},
  volume  = {2014},
  number  = {63},
  pages   = {1--19}
}
```
