/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Construct
public import SwitchedTri.Classes

/-!
# Common Lyapunov functions under arbitrary switching (Section 4)

* `theorem_4_3`: a quadratic Lyapunov function for one matrix.
* `theorem_4_9`: a common quadratic Lyapunov function and exponential stability for a compact
  simultaneously triangularizable family.
* `corollary_4_10`: pairwise commuting matrices. `corollary_4_11`: solvable Lie algebras.

The paper assumes that every matrix is Hilger at every `t ∈ T`. For Theorems 4.3 and 4.9 this is
enough when the graininess attains its maximum (`theorem_4_9_attained`), and not enough otherwise
(`SwitchedTri.Counterexamples`). The main statements assume the spectra in the Hilger circle
of an upper bound `M` of the graininess. Corollary 4.11 needs the compactness that the paper
states only in Theorem 4.9.
-/

@[expose] public section
open Matrix TimeScale

namespace SwitchedTri

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} {n : ℕ} {T : TimeScale}

theorem exists_pos_le {κ : Type*} [Finite κ] (e : κ → ℝ) (he : ∀ k, 0 < e k) :
    ∃ ε > 0, ∀ k, ε ≤ e k := by
  obtain ⟨⟨ε, hε⟩, h⟩ := Finite.exists_ge fun k ↦ (⟨e k, he k⟩ : Set.Ioi (0 : ℝ))
  exact ⟨ε, hε, fun k ↦ h k⟩

/-- The entries of a compact family are bounded. -/
theorem exists_entry_bound {A : ι → Matrix (Fin n) (Fin n) ℝ} (hc : IsCompact (Set.range A)) :
    ∃ C, ∀ i a b, |A i a b| ≤ C := by
  have h : ∀ q : Fin n × Fin n, ∃ C, ∀ B ∈ Set.range A, ‖B q.1 q.2‖ ≤ C := fun q ↦
    hc.exists_bound_of_continuousOn (by fun_prop)
  choose C hC using h
  obtain ⟨M, hM⟩ := Finite.exists_le C
  exact ⟨M, fun i a b ↦ (hC (a, b) _ ⟨i, rfl⟩).trans (hM _)⟩

theorem continuous_g_entry (U : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) (M : ℝ) :
    Continuous fun B : Matrix (Fin n) (Fin n) ℝ ↦ g ((U * cx B * star U) k k) M := by
  have h1 : Continuous fun B : Matrix (Fin n) (Fin n) ℝ ↦ (U * cx B * star U) k k := by
    simp only [Matrix.mul_apply, cx, Matrix.map_apply]
    refine continuous_finsetSum _ fun a _ ↦ Continuous.mul (continuous_finsetSum _ fun b _ ↦
      continuous_const.mul ?_) continuous_const
    exact Complex.continuous_ofReal.comp ((continuous_apply a).comp (continuous_apply b))
  have h2 : Continuous fun z : ℂ ↦ g z M := by unfold g; fun_prop
  exact h2.comp h1

/-- For a compact triangularized family inside one Hilger circle, `g` is uniformly negative. -/
theorem exists_margin {A : ι → Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hT : ∀ i, (U * cx (A i) * star U).IsUpperTriangular)
    (hc : IsCompact (Set.range A)) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ i, spec (A i) ⊆ hilgerCircle M) :
    ∃ ε > 0, ∀ i, ∀ z ∈ spec (A i), g z M ≤ -ε := by
  have h : ∀ k : Fin n, ∃ e > 0, ∀ i, g ((U * cx (A i) * star U) k k) M ≤ -e := fun k ↦ by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i ↦ hι.elim i⟩
    · have hcont := continuous_g_entry U k M
      obtain ⟨B, ⟨i, rfl⟩, hB⟩ := hc.exists_isMaxOn (Set.range_nonempty A) hcont.continuousOn
      refine ⟨-g ((U * cx (A i) * star U) k k) M, ?_, fun j ↦ ?_⟩
      · have := (mem_hilgerCircle_iff hM).mp (hH i ((mem_spec_iff hU (hT i) _).mpr ⟨k, rfl⟩))
        linarith
      · rw [neg_neg]; exact hB ⟨j, rfl⟩
  choose e he h using h
  obtain ⟨ε, hε, hle⟩ := exists_pos_le e he
  refine ⟨ε, hε, fun i z hz ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (mem_spec_iff hU (hT i) z).mp hz
  linarith [h k i, hle k]

/-- **Theorem 4.9.** Let `A` be a compact simultaneously triangularizable family whose spectra lie
in the Hilger circle of an upper bound `M` of the graininess. Then for a unitary `U` that
triangularizes the family there is a positive diagonal matrix `D = diag p` such that the real part
`P` of `U* D U` defines a common quadratic Lyapunov function. The system is globally uniformly
exponentially stable under arbitrary switching. -/
theorem theorem_4_9 {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : SimTri fun i ↦ cx (A i))
    (hc : IsCompact (Set.range A)) {M : ℝ} (hM : ∀ t ∈ T, T.μ t ≤ M)
    (hH : ∀ i, spec (A i) ⊆ hilgerCircle M) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, (∀ i, (U * cx (A i) * star U).IsUpperTriangular) ∧
      ∃ p : Fin n → ℝ, (∀ k, 0 < p k) ∧ (lyapP U p).PosDef ∧
        (∀ i, NegDef (LTa (A i) (lyapP U p) M)) ∧
        IsQLF T (arbitrary A) (fun _ ↦ lyapP U p) ∧ GUES T (arbitrary A) := by
  obtain ⟨s, hs⟩ := T.nonempty
  have hM0 : 0 ≤ M := (T.mu_nonneg s).trans (hM s hs)
  obtain ⟨U, hU, hT⟩ := lemma_4_5 hA
  obtain ⟨C, hC⟩ := exists_entry_bound hc
  obtain ⟨ε, hε, hg⟩ := exists_margin hU hT hc hM0 hH
  obtain ⟨p, hp, hP, c, hc0, h⟩ := exists_common hU hT hC hε
  have h' : ∀ i m, 0 ≤ m → m ≤ M → ∀ x,
      quad (LTa (A i) (lyapP U p) m) x ≤ -c * quad (lyapP U p) x := fun i m hm hmM ↦
    h i m hm fun z hz ↦ (g_mono hmM).trans (hg i z hz)
  refine ⟨U, hU, hT, p, hp, hP, fun i ↦ negDef_of_uniform hP hc0 (h' i M hM0 le_rfl), ?_, ?_⟩
  · refine isQLF_const hP ?_
    rintro t ht _ ⟨i, rfl⟩
    exact negDef_of_uniform hP hc0 (h' i _ (T.mu_nonneg t) (hM t (T.kappa_subset ht)))
  · refine gues_of_uniform hP hc0 hM ?_
    rintro t ht _ ⟨i, rfl⟩
    exact h' i _ (T.mu_nonneg t) (hM t (T.kappa_subset ht))

/-- **Theorem 4.9** with the hypothesis as printed (each `Aᵢ` is Hilger at every `t`), for a
graininess that attains its maximum. A compact set of graininesses has this property. -/
theorem theorem_4_9_attained {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : SimTri fun i ↦ cx (A i))
    (hc : IsCompact (Set.range A)) (hμ : ∃ t ∈ T, ∀ s ∈ T, T.μ s ≤ T.μ t)
    (hH : ∀ i, ∀ t ∈ T, spec (A i) ⊆ hilgerCircle (T.μ t)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ IsQLF T (arbitrary A) (fun _ ↦ P) ∧
      GUES T (arbitrary A) := by
  obtain ⟨t, ht, hmax⟩ := hμ
  obtain ⟨U, -, -, p, -, hP, -, h1, h2⟩ := theorem_4_9 hA hc hmax fun i ↦ hH i t ht
  exact ⟨_, hP, h1, h2⟩

/-- **Theorem 4.3.** A matrix with spectrum in the Hilger circle of an upper bound of the
graininess has a quadratic Lyapunov function of the form `xᵀ U* D U x`, where `U` is any unitary
matrix that triangularizes `A` and `D` is diagonal. The system `x^Δ = A x` is exponentially
stable. -/
theorem theorem_4_3 {A : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hT : (U * cx A * star U).IsUpperTriangular) {M : ℝ}
    (hM : ∀ t ∈ T, T.μ t ≤ M) (hH : spec A ⊆ hilgerCircle M) :
    ∃ p : Fin n → ℝ, (∀ k, 0 < p k) ∧ (lyapP U p).PosDef ∧ NegDef (LTa A (lyapP U p) M) ∧
      IsQLF T (fun _ ↦ {A}) (fun _ ↦ lyapP U p) ∧ GUES T (fun _ ↦ {A}) := by
  obtain ⟨s, hs⟩ := T.nonempty
  have hM0 : 0 ≤ M := (T.mu_nonneg s).trans (hM s hs)
  have hc : IsCompact (Set.range fun _ : Unit ↦ A) := (Set.finite_range _).isCompact
  obtain ⟨C, hC⟩ := exists_entry_bound hc
  obtain ⟨ε, hε, hg⟩ := exists_margin hU (fun _ : Unit ↦ hT) hc hM0 fun _ ↦ hH
  obtain ⟨p, hp, hP, c, hc0, h⟩ := exists_common hU (fun _ : Unit ↦ hT) hC hε
  have h' : ∀ m, 0 ≤ m → m ≤ M → ∀ x,
      quad (LTa A (lyapP U p) m) x ≤ -c * quad (lyapP U p) x := fun m hm hmM ↦
    h () m hm fun z hz ↦ (g_mono hmM).trans (hg () z hz)
  refine ⟨p, hp, hP, negDef_of_uniform hP hc0 (h' M hM0 le_rfl), isQLF_const hP ?_,
    gues_of_uniform hP hc0 hM ?_⟩
  · rintro t ht _ rfl
    exact negDef_of_uniform hP hc0 (h' _ (T.mu_nonneg t) (hM t (T.kappa_subset ht)))
  · rintro t ht _ rfl
    exact h' _ (T.mu_nonneg t) (hM t (T.kappa_subset ht))

/-- **Corollary 4.10.** Compact families of pairwise commuting matrices. -/
theorem corollary_4_10 {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i * A j = A j * A i)
    (hc : IsCompact (Set.range A)) {M : ℝ} (hM : ∀ t ∈ T, T.μ t ≤ M)
    (hH : ∀ i, spec (A i) ⊆ hilgerCircle M) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ IsQLF T (arbitrary A) (fun _ ↦ P) ∧
      GUES T (arbitrary A) := by
  obtain ⟨U, -, -, p, -, hP, -, h1, h2⟩ := theorem_4_9 (simTriU_of_commute hA).simTri hc hM hH
  exact ⟨_, hP, h1, h2⟩

/-- **Corollary 4.11.** If the generated Lie algebra is solvable, the family is compact and the
spectra lie in the Hilger circle of an upper bound of the graininess, then the switched system is
globally uniformly exponentially stable under arbitrary switching. -/
theorem corollary_4_11 {A : ι → Matrix (Fin n) (Fin n) ℝ}
    (hA : LieAlgebra.IsSolvable (LieSubalgebra.lieSpan ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Set.range A)))
    (hc : IsCompact (Set.range A)) {M : ℝ} (hM : ∀ t ∈ T, T.μ t ≤ M)
    (hH : ∀ i, spec (A i) ⊆ hilgerCircle M) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ IsQLF T (arbitrary A) (fun _ ↦ P) ∧
      GUES T (arbitrary A) := by
  obtain ⟨U, -, -, p, -, hP, -, h1, h2⟩ := theorem_4_9 (simTriU_of_solvable hA).simTri hc hM hH
  exact ⟨_, hP, h1, h2⟩

/-- Simultaneously diagonalizable families (the generalization of [8] mentioned after
Corollary 4.10). -/
theorem cqlf_of_simDiag {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : SimDiag fun i ↦ cx (A i))
    (hc : IsCompact (Set.range A)) {M : ℝ} (hM : ∀ t ∈ T, T.μ t ≤ M)
    (hH : ∀ i, spec (A i) ⊆ hilgerCircle M) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ IsQLF T (arbitrary A) (fun _ ↦ P) ∧
      GUES T (arbitrary A) := by
  obtain ⟨U, -, -, p, -, hP, -, h1, h2⟩ := theorem_4_9 hA.simTri hc hM hH
  exact ⟨_, hP, h1, h2⟩

end SwitchedTri
