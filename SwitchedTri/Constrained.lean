/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Arbitrary
public import SwitchedTri.Grid

/-!
# Constrained switching (Section 5)

* `corollary_5_3`: a quadratic Lyapunov function for one switching signal. The paper assumes the
  pointwise condition `g(λ, μ(t)) < 0`. This is not enough, and the statement here has a uniform
  bound `g ≤ -ε`. `corollary_5_3_finite` is the pointwise version for finitely many
  matrices and graininesses.
* `theorem_5_2`: a stable switching signal on an admissible time scale.
* `theorem_5_2_complete`: a complete stable switching signal. The paper's hypothesis (complete
  admissibility) is not enough. Here each matrix has its own point of the time scale.
* `theorem_5_7`: a stable time scale for a given switching order.

The counterexamples are in `SwitchedTri.Counterexamples`.
-/

@[expose] public section
open Matrix TimeScale Filter Topology

namespace SwitchedTri

variable {ι : Type*} {n : ℕ} {T : TimeScale}

/-- The statement that the signal `i` has a quadratic Lyapunov function of the form `U* D U`,
with a unitary matrix that triangularizes the family, and is exponentially stable. -/
def HasTriQLF (T : TimeScale) (A : ι → Matrix (Fin n) (Fin n) ℝ) (i : ℝ → ι) : Prop :=
  ∃ U ∈ unitaryGroup (Fin n) ℂ, (∀ j, (U * cx (A j) * star U).IsUpperTriangular) ∧
    ∃ p : Fin n → ℝ, (∀ k, 0 < p k) ∧ (lyapP U p).PosDef ∧
      IsQLF T (signal A i) (fun _ ↦ lyapP U p) ∧ GUES T (signal A i)

/-- A uniform bound `g ≤ -ε` along the signal gives a quadratic Lyapunov function. -/
theorem hasTriQLF_of_margin {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : SimTri fun i ↦ cx (A i))
    {i : ℝ → ι} {C ε M : ℝ} (hC : ∀ t ∈ T, ∀ a b, |A (i t) a b| ≤ C) (hM : ∀ t ∈ T, T.μ t ≤ M)
    (hε : 0 < ε) (hg : ∀ t ∈ T, ∀ z ∈ spec (A (i t)), g z (T.μ t) ≤ -ε) :
    HasTriQLF T A i := by
  obtain ⟨U, hU, hT⟩ := lemma_4_5 hA
  obtain ⟨p, hp, hP, c, hc, h⟩ := exists_common (A := fun t : (T : Set ℝ) ↦ A (i t)) hU
    (fun t ↦ hT _) (fun t ↦ hC t t.2) hε
  have h' : ∀ t ∈ T, ∀ x, quad (LTa (A (i t)) (lyapP U p) (T.μ t)) x ≤ -c * quad (lyapP U p) x :=
    fun t ht ↦ h ⟨t, ht⟩ _ (T.mu_nonneg t) (hg t ht)
  refine ⟨U, hU, hT, p, hp, hP, isQLF_const hP ?_, gues_of_uniform hP hc hM ?_⟩
  · rintro t ht _ rfl
    exact negDef_of_uniform hP hc (h' t (T.kappa_subset ht))
  · rintro t ht _ rfl
    exact h' t (T.kappa_subset ht)

theorem spec_nonempty [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) : (spec A).Nonempty :=
  spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (cx A)

/-- **Corollary 5.3, corrected.** Let `A` be a simultaneously triangularizable family for which
the matrices along the signal are bounded and `g(λ, μ(t)) ≤ -ε` for all eigenvalues of `A_{i(t)}`.
Then the switched system has a quadratic Lyapunov function and is exponentially stable. The
bound on `g` makes the graininess bounded, so no hypothesis on `T` is needed. -/
theorem corollary_5_3 [NeZero n] {A : ι → Matrix (Fin n) (Fin n) ℝ}
    (hA : SimTri fun i ↦ cx (A i)) {i : ℝ → ι} {C ε : ℝ} (hC : ∀ t ∈ T, ∀ a b, |A (i t) a b| ≤ C)
    (hε : 0 < ε) (hg : ∀ t ∈ T, ∀ z ∈ spec (A (i t)), g z (T.μ t) ≤ -ε) : HasTriQLF T A i := by
  refine hasTriQLF_of_margin hA hC (M := 4 / ε) (fun t ht ↦ ?_) hε hg
  obtain ⟨z, hz⟩ := spec_nonempty (A (i t))
  exact mu_le_of_g hε (T.mu_nonneg t) (hg t ht z hz)

/-- Near a graininess at which a triangularizable matrix is Hilger, `g` is uniformly negative. -/
theorem exists_local_margin {A : Matrix (Fin n) (Fin n) ℝ} (hA : SimTri fun _ : Unit ↦ cx A)
    {m : ℝ} (hm : 0 ≤ m) (h : spec A ⊆ hilgerCircle m) :
    ∃ ε > 0, ∀ᶠ m' in 𝓝 m, ∀ z ∈ spec A, g z m' ≤ -ε := by
  obtain ⟨U, hU, hT⟩ := lemma_4_5 hA
  have h1 : ∀ k, g ((U * cx A * star U) k k) m < 0 := fun k ↦
    (mem_hilgerCircle_iff hm).mp (h ((mem_spec_iff hU (hT ()) _).mpr ⟨k, rfl⟩))
  obtain ⟨ε, hε, hle⟩ := exists_pos_le (fun k ↦ -g ((U * cx A * star U) k k) m / 2)
    fun k ↦ by linarith [h1 k]
  refine ⟨ε, hε, ?_⟩
  have h2 : ∀ᶠ m' in 𝓝 m, ∀ k, g ((U * cx A * star U) k k) m' < -ε := by
    rw [eventually_all]
    intro k
    have hc : Continuous fun m' ↦ g ((U * cx A * star U) k k) m' := by unfold g; fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by linarith [hle k, h1 k])
  filter_upwards [h2] with m' hm' z hz
  obtain ⟨k, rfl⟩ := (mem_spec_iff hU (hT ()) z).mp hz
  exact (hm' k).le

theorem SimTri.single {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : SimTri fun i ↦ cx (A i)) (j : ι) :
    SimTri fun _ : Unit ↦ cx (A j) := by
  obtain ⟨U, hU, hT⟩ := lemma_4_5 hA
  exact SimTriU.simTri ⟨U, hU, fun _ ↦ hT j⟩

/-- **Definition 5.1.** The matrices are Hurwitz, and at each `t ∈ T` at least one of them is
Hilger. -/
structure Admissible (T : TimeScale) (A : ι → Matrix (Fin n) (Fin n) ℝ) : Prop where
  hurwitz : ∀ i, ∀ z ∈ spec (A i), z.re < 0
  exists_hilger : ∀ t ∈ T, ∃ i, spec (A i) ⊆ hilgerCircle (T.μ t)

/-- **Definition 5.1.** Every matrix is Hilger at some point of `T`. -/
structure CompletelyAdmissible (T : TimeScale) (A : ι → Matrix (Fin n) (Fin n) ℝ) : Prop
    extends Admissible T A where
  exists_point : ∀ i, ∃ t ∈ T, spec (A i) ⊆ hilgerCircle (T.μ t)

/-- The invertibility in Definition 5.1 follows from the location of the eigenvalues. -/
theorem isUnit_of_hurwitz {A : Matrix (Fin n) (Fin n) ℝ} (h : ∀ z ∈ spec A, z.re < 0) :
    IsUnit A := by
  have h0 : (0 : ℂ) ∉ spec A := fun h0 ↦ lt_irrefl _ (h 0 h0)
  rw [spec, spectrum.zero_notMem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h0
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  apply h0
  have : (cx A).det = ((A.det : ℝ) : ℂ) := by
    rw [cx]; exact ((algebraMap ℝ ℂ).map_det A).symm
  rw [this, hd, Complex.ofReal_zero]

/-- On an admissible time scale whose graininess attains its maximum, some matrix is Hilger at
every point (the remark on the smallest Hilger circle after Example 5.4). -/
theorem exists_hilger_everywhere {A : ι → Matrix (Fin n) (Fin n) ℝ} (hT : Admissible T A)
    (hμ : ∃ t ∈ T, ∀ s ∈ T, T.μ s ≤ T.μ t) : ∃ i, ∀ t ∈ T, spec (A i) ⊆ hilgerCircle (T.μ t) := by
  obtain ⟨t, ht, h⟩ := hμ
  obtain ⟨i, hi⟩ := hT.exists_hilger t ht
  exact ⟨i, fun s hs ↦ hi.trans (hilgerCircle_anti (T.mu_nonneg s) (h s hs))⟩

/-- A selection of matrices that depends only on the graininess, takes finitely many values, is
constant near `0`, and has a uniform bound on `g`. -/
theorem exists_selector {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : SimTri fun i ↦ cx (A i))
    {K : Set ℝ} (hK : IsCompact K) (hK0 : ∀ m ∈ K, 0 ≤ m) (hne : K.Nonempty)
    (h : ∀ m ∈ K, ∃ i, spec (A i) ⊆ hilgerCircle m) :
    ∃ φ : ℝ → ι, (φ '' K).Finite ∧ (∃ ε > 0, ∀ m ∈ K, ∀ z ∈ spec (A (φ m)), g z m ≤ -ε) ∧
      ∃ N ∈ 𝓝 (0 : ℝ), ∃ j, ∀ m ∈ N ∩ K, φ m = j := by
  classical
  have : Nonempty ι := let ⟨m, hm⟩ := hne; let ⟨i, _⟩ := h m hm; ⟨i⟩
  have union : ∀ (φ ψ : ℝ → ι) (s t : Set ℝ),
      ((φ '' s).Finite ∧ ∃ ε > 0, ∀ m ∈ s, ∀ z ∈ spec (A (φ m)), g z m ≤ -ε) →
      ((ψ '' t).Finite ∧ ∃ ε > 0, ∀ m ∈ t, ∀ z ∈ spec (A (ψ m)), g z m ≤ -ε) →
      (((fun m ↦ if m ∈ s then φ m else ψ m) '' (s ∪ t)).Finite ∧
        ∃ ε > 0, ∀ m ∈ s ∪ t, ∀ z ∈ spec (A (if m ∈ s then φ m else ψ m)), g z m ≤ -ε) := by
    rintro φ ψ s t ⟨h1, ε, hε, h2⟩ ⟨h3, δ, hδ, h4⟩
    refine ⟨(h1.union h3).subset ?_, min ε δ, lt_min hε hδ, fun m hm z hz ↦ ?_⟩
    · rintro _ ⟨m, hm, rfl⟩
      by_cases hs : m ∈ s
      · left; exact ⟨m, hs, by simp [hs]⟩
      · right; exact ⟨m, hm.resolve_left hs, by simp [hs]⟩
    · by_cases hs : m ∈ s
      · rw [ite_eq_left hs] at hz; exact (h2 m hs z hz).trans (neg_le_neg (min_le_left _ _))
      · rw [ite_eq_right hs] at hz
        exact (h4 m (hm.resolve_left hs) z hz).trans (neg_le_neg (min_le_right _ _))
  have local' : ∀ m ∈ K, ∃ j, ∃ N ∈ 𝓝 m, ((fun _ ↦ j) '' N : Set ι).Finite ∧
      ∃ ε > 0, ∀ m' ∈ N, ∀ z ∈ spec (A j), g z m' ≤ -ε := by
    intro m hm
    obtain ⟨j, hj⟩ := h m hm
    obtain ⟨ε, hε, hN⟩ := exists_local_margin (hA.single j) (hK0 m hm) hj
    exact ⟨j, _, hN, (Set.finite_singleton j).subset (by rintro _ ⟨_, _, rfl⟩; rfl), ε, hε,
      fun m' hm' ↦ hm'⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ι, (φ '' K).Finite ∧
      ∃ ε > 0, ∀ m ∈ K, ∀ z ∈ spec (A (φ m)), g z m ≤ -ε := by
    refine hK.induction_on (p := fun s ↦ ∃ φ : ℝ → ι, (φ '' s).Finite ∧
      ∃ ε > 0, ∀ m ∈ s, ∀ z ∈ spec (A (φ m)), g z m ≤ -ε) ?_ ?_ ?_ ?_
    · exact ⟨fun _ ↦ Classical.arbitrary ι, by simp, 1, one_pos, by simp⟩
    · rintro s t hst ⟨φ, h1, ε, hε, h2⟩
      exact ⟨φ, h1.subset (Set.image_mono hst), ε, hε, fun m hm ↦ h2 m (hst hm)⟩
    · rintro s t ⟨φ, h1⟩ ⟨ψ, h2⟩
      exact ⟨_, union φ ψ s t h1 h2⟩
    · intro m hm
      obtain ⟨j, N, hN, h1, h2⟩ := local' m hm
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, fun _ ↦ j, h1, h2⟩
  by_cases h0 : (0 : ℝ) ∈ K
  · obtain ⟨j, N, hN, h1⟩ := local' 0 h0
    obtain ⟨h2, ε, hε, h3⟩ := union (fun _ ↦ j) φ N K h1 hφ
    exact ⟨_, h2.subset (Set.image_mono Set.subset_union_right),
      ⟨ε, hε, fun m hm ↦ h3 m (Or.inr hm)⟩, N, hN, j, fun m hm ↦ ite_eq_left hm.1⟩
  · exact ⟨φ, hφ.1, hφ.2, Kᶜ, hK.isClosed.isOpen_compl.mem_nhds h0, Classical.arbitrary ι,
      fun m hm ↦ absurd hm.2 hm.1⟩

/-- A function of the graininess that is constant near `0` is rd-continuous. -/
theorem isRdContinuous_comp_mu {α : Type*} [TopologicalSpace α] {f : ℝ → α} {N : Set ℝ}
    (hN : N ∈ 𝓝 (0 : ℝ)) {a : α} (hf : ∀ m ∈ N ∩ T.μ '' (T : Set ℝ), f m = a) :
    T.IsRdContinuous fun t ↦ f (T.μ t) := by
  constructor
  · intro t ht hσ
    have h0 : T.μ t = 0 := (T.mu_eq_zero_iff t).mpr hσ
    have h1 := T.continuousWithinAt_mu_of_sigma_eq ht hσ
    rw [ContinuousWithinAt, h0] at h1
    have h2 : f (T.μ t) = a := hf _ ⟨h0 ▸ mem_of_mem_nhds hN, t, ht, rfl⟩
    rw [ContinuousWithinAt, h2]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h1 hN, self_mem_nhdsWithin] with s hs hsT
    exact hf _ ⟨hs, s, hsT, rfl⟩
  · intro t hld
    refine ⟨a, tendsto_nhds_of_eventually_eq ?_⟩
    filter_upwards [T.tendsto_mu_left_zero hld hN, self_mem_nhdsWithin] with s hs hsT
    exact hf _ ⟨hs, s, hsT.1, rfl⟩

/-- Common part of the two versions of Theorem 5.2. -/
theorem exists_stable_signal {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : SimTri fun i ↦ cx (A i))
    (hμ : IsCompact (T.μ '' (T : Set ℝ))) (hT : Admissible T A) :
    ∃ i : ℝ → ι, (i '' (T : Set ℝ)).Finite ∧ T.IsRdContinuous (fun t ↦ A (i t)) ∧
      ∃ ε > 0, ∀ t ∈ T, ∀ z ∈ spec (A (i t)), g z (T.μ t) ≤ -ε := by
  obtain ⟨φ, h1, ⟨ε, hε, h2⟩, N, hN, j, h3⟩ := exists_selector hA hμ
    (by rintro _ ⟨t, _, rfl⟩; exact T.mu_nonneg t) (T.nonempty.image _)
    (by rintro _ ⟨t, ht, rfl⟩; exact hT.exists_hilger t ht)
  refine ⟨fun t ↦ φ (T.μ t), h1.subset ?_, ?_, ε, hε, fun t ht ↦ h2 _ ⟨t, ht, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  · exact isRdContinuous_comp_mu (f := fun m ↦ A (φ m)) hN (a := A j) fun m hm ↦ by rw [h3 m hm]

theorem entry_bound_of_finite {A : ι → Matrix (Fin n) (Fin n) ℝ} {i : ℝ → ι}
    (h : (i '' (T : Set ℝ)).Finite) : ∃ C, ∀ t ∈ T, ∀ a b, |A (i t) a b| ≤ C := by
  have : IsCompact (Set.range fun t : (T : Set ℝ) ↦ A (i t)) := by
    refine ((h.image A).subset ?_).isCompact
    rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, t.2, rfl⟩, rfl⟩
  obtain ⟨C, hC⟩ := exists_entry_bound this
  exact ⟨C, fun t ht ↦ hC ⟨t, ht⟩⟩

/-- `g ≤ -ε` puts the spectrum in the Hilger circle. -/
theorem hilger_of_margin {A : Matrix (Fin n) (Fin n) ℝ} {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε)
    (h : ∀ z ∈ spec A, g z m ≤ -ε) : spec A ⊆ hilgerCircle m := fun z hz ↦
  (mem_hilgerCircle_iff hm).mpr ((h z hz).trans_lt (neg_neg_of_pos hε))

/-- **Theorem 5.2.** Let `A` be simultaneously triangularizable and let the graininesses of `T`
form a compact set. If `T` is admissible, then there is an rd-continuous switching signal for which
the active matrix is Hilger at each `t`, and the switched system has a quadratic Lyapunov function
and is exponentially stable. Compactness of the family is not needed. -/
theorem theorem_5_2 {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : SimTri fun i ↦ cx (A i))
    (hμ : IsCompact (T.μ '' (T : Set ℝ))) (hT : Admissible T A) :
    ∃ i : ℝ → ι, T.IsRdContinuous (fun t ↦ A (i t)) ∧
      (∀ t ∈ T, spec (A (i t)) ⊆ hilgerCircle (T.μ t)) ∧ HasTriQLF T A i := by
  obtain ⟨i, h1, h2, ε, hε, h3⟩ := exists_stable_signal hA hμ hT
  obtain ⟨C, hC⟩ := entry_bound_of_finite (A := A) h1
  obtain ⟨M, hM⟩ := hμ.bddAbove
  exact ⟨i, h2, fun t ht ↦ hilger_of_margin (T.mu_nonneg t) hε (h3 t ht),
    hasTriQLF_of_margin hA hC (fun t ht ↦ hM ⟨t, ht, rfl⟩) hε h3⟩

/-- **Theorem 5.2, complete version, corrected.** For finitely many matrices, suppose that each
`A j` is Hilger at a point `τ j` of `T`, with different points for different matrices. Then there
is a complete switching signal with a quadratic Lyapunov function. It differs from an
rd-continuous signal at finitely many points only. -/
theorem theorem_5_2_complete [Finite ι] {A : ι → Matrix (Fin n) (Fin n) ℝ}
    (hA : SimTri fun i ↦ cx (A i)) (hμ : IsCompact (T.μ '' (T : Set ℝ))) (hT : Admissible T A)
    {τ : ι → ℝ} (hτ : ∀ j, τ j ∈ T) (hinj : Function.Injective τ)
    (hH : ∀ j, spec (A j) ⊆ hilgerCircle (T.μ (τ j))) :
    ∃ i : ℝ → ι, IsComplete T i ∧
      (∃ i₀ : ℝ → ι, T.IsRdContinuous (fun t ↦ A (i₀ t)) ∧ {t | i t ≠ i₀ t}.Finite) ∧
      (∀ t ∈ T, spec (A (i t)) ⊆ hilgerCircle (T.μ t)) ∧ HasTriQLF T A i := by
  classical
  obtain ⟨i₀, -, h2, ε, hε, h3⟩ := exists_stable_signal hA hμ hT
  obtain ⟨M, hM⟩ := hμ.bddAbove
  have h4 : ∀ j, ∃ e > 0, ∀ z ∈ spec (A j), g z (T.μ (τ j)) ≤ -e := fun j ↦ by
    obtain ⟨e, he, h⟩ := exists_local_margin (hA.single j) (T.mu_nonneg _) (hH j)
    exact ⟨e, he, h.self_of_nhds⟩
  choose e he h4 using h4
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le e he
  let i : ℝ → ι := fun t ↦ if h : ∃ j, τ j = t then h.choose else i₀ t
  have hi1 : ∀ j, i (τ j) = j := fun j ↦ by
    have h : ∃ k, τ k = τ j := ⟨j, rfl⟩
    simp only [i, dite_eq_left h]
    exact hinj h.choose_spec
  have hg : ∀ t ∈ T, ∀ z ∈ spec (A (i t)), g z (T.μ t) ≤ -min ε δ := by
    intro t ht z hz
    by_cases h : ∃ j, τ j = t
    · obtain ⟨j, rfl⟩ := h
      rw [hi1] at hz
      exact (h4 j z hz).trans (neg_le_neg ((min_le_right _ _).trans (hle j)))
    · simp only [i, dite_eq_right h] at hz
      exact (h3 t ht z hz).trans (neg_le_neg (min_le_left _ _))
  obtain ⟨C, hC⟩ := entry_bound_of_finite (A := A) (T := T) (i := i) (Set.toFinite _)
  refine ⟨i, fun j ↦ ⟨τ j, hτ j, hi1 j⟩, ⟨i₀, h2, (Set.finite_range τ).subset fun t ht ↦ ?_⟩,
    fun t ht ↦ hilger_of_margin (T.mu_nonneg t) (lt_min hε hδ) (hg t ht),
    hasTriQLF_of_margin hA hC (fun t ht ↦ hM ⟨t, ht, rfl⟩) (lt_min hε hδ) hg⟩
  by_contra h
  exact ht (dite_eq_right h)

/-- **Corollary 5.3**, with the pointwise condition of the paper, for finitely many matrices and
finitely many graininesses. -/
theorem corollary_5_3_finite [Finite ι] {A : ι → Matrix (Fin n) (Fin n) ℝ}
    (hA : SimTri fun i ↦ cx (A i)) (hμ : (T.μ '' (T : Set ℝ)).Finite) {i : ℝ → ι}
    (hH : ∀ t ∈ T, spec (A (i t)) ⊆ hilgerCircle (T.μ t)) : HasTriQLF T A i := by
  have h4 : ∀ q : ι × (T.μ '' (T : Set ℝ)), ∃ e > 0, spec (A q.1) ⊆ hilgerCircle q.2 →
      ∀ z ∈ spec (A q.1), g z q.2 ≤ -e := fun q ↦ by
    have hq : 0 ≤ (q.2 : ℝ) := by
      obtain ⟨t, _, h⟩ := q.2.2; rw [← h]; exact T.mu_nonneg t
    by_cases h : spec (A q.1) ⊆ hilgerCircle q.2
    · obtain ⟨e, he, h⟩ := exists_local_margin (hA.single q.1) hq h
      exact ⟨e, he, fun _ ↦ h.self_of_nhds⟩
    · exact ⟨1, one_pos, fun h' ↦ absurd h' h⟩
  have := hμ.to_subtype
  choose e he h4 using h4
  obtain ⟨ε, hε, hle⟩ := exists_pos_le e he
  obtain ⟨C, hC⟩ := entry_bound_of_finite (A := A) (T := T) (i := i) (Set.toFinite _)
  obtain ⟨M, hM⟩ := hμ.bddAbove
  refine hasTriQLF_of_margin hA hC (fun t ht ↦ hM ⟨t, ht, rfl⟩) hε fun t ht z hz ↦ ?_
  exact (h4 (i t, ⟨_, t, ht, rfl⟩) (hH t ht) z hz).trans (neg_le_neg (hle _))

/-! ### Switching orders -/

/-- **Definition 5.5.** The shift of a switching order. -/
def shift (O : ℕ → ι) : ℕ → ι := fun k ↦ O (k + 1)

/-- **Definition 5.5.** The signal `i` is associated with the order `O` from `t₀` on: the letter
at `σⁿ(t₀)` is the first letter of the `n`-th shift of `O`. -/
def Associated (T : TimeScale) (i : ℝ → ι) (O : ℕ → ι) (t₀ : ℝ) : Prop :=
  ∀ k, i (T.σ^[k] t₀) = (shift^[k] O) 0

theorem shift_iterate (O : ℕ → ι) (k j : ℕ) : (shift^[k] O) j = O (j + k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', shift, ih]; congr 1; ring

/-- **Theorem 5.7.** Let `A` be finitely many simultaneously triangularizable Hurwitz matrices.
There are graininesses `m j > 0` such that, for each switching order `O` and each sequence `s` of
steps with `0 < d ≤ s k ≤ m (O k)`, the signal associated with `O` on the time scale
`{0, s 0, s 0 + s 1, …}` has a quadratic Lyapunov function and is exponentially stable. -/
theorem theorem_5_7 [Finite ι] {A : ι → Matrix (Fin n) (Fin n) ℝ}
    (hA : SimTri fun i ↦ cx (A i)) (hH : ∀ j, ∀ z ∈ spec (A j), z.re < 0) :
    ∃ m : ι → ℝ, (∀ j, 0 < m j ∧ spec (A j) ⊆ hilgerCircle (m j)) ∧
      ∀ (O : ℕ → ι) (s : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (hs : ∀ k, d ≤ s k), (∀ k, s k ≤ m (O k)) →
        ∃ i : ℝ → ι, Associated (grid s d hd hs) i O 0 ∧
          (∀ t ∈ grid s d hd hs, spec (A (i t)) ⊆ hilgerCircle ((grid s d hd hs).μ t)) ∧
          HasTriQLF (grid s d hd hs) A i := by
  have h1 : ∀ j, ∃ m > 0, ∃ e > 0, ∀ z ∈ spec (A j), g z m ≤ -e := fun j ↦ by
    have h0 : spec (A j) ⊆ hilgerCircle 0 := fun z hz ↦
      (mem_hilgerCircle_iff le_rfl).mpr (by
        have := hH j z hz
        simp only [g, zero_mul, add_zero]; linarith)
    obtain ⟨e, he, h⟩ := exists_local_margin (hA.single j) le_rfl h0
    obtain ⟨m, hm, hm0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨m, hm0, e, he, hm⟩
  choose m hm e he h using h1
  obtain ⟨ε, hε, hle⟩ := exists_pos_le e he
  obtain ⟨M, hM⟩ := Finite.exists_le m
  refine ⟨m, fun j ↦ ⟨hm j, hilger_of_margin (hm j).le (he j) (h j)⟩, fun O s d hd hs hsm ↦ ?_⟩
  have hg : ∀ t ∈ grid s d hd hs, ∀ z ∈ spec (A (O (idx s t))),
      g z ((grid s d hd hs).μ t) ≤ -ε := by
    rintro _ ⟨k, rfl⟩ z hz
    rw [idx_pt hd hs] at hz
    rw [mu_pt]
    exact (g_mono (hsm k)).trans ((h _ z hz).trans (neg_le_neg (hle _)))
  obtain ⟨C, hC⟩ := entry_bound_of_finite (A := A) (T := grid s d hd hs)
    (i := fun t ↦ O (idx s t)) (Set.toFinite _)
  refine ⟨fun t ↦ O (idx s t), fun k ↦ ?_,
    fun t ht ↦ hilger_of_margin (TimeScale.mu_nonneg _ t) hε (hg t ht),
    hasTriQLF_of_margin hA hC (M := M) ?_ hε hg⟩
  · simp only [iterate_sigma, idx_pt hd hs, shift_iterate, zero_add]
  · rintro _ ⟨k, rfl⟩
    rw [mu_pt]; exact (hsm k).trans (hM _)

end SwitchedTri
