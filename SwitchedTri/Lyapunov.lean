/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Hilger

/-!
# Quadratic Lyapunov functions and exponential stability (Section 3)

* `LTa` is the time scale algebraic Lyapunov operator (3.6), and `lemma_3_4` its monotonicity in
  the graininess.
* `quad_deriv` is formula (3.3) for the delta derivative of `x(t)ᵀ P(t) x(t)`.
* `IsSol` describes the solutions of a dynamic inclusion `x^Δ ∈ {B x : B ∈ F t}`. It covers the
  system (3.1) with arbitrary switching (`F t` is the whole family) and the system (3.2) with a
  given signal (`F t = {A_{i(t)}}`). Solutions are continuous and may fail to be differentiable at
  countably many points that are not right-scattered, such as switching instants on an interval.
* `GUES` is Definition 3.2, `IsQLF` is Definition 3.3, and `gues_of_uniform` derives the first
  from a uniform form of the second.
-/

@[expose] public section
open Matrix TimeScale TimeScale.Systems

namespace SwitchedTri

variable {T : TimeScale} {ι : Type*} {n : Type*} [Fintype n] [DecidableEq n]

/-- **Equation (3.6).** The time scale algebraic Lyapunov operator
`A* P + P A + μ A* P A`. For real matrices `A*` is the transpose. -/
noncomputable def LTa {𝕂 : Type*} [RCLike 𝕂] (A P : Matrix n n 𝕂) (m : ℝ) : Matrix n n 𝕂 :=
  Aᴴ * P + P * A + m • (Aᴴ * P * A)

/-- The quadratic form `xᵀ P x`. -/
def quad (P : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

/-- A real matrix is negative definite. -/
def NegDef (P : Matrix n n ℝ) : Prop := (-P).PosDef

theorem dot_transpose (A : Matrix n n ℝ) (x y : n → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

theorem quad_LTa {A P : Matrix n n ℝ} (hP : P.IsHermitian) (m : ℝ) (x : n → ℝ) :
    quad (LTa A P m) x = 2 * (x ⬝ᵥ P *ᵥ (A *ᵥ x)) + m * quad P (A *ᵥ x) := by
  have hPt : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP
  have h1 : x ⬝ᵥ (Aᵀ * P) *ᵥ x = x ⬝ᵥ P *ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← dot_transpose, dotProduct_comm, dot_transpose, hPt]
  have h2 : x ⬝ᵥ (Aᵀ * P * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ P *ᵥ (A *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← dot_transpose, Matrix.mulVec_mulVec]
  unfold quad LTa
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, h1, h2,
    ← Matrix.mulVec_mulVec, smul_eq_mul]
  ring

theorem LTa_isHermitian {A P : Matrix n n ℝ} (hP : P.IsHermitian) (m : ℝ) :
    (LTa A P m).IsHermitian := by
  unfold LTa
  have h : Pᴴ = P := hP
  rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_add, conjTranspose_smul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, h, star_trivial, Matrix.mul_assoc]
  abel

theorem posDef_iff {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    P.PosDef ↔ ∀ x ≠ 0, 0 < quad P x := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [star_trivial, quad]
  exact ⟨fun h x hx ↦ h.2 hx, fun h ↦ ⟨hP, fun x hx ↦ h x hx⟩⟩

theorem negDef_LTa_iff {A P : Matrix n n ℝ} (hP : P.IsHermitian) (m : ℝ) :
    NegDef (LTa A P m) ↔ ∀ x ≠ 0, quad (LTa A P m) x < 0 := by
  rw [NegDef, posDef_iff (LTa_isHermitian hP m).neg]
  refine forall₂_congr fun x _ ↦ ?_
  simp only [quad, Matrix.neg_mulVec, dotProduct_neg, Left.neg_pos_iff]

theorem quad_nonneg {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) : 0 ≤ quad P x := by
  by_cases h : x = 0
  · simp [h, quad]
  · exact ((posDef_iff hP.isHermitian).mp hP x h).le

theorem quad_LTa_mono {A P : Matrix n n ℝ} (hP : P.PosDef) {m m' : ℝ} (h : m ≤ m')
    (x : n → ℝ) : quad (LTa A P m) x ≤ quad (LTa A P m') x := by
  rw [quad_LTa hP.isHermitian, quad_LTa hP.isHermitian]
  gcongr
  exact quad_nonneg hP _

/-- **Lemma 3.4.** If the Lyapunov operator is negative definite at the largest graininess, it is
negative definite at every smaller one. -/
theorem lemma_3_4 {A P : Matrix n n ℝ} (hP : P.PosDef) {m M : ℝ} (h : NegDef (LTa A P M))
    (hm : m ≤ M) : NegDef (LTa A P m) := by
  rw [negDef_LTa_iff hP.isHermitian] at h ⊢
  exact fun x hx ↦ (quad_LTa_mono hP hm x).trans_lt (h x hx)

/-! ### Solutions, formula (3.3) and Lyapunov functions -/

theorem hasDeltaDerivAt_dotProduct {u v : ℝ → n → ℝ} {u' v' : n → ℝ} {t : ℝ} (ht : t ∈ T)
    (hu : T.HasDeltaDerivAt u u' t) (hv : T.HasDeltaDerivAt v v' t) :
    T.HasDeltaDerivAt (fun s ↦ u s ⬝ᵥ v s) (u t ⬝ᵥ v' + u' ⬝ᵥ v (T.σ t)) t := by
  rw [hasDeltaDerivAt_pi] at hu hv
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact hasDeltaDerivAt_finset_sum _ fun i _ ↦ (hu i).mul' (hv i) ht

/-- The matrix of the quadratic form in formula (3.3). -/
noncomputable def lyapMatrix (A P P' : Matrix n n ℝ) (m : ℝ) : Matrix n n ℝ :=
  LTa A P m + (1 + m • A)ᵀ * P' * (1 + m • A)

/-- **Formula (3.3).** The delta derivative of `x(t)ᵀ P(t) x(t)` along `x^Δ = A x`. -/
theorem quad_deriv {P : ℝ → Matrix n n ℝ} {P' A : Matrix n n ℝ} {x : ℝ → n → ℝ} {t : ℝ}
    (ht : t ∈ T) (hP : HasMDerivAt T P P' t) (hx : T.HasDeltaDerivAt x (A *ᵥ x t) t) :
    T.HasDeltaDerivAt (fun s ↦ quad (P s) (x s))
      (quad (lyapMatrix A (P t) P' (T.μ t)) (x t)) t := by
  have h := hasDeltaDerivAt_dotProduct ht hx (hP.mulVec' hx ht)
  have hσ : x (T.σ t) = (1 + T.μ t • A) *ᵥ x t := by
    rw [hx.apply_sigma ht, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hPσ : P (T.σ t) = P t + T.μ t • P' := hP.sigma ht
  suffices e : quad (lyapMatrix A (P t) P' (T.μ t)) (x t) =
      x t ⬝ᵥ (P t *ᵥ A *ᵥ x t + P' *ᵥ x (T.σ t)) + A *ᵥ x t ⬝ᵥ P (T.σ t) *ᵥ x (T.σ t) by
    rw [e]; exact h
  rw [hσ, hPσ, dot_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, quad]
  congr 2
  unfold lyapMatrix LTa
  rw [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_one, transpose_smul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, smul_add]
  abel

/-- `x` solves the dynamic inclusion `x^Δ ∈ {B x : B ∈ F t}`. -/
def IsSol (T : TimeScale) (F : ℝ → Set (Matrix n n ℝ)) (x : ℝ → n → ℝ) : Prop :=
  ∃ (x' : ℝ → n → ℝ) (D : Set ℝ), T.HasPreDeltaDeriv x x' D ∧
    ∀ t ∈ D, ∃ B ∈ F t, x' t = B *ᵥ x t

/-- **Definition 3.1**, system (3.1): arbitrary switching in the family `A`. -/
def arbitrary (A : ι → Matrix n n ℝ) : ℝ → Set (Matrix n n ℝ) := fun _ ↦ Set.range A

/-- **Definition 3.1**, system (3.2): the switching signal `i` is given. -/
def signal (A : ι → Matrix n n ℝ) (i : ℝ → ι) : ℝ → Set (Matrix n n ℝ) := fun t ↦ {A (i t)}

/-- A signal is complete if it takes every value. -/
def IsComplete (T : TimeScale) (i : ℝ → ι) : Prop := ∀ j, ∃ t ∈ T, i t = j

theorem IsSol.mono {F G : ℝ → Set (Matrix n n ℝ)} {x : ℝ → n → ℝ} (h : IsSol T F x)
    (hFG : ∀ t ∈ T, F t ⊆ G t) : IsSol T G x := by
  obtain ⟨x', D, hx, hF⟩ := h
  refine ⟨x', D, hx, fun t ht ↦ ?_⟩
  obtain ⟨B, hB, e⟩ := hF t ht
  exact ⟨B, hFG t (T.kappa_subset (hx.subset_kappa ht)) hB, e⟩

/-- Solutions for a given signal are solutions under arbitrary switching. -/
theorem isSol_arbitrary_of_signal {A : ι → Matrix n n ℝ} {i : ℝ → ι} {x : ℝ → n → ℝ}
    (h : IsSol T (signal A i) x) : IsSol T (arbitrary A) x :=
  h.mono fun t _ ↦ by rintro _ rfl; exact ⟨i t, rfl⟩

/-- The Euclidean norm. -/
noncomputable def eu (x : n → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- **Definition 3.2** (and Definition 2.7 for a single matrix). Global uniform exponential
stability of `x^Δ ∈ {B x : B ∈ F t}`. -/
def GUES (T : TimeScale) (F : ℝ → Set (Matrix n n ℝ)) : Prop :=
  ∃ γ > 0, ∃ l > 0, T.IsPosRegressive (fun _ ↦ -l) ∧ ∀ x, IsSol T F x →
    ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t → eu (x t) ≤ eu (x t₀) * γ * T.deltaExpReal (fun _ ↦ -l) t t₀

/-- **Definition 3.3.** `V(t, x) = xᵀ P(t) x` is a quadratic Lyapunov function: `P(t)` is positive
definite and the form (3.3) is negative definite for every active matrix. For `F = arbitrary A`
this is a common quadratic Lyapunov function. -/
def IsQLF (T : TimeScale) (F : ℝ → Set (Matrix n n ℝ)) (P : ℝ → Matrix n n ℝ) : Prop :=
  (∀ t ∈ T, (P t).PosDef) ∧ ∃ P' : ℝ → Matrix n n ℝ, (∀ t ∈ T.kappa, HasMDerivAt T P (P' t) t) ∧
    ∀ t ∈ T.kappa, ∀ B ∈ F t, ∀ x ≠ 0, quad (lyapMatrix B (P t) (P' t) (T.μ t)) x < 0

/-- A constant solution of the Lyapunov inequality is a quadratic Lyapunov function. -/
theorem isQLF_const {F : ℝ → Set (Matrix n n ℝ)} {P : Matrix n n ℝ} (hP : P.PosDef)
    (h : ∀ t ∈ T.kappa, ∀ B ∈ F t, NegDef (LTa B P (T.μ t))) : IsQLF T F fun _ ↦ P := by
  refine ⟨fun _ _ ↦ hP, fun _ ↦ 0, fun t _ ↦ hasMDerivAt_const P, fun t ht B hB x hx ↦ ?_⟩
  simp only [lyapMatrix, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  exact (negDef_LTa_iff hP.isHermitian _).mp (h t ht B hB) x hx

/-- A function with nonpositive delta derivative, up to a countable exceptional set, is
nonincreasing. -/
theorem le_of_pre_deriv_nonpos {W W' : ℝ → ℝ} {D : Set ℝ} (hW : T.HasPreDeltaDeriv W W' D)
    (h : ∀ t ∈ D, W' t ≤ 0) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s) : W s ≤ W r := by
  have h0 : T.HasPreDeltaDeriv (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) D :=
    ⟨continuousOn_const, hW.subset_kappa, hW.countable_diff, hW.not_isRightScattered,
      fun t _ ↦ hasDeltaDerivAt_const T 0 t⟩
  have := h0.norm_sub_le (hW.const_smul (-1)) (fun t ht ↦ by simpa using h t ht) hr hs hrs
  simp at this
  linarith

/-- Along solutions a quadratic Lyapunov function with constant `P` is nonincreasing. -/
theorem quad_antitone {F : ℝ → Set (Matrix n n ℝ)} {P : ℝ → Matrix n n ℝ} (h : IsQLF T F P)
    {x : ℝ → n → ℝ} (hx : IsSol T F x) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s) :
    quad (P s) (x s) ≤ quad (P r) (x r) := by
  obtain ⟨-, P', hP', hneg⟩ := h
  obtain ⟨x', D, hD, hF⟩ := hx
  choose! B hB e using hF
  have hc : ∀ i, ContinuousOn (fun t ↦ x t i) (T : Set ℝ) := continuousOn_pi.mp hD.continuousOn
  have hPc : ∀ i j, ContinuousOn (fun t ↦ P t i j) (T : Set ℝ) := fun i j ↦
    T.continuousOn_of_hasDeltaDerivAt fun t ht ↦ hP' t ht i j
  refine le_of_pre_deriv_nonpos (T := T) (D := D) (W := fun s ↦ quad (P s) (x s))
    (W' := fun t ↦ quad (lyapMatrix (B t) (P t) (P' t) (T.μ t)) (x t))
    ⟨?_, hD.subset_kappa, hD.countable_diff, hD.not_isRightScattered, fun t ht ↦ ?_⟩ ?_ hr hs hrs
  · simp only [quad, dotProduct, Matrix.mulVec]
    exact continuousOn_finsetSum _ fun i _ ↦ (hc i).mul
      (continuousOn_finsetSum _ fun j _ ↦ (hPc i j).mul (hc j))
  · have hk := hD.subset_kappa ht
    exact quad_deriv (T.kappa_subset hk) (hP' t hk) (e t ht ▸ hD.hasDeltaDerivAt t ht)
  · intro t ht
    by_cases h0 : x t = 0
    · simp [h0, quad]
    · exact (hneg t (hD.subset_kappa ht) (B t) (hB t ht) _ h0).le

/-- Two-sided comparison of a positive definite form with the Euclidean norm. -/
theorem exists_quad_bounds {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ a > 0, ∃ b > 0, ∀ x, a * (x ⬝ᵥ x) ≤ quad P x ∧ quad P x ≤ b * (x ⬝ᵥ x) := by
  cases isEmpty_or_nonempty n with
  | inl h => exact ⟨1, one_pos, 1, one_pos, fun x ↦ by simp [quad, dotProduct]⟩
  | inr h =>
    have h1 : ∀ x, lamMin P * (x ⬝ᵥ x) ≤ quad P x := fun x ↦ by
      simpa [quad] using lamMin_le_re_dotProduct P x
    have h2 : ∀ x, quad P x ≤ lamMax P * (x ⬝ᵥ x) := fun x ↦ by
      simpa [quad] using re_dotProduct_le_lamMax P x
    exact ⟨lamMin P, lamMin_pos_of_posDef hP, lamMax P,
      (lamMin_pos_of_posDef hP).trans_le (lamMin_le_lamMax P), fun x ↦ ⟨h1 x, h2 x⟩⟩

/-- **A uniform Lyapunov inequality gives exponential stability.** If one `P` satisfies
`xᵀ L(B, P, μ(t)) x ≤ -c xᵀ P x` for every active matrix and the graininess is bounded, then the
system is globally uniformly exponentially stable. -/
theorem gues_of_uniform {F : ℝ → Set (Matrix n n ℝ)} {P : Matrix n n ℝ} (hP : P.PosDef)
    {c m : ℝ} (hc : 0 < c) (hm : ∀ t ∈ T, T.μ t ≤ m)
    (h : ∀ t ∈ T.kappa, ∀ B ∈ F t, ∀ x, quad (LTa B P (T.μ t)) x ≤ -c * quad P x) :
    GUES T F := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_quad_bounds hP
  obtain ⟨s, hs⟩ := T.nonempty
  have hm0 : 0 ≤ m := (T.mu_nonneg s).trans (hm s hs)
  -- a rate that keeps `-l` positively regressive
  set l : ℝ := min (c / 2) (1 / (2 * (m + 1))) with hl
  have hl0 : 0 < l := lt_min (by positivity) (by positivity)
  have hlc : 2 * l ≤ c := by have := min_le_left (c / 2) (1 / (2 * (m + 1))); linarith
  have hlm : l * (2 * (m + 1)) ≤ 1 := by
    have := min_le_right (c / 2) (1 / (2 * (m + 1)))
    rwa [← hl, le_div_iff₀ (by positivity)] at this
  have hpr : T.IsPosRegressive (fun _ ↦ -l) := by
    refine ⟨T.isRdContinuous_const (-l), fun t ht ↦ ?_⟩
    have h1 := T.mu_nonneg t
    have h2 := hm t (T.kappa_subset ht)
    nlinarith
  refine ⟨Real.sqrt (b / a), Real.sqrt_pos.mpr (by positivity), l, hl0, hpr, ?_⟩
  rintro x ⟨x', D, hD, hF⟩ t₀ ht₀ t ht htt
  choose! B hB e using hF
  set E : ℝ → ℝ := fun s ↦ T.deltaExpReal (fun _ ↦ -l) s t₀ with hE
  have hEpos : ∀ s ∈ T, 0 < E s := fun s hs ↦ T.deltaExpReal_pos hpr hs ht₀
  have hEd : ∀ s ∈ T.kappa, T.HasDeltaDerivAt E (-l * E s) s := fun s hs ↦
    T.hasDeltaDerivAt_deltaExpReal hpr.isRegressive ht₀ (T.kappa_subset hs)
  have hEc : ContinuousOn E (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hEd
  have hEσ : ∀ s ∈ T.kappa, E (T.σ s) = (1 - T.μ s * l) * E s := fun s hs ↦ by
    rw [(hEd s hs).apply_sigma (T.kappa_subset hs), smul_eq_mul]; ring
  have hxc : ∀ i, ContinuousOn (fun t ↦ x t i) (T : Set ℝ) := continuousOn_pi.mp hD.continuousOn
  have hVc : ContinuousOn (fun s ↦ quad P (x s)) (T : Set ℝ) := by
    simp only [quad, dotProduct, Matrix.mulVec]
    exact continuousOn_finsetSum _ fun i _ ↦ (hxc i).mul
      (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hxc j))
  -- `V / E²` is nonincreasing
  have key := le_of_pre_deriv_nonpos (T := T) (D := D) (W := fun s ↦ quad P (x s) * (E s * E s)⁻¹)
    (W' := fun s ↦ quad P (x s) * (-((E s * (-l * E s) + -l * E s * E (T.σ s)) /
      (E s * E s * (E (T.σ s) * E (T.σ s))))) +
      quad (LTa (B s) P (T.μ s)) (x s) * (E (T.σ s) * E (T.σ s))⁻¹)
    ⟨hVc.mul ((hEc.mul hEc).inv₀ fun s hs ↦ (mul_pos (hEpos s hs) (hEpos s hs)).ne'),
      hD.subset_kappa, hD.countable_diff, hD.not_isRightScattered, fun s hs ↦ ?_⟩ ?_ ht₀ ht htt
  · have h1 : E t₀ = 1 := T.deltaExpReal_self _ _
    have hEt := hEpos t ht
    simp only [h1, mul_one, inv_one] at key
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at key
    have h2 := (hab (x t)).1
    have h3 := (hab (x t₀)).2
    have h4 : x t ⬝ᵥ x t ≤ b / a * (x t₀ ⬝ᵥ x t₀) * E t ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
      calc x t ⬝ᵥ x t * a = a * (x t ⬝ᵥ x t) := mul_comm _ _
        _ ≤ quad P (x t₀) * (E t * E t) := h2.trans key
        _ ≤ b * (x t₀ ⬝ᵥ x t₀) * (E t * E t) := by gcongr
        _ = _ := by ring
    have h0 : 0 ≤ x t₀ ⬝ᵥ x t₀ := by
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    calc eu (x t) ≤ Real.sqrt (b / a * (x t₀ ⬝ᵥ x t₀) * E t ^ 2) := Real.sqrt_le_sqrt h4
      _ = eu (x t₀) * Real.sqrt (b / a) * E t := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hEt.le, eu]
        ring
  · have hk := hD.subset_kappa hs
    have hsT := T.kappa_subset hk
    have hV := quad_deriv hsT (hasMDerivAt_const P) (e s hs ▸ hD.hasDeltaDerivAt s hs)
    simp only [lyapMatrix, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hV
    have hEE := (hEd s hk).mul' (hEd s hk) hsT
    have hEs := hEpos s hsT
    have hEσs := hEpos _ (T.sigma_mem hsT)
    exact hV.mul' (hEE.inv hsT (mul_pos hEs hEs).ne' (mul_pos hEσs hEσs).ne') hsT
  · intro s hs
    have hk := hD.subset_kappa hs
    have hsT := T.kappa_subset hk
    have hEs := hEpos s hsT
    have hEσs := hEpos _ (T.sigma_mem hsT)
    have hL := h s hk (B s) (hB s hs) (x s)
    have hq := quad_nonneg hP (x s)
    have hμ := T.mu_nonneg s
    have e1 : -((E s * (-l * E s) + -l * E s * E (T.σ s)) /
        (E s * E s * (E (T.σ s) * E (T.σ s)))) =
        (2 * l - T.μ s * l ^ 2) * (E (T.σ s) * E (T.σ s))⁻¹ := by
      rw [hEσ s hk] at hEσs ⊢
      have : 1 - T.μ s * l ≠ 0 := fun h0 ↦ by simp [h0] at hEσs
      field_simp; ring
    rw [e1, ← mul_assoc, ← add_mul]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [mul_nonneg hq (mul_nonneg hμ (sq_nonneg l)), mul_nonneg hq (sub_nonneg.mpr hlc)]

end SwitchedTri
