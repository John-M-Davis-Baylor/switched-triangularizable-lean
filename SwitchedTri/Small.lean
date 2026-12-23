/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Minors
public import SwitchedTri.Construct

/-!
# Tools for the examples

* `LTa_conj`: the operator `L` commutes with unitary similarity.
* `posDef_two`, `posDef_three`: Sylvester's criterion for small real matrices.
* `gues_of_finite`: finitely many matrices and graininesses with `L(A_{i(t)}, P, μ(t))` negative
  definite for one `P` give exponential stability.
-/

@[expose] public section
open Matrix TimeScale

namespace SwitchedTri

variable {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}

/-- `L` commutes with unitary similarity. -/
theorem LTa_conj {U : Matrix (Fin n) (Fin n) 𝕂} (hU : U ∈ unitaryGroup (Fin n) 𝕂)
    (A P : Matrix (Fin n) (Fin n) 𝕂) (m : ℝ) :
    LTa (U * A * star U) (U * P * star U) m = U * LTa A P m * star U := by
  have h1 : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have h2 : ∀ X Y : Matrix (Fin n) (Fin n) 𝕂,
      (U * X * star U) * (U * Y * star U) = U * (X * Y) * star U := fun X Y ↦ by
    calc _ = U * X * (star U * U) * Y * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one, Matrix.mul_assoc U X Y]
  have h3 : (U * A * star U)ᴴ = U * Aᴴ * star U := by
    simp [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  simp only [LTa, h3, h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem posDef_two {a b c : ℝ} (h1 : 0 < a) (h2 : 0 < a * c - b * b) :
    (!![a, b; b, c]).PosDef := by
  refine posDef_of_lead (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (posDef_of_lead (by ext i j; fin_cases i; fin_cases j; simp)
      ⟨by ext i; exact i.elim0, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩ ?_) ?_
  · simpa using h1
  · simpa [Matrix.det_fin_two] using h2

theorem posDef_three {a b c d e f : ℝ} (h1 : 0 < a) (h2 : 0 < a * d - b * b)
    (h3 : 0 < (!![a, b, c; b, d, e; c, e, f]).det) : (!![a, b, c; b, d, e; c, e, f]).PosDef := by
  refine posDef_of_lead (by ext i j; fin_cases i <;> fin_cases j <;> simp) ?_ h3
  have : lead !![a, b, c; b, d, e; c, e, f] = !![a, b; b, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; exact posDef_two h1 h2

/-- A negative definite `L` gives a uniform estimate. -/
theorem exists_rate {A P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {m : ℝ}
    (h : NegDef (LTa A P m)) : ∃ c > 0, ∀ x, quad (LTa A P m) x ≤ -c * quad P x := by
  obtain ⟨a, ha, _, _, h1⟩ := exists_quad_bounds h
  obtain ⟨_, _, b, hb, h2⟩ := exists_quad_bounds hP
  refine ⟨a / b, by positivity, fun x ↦ ?_⟩
  have h3 := (h1 x).1
  have h4 := (h2 x).2
  have h5 : quad (-LTa A P m) x = -quad (LTa A P m) x := by
    simp [quad, Matrix.neg_mulVec]
  rw [h5] at h3
  have h6 : a / b * quad P x ≤ a * (x ⬝ᵥ x) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]; nlinarith
  linarith

/-- For finitely many matrices and finitely many graininesses, one `P` for which
`L(A_{i(t)}, P, μ(t))` is negative definite gives exponential stability. -/
theorem gues_of_finite {ι : Type*} [Finite ι] {T : TimeScale} (hμ : (T.μ '' (T : Set ℝ)).Finite)
    {A : ι → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {F : ℝ → Set (Matrix (Fin n) (Fin n) ℝ)}
    (h : ∀ t ∈ T, ∀ B ∈ F t, ∃ j, A j = B ∧ NegDef (LTa B P (T.μ t))) :
    IsQLF T F (fun _ ↦ P) ∧ GUES T F := by
  have h4 : ∀ q : ι × (T.μ '' (T : Set ℝ)), ∃ c > 0, NegDef (LTa (A q.1) P q.2) →
      ∀ x, quad (LTa (A q.1) P q.2) x ≤ -c * quad P x := fun q ↦ by
    by_cases h : NegDef (LTa (A q.1) P q.2)
    · obtain ⟨c, hc, h'⟩ := exists_rate hP h; exact ⟨c, hc, fun _ ↦ h'⟩
    · exact ⟨1, one_pos, fun h' ↦ absurd h' h⟩
  have := hμ.to_subtype
  choose c hc h4 using h4
  obtain ⟨⟨r, hr⟩, hle⟩ := Finite.exists_ge fun q ↦ (⟨c q, hc q⟩ : Set.Ioi (0 : ℝ))
  obtain ⟨M, hM⟩ := hμ.bddAbove
  refine ⟨isQLF_const hP fun t ht B hB ↦ ?_,
    gues_of_uniform hP hr (fun t ht ↦ hM ⟨t, ht, rfl⟩) fun t ht B hB x ↦ ?_⟩
  · obtain ⟨-, -, h⟩ := h t (T.kappa_subset ht) B hB; exact h
  · obtain ⟨j, rfl, h⟩ := h t (T.kappa_subset ht) B hB
    have h1 := h4 (j, ⟨_, t, T.kappa_subset ht, rfl⟩) h x
    have h2 : r ≤ c (j, ⟨_, t, T.kappa_subset ht, rfl⟩) := hle _
    nlinarith [quad_nonneg hP x]

end SwitchedTri
