/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales

/-!
# Hilger circles and the function `g` (Section 2)

The Hilger circle of graininess `m` (Definitions 2.2 and 5.6), the function
`g(λ, μ) = 2 Re λ + μ |λ|²` and Lemma 2.6. Hilger circles shrink as the graininess grows, so for a
graininess bounded by an *attained* maximum the condition at the maximum decides all of them
(the remark in Definition 2.5).
-/

@[expose] public section
open Matrix

namespace SwitchedTri

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The function `g(λ, μ) = 2 Re λ + μ |λ|²` of Lemma 2.6. -/
noncomputable def g (z : ℂ) (m : ℝ) : ℝ := 2 * z.re + m * ‖z‖ ^ 2

/-- **Definitions 2.2 and 5.6.** The Hilger circle of graininess `m`: the open disk of radius
`1/m` about `-1/m`, and the open left half-plane for `m = 0`. -/
noncomputable def hilgerCircle (m : ℝ) : Set ℂ :=
  if m = 0 then {z | z.re < 0} else {z | ‖z + (m : ℂ)⁻¹‖ < m⁻¹}

/-- The complexification of a real matrix. -/
def cx {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map (fun x ↦ (x : ℂ))

/-- The (complex) spectrum of a real matrix. -/
def spec (A : Matrix n n ℝ) : Set ℂ := spectrum ℂ (cx A)

/-- **Lemma 2.6**, for one eigenvalue. -/
theorem mem_hilgerCircle_iff {z : ℂ} {m : ℝ} (hm : 0 ≤ m) : z ∈ hilgerCircle m ↔ g z m < 0 := by
  unfold hilgerCircle g
  split_ifs with h
  · subst h; simp only [Set.mem_ofPred_eq, zero_mul, add_zero]; constructor <;> intro h <;> linarith
  · have hp : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
    have e : ‖z + (m : ℂ)⁻¹‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.re * m⁻¹ + m⁻¹ ^ 2 := by
      rw [← Complex.ofReal_inv, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply]
      simp; ring
    have hi : 0 < m⁻¹ := inv_pos.mpr hp
    rw [Set.mem_ofPred_eq, ← sq_lt_sq₀ (norm_nonneg _) hi.le, e]
    have e2 : m * (‖z‖ ^ 2 + 2 * z.re * m⁻¹) = 2 * z.re + m * ‖z‖ ^ 2 := by
      field_simp; ring
    rw [← e2]
    constructor
    · intro h1; exact mul_neg_of_pos_of_neg hp (by linarith)
    · intro h1; have := neg_of_mul_neg_right h1 hp.le; linarith

/-- **Lemma 2.6.** All eigenvalues of `A(t)` lie in the Hilger circle at `t`, for every `t ∈ T`,
if and only if `g(λ, μ(t)) < 0` for all of them. -/
theorem lemma_2_6 (T : TimeScale) (A : ℝ → Matrix n n ℝ) :
    (∀ t ∈ T, spec (A t) ⊆ hilgerCircle (T.μ t)) ↔
      ∀ t ∈ T, ∀ z ∈ spec (A t), g z (T.μ t) < 0 :=
  forall₂_congr fun t _ ↦ forall₂_congr fun _ _ ↦ mem_hilgerCircle_iff (T.mu_nonneg t)

/-- The center `-1/m` of the Hilger circle satisfies `g < 0` but is not regressive, so
regressivity in Definition 2.5 is not a consequence of `g < 0`. -/
theorem center_mem_hilgerCircle {m : ℝ} (hm : 0 < m) :
    (-(m : ℂ)⁻¹) ∈ hilgerCircle m ∧ 1 + (m : ℂ) * -(m : ℂ)⁻¹ = 0 := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · simp [hilgerCircle, hm.ne', hm]
  · field_simp; ring

theorem g_mono {z : ℂ} {m m' : ℝ} (h : m ≤ m') : g z m ≤ g z m' := by
  unfold g; gcongr

/-- Hilger circles shrink as the graininess grows. -/
theorem hilgerCircle_anti {m m' : ℝ} (hm : 0 ≤ m) (h : m ≤ m') :
    hilgerCircle m' ⊆ hilgerCircle m := fun _ hz ↦
  (mem_hilgerCircle_iff hm).mpr
    ((g_mono h).trans_lt ((mem_hilgerCircle_iff (hm.trans h)).mp hz))

/-- **Definition 2.5**, second sentence: if the largest graininess is attained, a constant matrix
is Hilger at every `t ∈ T` if and only if its spectrum lies in the smallest Hilger circle. -/
theorem hilger_iff_min (T : TimeScale) {M : ℝ} (hM : ∀ t ∈ T, T.μ t ≤ M) (ha : ∃ t ∈ T, T.μ t = M)
    (A : Matrix n n ℝ) :
    (∀ t ∈ T, spec A ⊆ hilgerCircle (T.μ t)) ↔ spec A ⊆ hilgerCircle M := by
  obtain ⟨t, ht, e⟩ := ha
  exact ⟨fun h ↦ e ▸ h t ht, fun h s hs ↦ h.trans (hilgerCircle_anti (T.mu_nonneg s) (hM s hs))⟩

/-- Every point of the open left half-plane lies in the Hilger circles of small graininess. -/
theorem exists_mem_hilgerCircle {z : ℂ} (hz : z.re < 0) :
    ∃ m > 0, z ∈ hilgerCircle m := by
  have hn : 0 < ‖z‖ ^ 2 := by
    have : z ≠ 0 := fun h ↦ by simp [h] at hz
    positivity
  refine ⟨-z.re / ‖z‖ ^ 2, div_pos (by linarith) hn, ?_⟩
  rw [mem_hilgerCircle_iff (div_pos (by linarith) hn).le, g, div_mul_cancel₀ _ hn.ne']
  linarith

end SwitchedTri
