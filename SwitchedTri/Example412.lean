/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Small
public import SwitchedTri.Triangular
public import SwitchedTri.Classes
public import Mathlib.Algebra.Order.Star.Real

/-!
# Example 4.12

Three matrices, no two of which commute, with a common unitary triangularization. All numbers
of the example are checked, with the entries of `T₁`, `T₂` and `T₃` corrected (see
`notes/corrections.md`). The printed `P = diag(1, 7/3, 1)` is right.
-/

@[expose] public section
open Matrix TimeScale Complex

namespace SwitchedTri.Example412

/-- The three matrices. -/
def A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![-1, -3, 1; 0, -3, 0; -1, -1, -1], !![-2, -1, 1; 0, -1, 0; -1, 1, -2],
    !![-1, -1, 2; 0, -2, 0; -2, 2, -1]]

/-- `1/√2`. -/
noncomputable def w : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem w_mul : w * w = 1 / 2 := by
  rw [w, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem w_star : star w = w := Complex.conj_ofReal _

/-- The unitary matrix of the example. -/
noncomputable def U : Matrix (Fin 3) (Fin 3) ℂ := !![w, 0, -I * w; w, 0, I * w; 0, 1, 0]

theorem U_star : star U = !![w, w, 0; 0, 0, 1; I * w, -I * w, 0] := by
  have h := w_star
  rw [Complex.star_def] at h
  ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.star_apply, h]

theorem U_mem : U ∈ unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, U_star, U]
  have h := w_mul
  have h2 := I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination 2 * h - w * w * h2
  · linear_combination w * w * h2
  · linear_combination w * w * h2
  · linear_combination 2 * h - w * w * h2

/-- The triangular matrices, with the entries corrected. -/
noncomputable def Tr : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![-1 + I, 0, (-3 + I) * w; 0, -1 - I, (-3 - I) * w; 0, 0, -3],
    !![-2 + I, 0, (-1 - I) * w; 0, -2 - I, (-1 + I) * w; 0, 0, -1],
    !![-1 + 2 * I, 0, (-1 - 2 * I) * w; 0, -1 - 2 * I, (-1 + 2 * I) * w; 0, 0, -2]]

/-- `U Aᵢ U* = Tᵢ`. -/
theorem conj_eq (i : Fin 3) : U * cx (A i) * star U = Tr i := by
  rw [U_star, U]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [A, Tr, cx, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, Matrix.vecHead,
      Matrix.vecTail] <;> ring_nf <;>
    simp only [I_sq, show w ^ 2 = 1 / 2 by rw [sq]; exact w_mul] <;> ring_nf

theorem simTri : SimTri fun i ↦ cx (A i) :=
  SimTriU.simTri ⟨U, U_mem, fun i ↦ by
    rw [conj_eq]
    intro a b h
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [Tr]⟩

/-- No two of the matrices commute. -/
theorem not_commute : A 0 * A 1 ≠ A 1 * A 0 ∧ A 0 * A 2 ≠ A 2 * A 0 ∧ A 1 * A 2 ≠ A 2 * A 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have h1 := congrFun (congrFun h 0) 1 <;>
    norm_num [A, Matrix.mul_apply, Fin.sum_univ_three] at h1

theorem mem_spec_A (i : Fin 3) (z : ℂ) : z ∈ spec (A i) ↔ ∃ a, Tr i a a = z := by
  rw [mem_spec_iff U_mem (by
    rw [conj_eq]; intro a b h
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [Tr]), conj_eq]

/-- All three matrices are Hilger for `μ = 1/4`. -/
theorem hilger (i : Fin 3) : spec (A i) ⊆ hilgerCircle (1 / 4) := by
  rintro z hz
  obtain ⟨a, rfl⟩ := (mem_spec_A i z).mp hz
  rw [mem_hilgerCircle_iff (by norm_num), g, Complex.sq_norm, Complex.normSq_apply]
  fin_cases i <;> fin_cases a <;> norm_num [Tr]

/-- `-L(Aᵢ, diag(1, x, 1), 1/4)`. -/
noncomputable def N (x : ℝ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![3 / 2, 2, 0; 2, -5 / 2 + 15 / 4 * x, 3 / 2; 0, 3 / 2, 3 / 2],
    !![11 / 4, 3 / 4, 0; 3 / 4, -1 / 2 + 7 / 4 * x, -1 / 4; 0, -1 / 4, 11 / 4],
    !![3 / 4, 7 / 4, 0; 7 / 4, -5 / 4 + 3 * x, -1; 0, -1, 3 / 4]]

theorem neg_LTa_A (x : ℝ) (i : Fin 3) : -LTa (A i) (diagonal ![1, x, 1]) (1 / 4) = N x i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [LTa, A, N, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply] <;> ring

/-- The three determinants of the example, as functions of `p₃ = x`. -/
theorem det_N (x : ℝ) : (N x 0).det = -15 + 135 / 16 * x ∧ (N x 1).det = -11 / 2 + 847 / 64 * x ∧
    (N x 2).det = -15 / 4 + 27 / 16 * x := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [N, det_fin_three] <;> ring

theorem LTa_cx {n : ℕ} (B P : Matrix (Fin n) (Fin n) ℝ) (m : ℝ) :
    LTa (cx B) (cx P) m = cx (LTa B P m) := by
  have h : (cx B)ᴴ = cx Bᴴ := by ext i j; simp [cx]
  ext i j
  simp only [LTa, h, ← cx_mul]
  simp [cx]

/-- `U* diag(1, 1, x) U = diag(1, x, 1)`. In particular `P = diag(1, 7/3, 1)` for
`D = diag(1, 1, 7/3)`. -/
theorem conj_diag (x : ℝ) :
    star U * diagonal ![1, 1, (x : ℂ)] * U = cx (diagonal ![1, x, 1]) := by
  rw [U_star, U]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [cx, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal] <;> ring_nf <;>
    norm_num [I_sq, show w ^ 2 = 1 / 2 by rw [sq]; exact w_mul]

/-- The determinants of `-L(Tᵢ, D, 1/4)` for `D = diag(1, 1, x)` are those of `N x i`. -/
theorem det_neg_LTa_Tr (x : ℝ) (i : Fin 3) :
    (-LTa (Tr i) (diagonal ![1, 1, (x : ℂ)]) (1 / 4)).det = ((N x i).det : ℂ) := by
  have h1 : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp U_mem
  have h2 : U * cx (diagonal ![1, x, 1]) * star U = diagonal ![1, 1, (x : ℂ)] := by
    calc _ = (U * star U) * diagonal ![1, 1, (x : ℂ)] * (U * star U) := by
          rw [← conj_diag]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have h3 : U.det * (star U).det = 1 := by rw [← det_mul, h1, det_one]
  have h4 : -(U * cx (LTa (A i) (diagonal ![1, x, 1]) (1 / 4)) * star U) =
      U * cx (N x i) * star U := by
    rw [← neg_LTa_A, ← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 2; ext a b; simp [cx]
  rw [← h2, ← conj_eq, LTa_conj U_mem, LTa_cx, h4, det_mul, det_mul, mul_right_comm, h3, one_mul]
  exact ((algebraMap ℝ ℂ).map_det (N x i)).symm

/-- The first two leading principal minors of `-L(Tᵢ, diag p, 1/4)`. -/
theorem minors (p : Fin 3 → ℝ) (i : Fin 3) :
    let L := -LTa (Tr i) (diagonal fun k ↦ (p k : ℂ)) (1 / 4)
    L 0 0 = ![3 / 2, 11 / 4, 3 / 4] i * p 0 ∧
      L 0 0 * L 1 1 - L 0 1 * L 1 0 = ![9 / 4, 121 / 16, 9 / 16] i * (p 0 * p 1) := by
  intro L
  have h1 : L 0 0 = ![3 / 2, 11 / 4, 3 / 4] i * p 0 := by
    fin_cases i <;> simp [L, LTa, Tr, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply,
      map_ofNat] <;> ring_nf <;> simp only [I_sq] <;> ring_nf
  have h2 : L 1 1 = ![3 / 2, 11 / 4, 3 / 4] i * p 1 := by
    fin_cases i <;> simp [L, LTa, Tr, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply,
      map_ofNat] <;> ring_nf <;> simp only [I_sq] <;> ring_nf
  have h3 : L 0 1 = 0 := by
    fin_cases i <;> simp [L, LTa, Tr, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply]
  refine ⟨h1, ?_⟩
  rw [h1, h2, h3]
  fin_cases i <;> simp <;> ring

/-- The matrix `P = diag(1, 7/3, 1)`. -/
noncomputable def P : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 7 / 3, 1]

theorem P_posDef : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- `L(Aᵢ, P, 1/4)` is negative definite. -/
theorem negDef (i : Fin 3) : NegDef (LTa (A i) P (1 / 4)) := by
  have h := det_N (7 / 3)
  rw [NegDef, P, neg_LTa_A]
  fin_cases i
  · exact posDef_three (by norm_num) (by norm_num) (h.1.symm ▸ by norm_num)
  · exact posDef_three (by norm_num) (by norm_num) (h.2.1.symm ▸ by norm_num)
  · exact posDef_three (by norm_num) (by norm_num) (h.2.2.symm ▸ by norm_num)

/-- **Example 4.12.** On every time scale with graininess at most `1/4`, `xᵀ P x` is a common
quadratic Lyapunov function, and the switched system is exponentially stable under arbitrary
switching. -/
theorem stable {T : TimeScale} (hμ : ∀ t ∈ T, T.μ t ≤ 1 / 4) :
    IsQLF T (arbitrary A) (fun _ ↦ P) ∧ GUES T (arbitrary A) := by
  choose c hc h using fun i ↦ exists_rate P_posDef (negDef i)
  obtain ⟨⟨r, hr⟩, hle⟩ := Finite.exists_ge fun i ↦ (⟨c i, hc i⟩ : Set.Ioi (0 : ℝ))
  refine ⟨isQLF_const P_posDef ?_, gues_of_uniform P_posDef hr hμ ?_⟩
  · rintro t ht _ ⟨i, rfl⟩
    exact lemma_3_4 P_posDef (negDef i) (hμ t (T.kappa_subset ht))
  · rintro t ht _ ⟨i, rfl⟩ x
    have h1 := quad_LTa_mono (A := A i) P_posDef (hμ t (T.kappa_subset ht)) x
    have h2 := h i x
    have h3 : r ≤ c i := hle i
    nlinarith [quad_nonneg P_posDef x]

end SwitchedTri.Example412
