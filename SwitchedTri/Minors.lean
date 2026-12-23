/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Lyapunov
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The construction of `D` by leading principal minors (proof of Theorem 4.3)

* `sylvester`: Theorem 4.2, Sylvester's criterion.
* `neg_LTa_apply`: the entries of `-L(T, D, μ)`.
* `J`: the number `J_d` of (4.1). It is written for the last index of an upper triangular
  matrix, and every leading principal minor has this form (`leading_LTa`).
* `det_neg_LTa`, `det_pos_iff_J`: the minor is positive if and only if `p_d > J_d`.
* `posDef_step`: the inductive step.
-/

@[expose] public section
open Matrix Finset
open scoped ComplexOrder

namespace SwitchedTri

variable {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}

/-- The leading block of a matrix. -/
abbrev lead (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) : Matrix (Fin n) (Fin n) 𝕂 :=
  M.submatrix Fin.castSucc Fin.castSucc

/-- One step of Sylvester's criterion. -/
theorem posDef_of_lead {M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂} (hM : M.IsHermitian)
    (h1 : (lead M).PosDef) (h2 : 0 < M.det) : M.PosDef := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let N := M.submatrix e e
  have hN : N.IsHermitian := hM.submatrix e
  have hdet : N.det = M.det := det_submatrix_equiv_self e M
  have h11 : N.toBlocks₁₁ = lead M := rfl
  have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᴴ := by
    ext i j; exact (hN.apply (Sum.inr i) (Sum.inl j)).symm
  have hA : N.toBlocks₁₁.PosDef := h11 ▸ h1
  have : Invertible N.toBlocks₁₁ := hA.isUnit.invertible
  have hb : N = fromBlocks N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₁₂ᴴ N.toBlocks₂₂ := by
    rw [← h21, fromBlocks_toBlocks]
  have hd := det_fromBlocks₁₁ N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₁₂ᴴ N.toBlocks₂₂
  rw [← hb, hdet, invOf_eq_nonsing_inv] at hd
  set S := N.toBlocks₂₂ - N.toBlocks₁₂ᴴ * N.toBlocks₁₁⁻¹ * N.toBlocks₁₂ with hS
  have hSpos : 0 < S.det := by
    rw [hd] at h2
    exact (pos_iff_pos_of_mul_pos h2).mp hA.det_pos
  have hSp : S.PosSemidef := by
    have : S = diagonal fun _ ↦ S.det := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [this]
    exact PosSemidef.diagonal fun _ ↦ hSpos.le
  have hNp : N.PosSemidef := by
    rw [hb]; exact (PosDef.fromBlocks₁₁ _ _ hA).mpr hSp
  have hMp : M.PosSemidef := by
    have := hNp.submatrix e.symm
    simpa [N] using this
  exact hMp.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr h2.ne'.isUnit)

/-- **Theorem 4.2 (Sylvester's criterion).** -/
theorem sylvester {M : Matrix (Fin n) (Fin n) 𝕂} (hM : M.IsHermitian) :
    M.PosDef ↔ ∀ k (hk : k ≤ n), 0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  constructor
  · intro h k hk
    exact (h.submatrix (Fin.castLE_injective hk)).det_pos
  · induction n with
    | zero => exact fun _ ↦ ⟨hM, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
    | succ n ih =>
      intro h
      refine posDef_of_lead hM (ih (hM.submatrix _) fun k hk ↦ ?_) (h (n + 1) le_rfl)
      exact h k (hk.trans n.le_succ)

/-- The `i, j` entry of `-L(T, D, μ)` for an upper triangular `T` and `D = diag p`. The conjugate
is on the first factor of the sum. The paper has it on the second. -/
theorem neg_LTa_apply {T : Matrix (Fin n) (Fin n) 𝕂} (hT : T.IsUpperTriangular) (p : Fin n → ℝ)
    (m : ℝ) (i j : Fin n) :
    (-LTa T (diagonal fun k ↦ (p k : 𝕂)) m) i j =
      -(p (min i j) : 𝕂) * ((if j ≤ i then star (T j i) else 0) + if i ≤ j then T i j else 0)
        - m * ∑ k ∈ Iic (min i j), (p k : 𝕂) * (star (T k i) * T k j) := by
  have h0 : ∀ a b, b < a → T a b = 0 := fun a b h ↦ hT h
  have hs : ∑ k ∈ Iic (min i j), (p k : 𝕂) * (star (T k i) * T k j) =
      ∑ k, (p k : 𝕂) * (star (T k i) * T k j) := by
    refine Finset.sum_subset (subset_univ _) fun k _ hk ↦ ?_
    rw [mem_Iic, not_le, min_lt_iff] at hk
    rcases hk with h | h <;> simp [h0 _ _ h]
  have h3 : (Tᴴ * diagonal (fun k ↦ (p k : 𝕂)) * T) i j =
      ∑ k, (p k : 𝕂) * (star (T k i) * T k j) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring
  rw [hs, Matrix.neg_apply, LTa, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, h3,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
    RCLike.real_smul_eq_coe_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [min_eq_left h.le, ite_eq_right (not_le.mpr h), ite_eq_left h.le, h0 _ _ h, star_zero]; ring
  · rw [min_self, ite_eq_left le_rfl, ite_eq_left le_rfl]; ring
  · rw [min_eq_right h.le, ite_eq_left h.le, ite_eq_right (not_le.mpr h), h0 _ _ h]; ring

/-- `-L(T, diag (p₁, …, p_{d-1}, x), μ)`. -/
noncomputable def negL (T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (p : Fin n → ℝ) (x m : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂 :=
  -LTa T (diagonal fun k ↦ ((Fin.snoc p x : Fin (n + 1) → ℝ) k : 𝕂)) m

theorem isUpperTriangular_lead {T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂}
    (hT : T.IsUpperTriangular) : (lead T).IsUpperTriangular := fun i j h ↦
  hT (show (Fin.castSucc j) < Fin.castSucc i from h)

/-- The leading block of `-L(T, D, μ)` is the same expression for the leading blocks. -/
theorem leading_LTa {T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂} (hT : T.IsUpperTriangular)
    (p : Fin n → ℝ) (x m : ℝ) :
    lead (negL T p x m) = -LTa (lead T) (diagonal fun k ↦ (p k : 𝕂)) m := by
  ext i j
  have h0 : ∀ j : Fin n, T (Fin.last n) j.castSucc = 0 := fun j ↦ hT (Fin.castSucc_lt_last j)
  simp [negL, LTa, Matrix.mul_apply, Fin.sum_univ_castSucc, h0, diagonal_apply, Fin.snoc]

/-- The last diagonal entry. -/
theorem negL_last {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : T.IsUpperTriangular)
    (p : Fin n → ℝ) (x m : ℝ) :
    negL T p x m (Fin.last n) (Fin.last n) =
      ((-x * g (T (Fin.last n) (Fin.last n)) m -
        m * ∑ k, p k * ‖T k.castSucc (Fin.last n)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.conj_mul']; simp
  have h2 : ∀ z : ℂ, star z + z = ((2 * z.re : ℝ) : ℂ) := fun z ↦ by
    rw [add_comm, Complex.star_def, Complex.add_conj]
  rw [negL, neg_LTa_apply hT, min_self, ite_eq_left le_rfl, ite_eq_left le_rfl, h2]
  have : Iic (Fin.last n) = univ := by ext; simp [Fin.le_last]
  have h3 : ∀ r : ℝ, (RCLike.ofReal r : ℂ) = (r : ℂ) := fun _ ↦ rfl
  rw [this, Fin.sum_univ_castSucc]
  simp only [h1, h3, Fin.snoc_castSucc, Fin.snoc_last, g]
  push_cast
  ring

/-- The other entries do not depend on the last number `x`. -/
theorem negL_congr {T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂} (hT : T.IsUpperTriangular)
    (p : Fin n → ℝ) (x y m : ℝ) {i j : Fin (n + 1)} (h : min i j ≠ Fin.last n) :
    negL T p x m i j = negL T p y m i j := by
  have hs : ∀ k, k ≠ Fin.last n →
      (Fin.snoc p x : Fin (n + 1) → ℝ) k = (Fin.snoc p y : Fin (n + 1) → ℝ) k := fun k hk ↦ by
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
    simp
  rw [negL, negL, neg_LTa_apply hT, neg_LTa_apply hT, hs _ h]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hs k fun hk' ↦ h (le_antisymm (Fin.le_last _) (hk'.symm.trans_le (mem_Iic.mp hk)))]

/-- The minor `M_{d,j}`: the last row and column `j` are deleted. It does not depend on `p_d`. -/
noncomputable def minorLast (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (p : Fin n → ℝ) (m : ℝ)
    (j : Fin (n + 1)) : ℂ :=
  ((negL T p 0 m).submatrix Fin.castSucc j.succAbove).det

theorem minorLast_last {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : T.IsUpperTriangular)
    (p : Fin n → ℝ) (m : ℝ) :
    minorLast T p m (Fin.last n) = (-LTa (lead T) (diagonal fun k ↦ (p k : ℂ)) m).det := by
  rw [minorLast, Fin.succAbove_last]
  exact congrArg det (leading_LTa hT p 0 m)

/-- **Formula (4.1)**, the number `J_d(A, μ)`. -/
noncomputable def J (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (p : Fin n → ℝ) (m : ℝ) : ℂ :=
  ((m * ∑ k, p k * ‖T k.castSucc (Fin.last n)‖ ^ 2 : ℝ) * minorLast T p m (Fin.last n) -
    ∑ j : Fin n, (-1) ^ (n + (j : ℕ)) * negL T p 0 m (Fin.last n) j.castSucc *
      minorLast T p m j.castSucc) /
  (-minorLast T p m (Fin.last n) * g (T (Fin.last n) (Fin.last n)) m)

/-- The determinant computed in the proof of Theorem 4.3:
`det L = -g(t_dd, μ) M_dd (p_d - J_d)`. -/
theorem det_neg_LTa {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : T.IsUpperTriangular)
    (p : Fin n → ℝ) (x m : ℝ) (hM : minorLast T p m (Fin.last n) ≠ 0)
    (hg : g (T (Fin.last n) (Fin.last n)) m ≠ 0) :
    (negL T p x m).det =
      -g (T (Fin.last n) (Fin.last n)) m * minorLast T p m (Fin.last n) * (x - J T p m) := by
  have hmin : ∀ j : Fin (n + 1),
      ((negL T p x m).submatrix (Fin.last n).succAbove j.succAbove).det = minorLast T p m j := by
    intro j
    rw [minorLast, Fin.succAbove_last]
    congr 1
    ext a b
    exact negL_congr hT p x 0 m
      (ne_of_lt ((min_le_left _ _).trans_lt (Fin.castSucc_lt_last a)))
  have hrow : ∀ j : Fin n, negL T p x m (Fin.last n) j.castSucc =
      negL T p 0 m (Fin.last n) j.castSucc := fun j ↦ negL_congr hT p x 0 m
    (ne_of_lt ((min_le_right _ _).trans_lt (Fin.castSucc_lt_last j)))
  have hg' : (g (T (Fin.last n) (Fin.last n)) m : ℂ) ≠ 0 := by exact_mod_cast hg
  rw [det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  simp only [hmin, hrow, negL_last hT p x m, J, Fin.val_last, Fin.val_castSucc]
  rw [show ((-1 : ℂ)) ^ (n + n) = 1 from Even.neg_one_pow ⟨n, rfl⟩]
  field_simp
  push_cast
  ring

theorem negL_isHermitian (T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (p : Fin n → ℝ) (x m : ℝ) :
    (negL T p x m).IsHermitian := by
  have hD : (diagonal fun k ↦ ((Fin.snoc p x : Fin (n + 1) → ℝ) k : 𝕂)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  unfold negL LTa
  refine IsHermitian.neg (IsHermitian.add ?_ ?_)
  · rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hD.eq]
    exact add_comm _ _
  · have := isHermitian_conjTranspose_mul_mul T hD
    rw [Matrix.IsHermitian, conjTranspose_smul, this.eq]; simp

/-- `J_d` is real when the smaller minor is positive. -/
theorem J_im {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : T.IsUpperTriangular)
    {p : Fin n → ℝ} {m : ℝ} (hM : 0 < minorLast T p m (Fin.last n))
    (hg : g (T (Fin.last n) (Fin.last n)) m < 0) : (J T p m).im = 0 := by
  have h := det_neg_LTa hT p 0 m hM.ne' hg.ne
  have h1 : (negL T p 0 m).det.im = 0 := by
    have := det_conjTranspose (negL T p 0 m)
    rw [(negL_isHermitian T p 0 m).eq] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  obtain ⟨hr, hi⟩ := Complex.pos_iff.mp hM
  rw [h] at h1
  simp only [neg_mul, Complex.ofReal_zero, zero_sub, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← hi, mul_zero, zero_mul,
    sub_zero, add_zero, neg_neg, mul_neg, mul_eq_zero] at h1
  rcases h1 with (h1 | h1) | h1
  · exact absurd h1 hg.ne
  · exact absurd h1 hr.ne'
  · exact h1

/-- The leading principal minor of order `d` is positive if and only if `p_d > J_d`, provided
that the one of order `d - 1` is positive. -/
theorem det_pos_iff_J {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : T.IsUpperTriangular)
    {p : Fin n → ℝ} {x m : ℝ} (hM : 0 < minorLast T p m (Fin.last n))
    (hg : g (T (Fin.last n) (Fin.last n)) m < 0) :
    0 < (negL T p x m).det ↔ (J T p m).re < x := by
  have hJ : J T p m = ((J T p m).re : ℂ) := by
    apply Complex.ext <;> simp [J_im hT hM hg]
  obtain ⟨hr, hi⟩ := Complex.pos_iff.mp hM
  have hMr : minorLast T p m (Fin.last n) = ((minorLast T p m (Fin.last n)).re : ℂ) := by
    apply Complex.ext <;> simp [← hi]
  rw [det_neg_LTa hT p x m hM.ne' hg.ne, hJ, hMr]
  rw [show (-(g (T (Fin.last n) (Fin.last n)) m : ℂ) *
      ((minorLast T p m (Fin.last n)).re : ℂ) * ((x : ℂ) - ((J T p m).re : ℂ))) =
      ((-g (T (Fin.last n) (Fin.last n)) m * (minorLast T p m (Fin.last n)).re *
        (x - (J T p m).re) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re, Complex.zero_lt_real,
    mul_pos_iff_of_pos_left (mul_pos (neg_pos.mpr hg) hr), sub_pos]

/-- **The inductive step of Theorem 4.3.** If `-L` is positive definite for the leading block and
`p_d > J_d`, then `-L` is positive definite. -/
theorem posDef_step {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : T.IsUpperTriangular)
    {p : Fin n → ℝ} {x m : ℝ} (hg : g (T (Fin.last n) (Fin.last n)) m < 0)
    (h : (-LTa (lead T) (diagonal fun k ↦ (p k : ℂ)) m).PosDef) (hx : (J T p m).re < x) :
    (negL T p x m).PosDef := by
  have hM : 0 < minorLast T p m (Fin.last n) := by rw [minorLast_last hT]; exact h.det_pos
  exact posDef_of_lead (negL_isHermitian T p x m)
    (by have := leading_LTa hT p x m; rw [this]; exact h)
    ((det_pos_iff_J hT hM hg).mpr hx)

/-- The recursive choice of `D` for one Hilger matrix, as in the paper: every entry can be any
number above the corresponding `J_d`. -/
theorem exists_diag_minors {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) {m : ℝ}
    (hg : ∀ i, g (T i i) m < 0) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ (-LTa T (diagonal fun k ↦ (p k : ℂ)) m).PosDef := by
  induction n with
  | zero => exact ⟨fun _ ↦ 1, fun i ↦ i.elim0,
      (sylvester (by ext i; exact i.elim0)).mpr fun k hk ↦ by
        obtain rfl := Nat.le_zero.mp hk; simp⟩
  | succ n ih =>
    obtain ⟨p, hp, h⟩ := ih (isUpperTriangular_lead hT) fun i ↦ hg i.castSucc
    refine ⟨Fin.snoc p (max 0 (J T p m).re + 1), fun i ↦ ?_, posDef_step hT (hg _) h ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [Fin.snoc_last]; positivity
      · simpa using hp i
    · exact (le_max_right _ _).trans_lt (lt_add_one _)

end SwitchedTri
