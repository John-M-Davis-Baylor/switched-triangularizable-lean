/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Lyapunov
public import SwitchedTri.Triangular
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Construction of a common Lyapunov matrix (the proofs of Theorems 4.3, 4.9 and 5.2)

`exists_diag` is the common core of the three proofs. Given upper triangular matrices with bounded
entries whose diagonal entries satisfy `g ≤ -ε`, it finds one positive diagonal matrix `D` with
`L(T, D, μ) ≤ -c D` for all of them. The paper chooses the diagonal entries one after another
through determinants (see `SwitchedTri.Minors`); here they are powers of a large number, which
gives the uniform constant `c` needed for exponential stability.

`exists_common` transfers the result to real matrices `A = U* T U`. The matrix `U* D U` may have
nonreal entries, but on real vectors its form agrees with that of its real part `P`.
-/

@[expose] public section
open Matrix

namespace SwitchedTri

variable {ι : Type*} {n : ℕ}

/-- The form `re (z* L(T, D, μ) z)` for `D = diag p`, written through `T z`. -/
noncomputable def diagForm (T : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) (m : ℝ)
    (z : Fin n → ℂ) : ℝ :=
  ∑ i, p i * (2 * (star (z i) * (T *ᵥ z) i).re + m * ‖(T *ᵥ z) i‖ ^ 2)

private theorem row_bound {a b x r : ℝ} {ε C K : ℝ} (hε : 0 < ε)
    (ha : a ≤ 2 * (x * r)) (hb : b ≤ 2 * C * (x * r))
    (hK : K = 4 / ε + 4 * C ^ 2 / ε) : a + b ≤ ε / 2 * x ^ 2 + K * r ^ 2 := by
  have h1 : 2 * (x * r) ≤ ε / 4 * x ^ 2 + 4 / ε * r ^ 2 := by
    have := sq_nonneg (ε * x - 4 * r)
    rw [← sub_nonneg]
    have e : ε / 4 * x ^ 2 + 4 / ε * r ^ 2 - 2 * (x * r) = (ε * x - 4 * r) ^ 2 / (4 * ε) := by
      field_simp; ring
    rw [e]; positivity
  have h2 : 2 * C * (x * r) ≤ ε / 4 * x ^ 2 + 4 * C ^ 2 / ε * r ^ 2 := by
    rw [← sub_nonneg]
    have e : ε / 4 * x ^ 2 + 4 * C ^ 2 / ε * r ^ 2 - 2 * C * (x * r) =
        (ε * x - 4 * C * r) ^ 2 / (4 * ε) := by
      field_simp; ring
    rw [e]; positivity
  rw [hK]; linarith

/-- A bound on the graininess: `g(λ, μ) ≤ -ε` forces `μ ≤ 4/ε`. -/
theorem mu_le_of_g {z : ℂ} {m ε : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (h : g z m ≤ -ε) :
    m ≤ 4 / ε := by
  have h1 : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
  unfold g at h
  have h2 : ε ≤ 2 * ‖z‖ := by nlinarith [mul_nonneg hm (sq_nonneg ‖z‖)]
  have hz : 0 < ‖z‖ := by linarith
  have h3 : m * ‖z‖ ≤ 2 := by
    have : (m * ‖z‖) * ‖z‖ ≤ 2 * ‖z‖ := by nlinarith
    exact le_of_mul_le_mul_right this hz
  rw [le_div_iff₀ hε]
  nlinarith

/-- **The core construction.** One positive diagonal matrix works for all upper triangular
matrices with entries bounded by `C` whose diagonal entries satisfy `g ≤ -ε`. -/
theorem exists_diag (n : ℕ) {ε C : ℝ} (hε : 0 < ε) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ ∃ c > 0, ∀ (T : Matrix (Fin n) (Fin n) ℂ) (m : ℝ),
      T.IsUpperTriangular → (∀ i j, ‖T i j‖ ≤ C) → 0 ≤ m → (∀ i, g (T i i) m ≤ -ε) →
      ∀ z, diagForm T p m z ≤ -c * ∑ i, p i * ‖z i‖ ^ 2 := by
  set M : ℝ := 4 / ε
  have hM : 0 ≤ M := by positivity
  set K : ℝ := 4 / ε + 4 * (M * C) ^ 2 / ε + M with hKdef
  have hK : 0 < K := by positivity
  set R : ℝ := 1 + 4 * K * n ^ 2 * C ^ 2 / ε with hR
  have hR1 : 1 ≤ R := by rw [hR]; have : 0 ≤ 4 * K * n ^ 2 * C ^ 2 / ε := by positivity
                         linarith
  have hR0 : 0 < R := by linarith
  refine ⟨fun i ↦ R ^ (i : ℕ), fun i ↦ by positivity, ε / 4, by positivity, ?_⟩
  intro T m hT hTC hm hg z
  -- the part of row `i` strictly above the diagonal
  set r : Fin n → ℂ := fun i ↦ ∑ j ∈ Finset.Ioi i, T i j * z j with hr
  have hrow : ∀ i, (T *ᵥ z) i = T i i * z i + r i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, hr]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ ?_
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_Ioi.mp hj).ne', Finset.mem_univ j⟩
    · have h1 := Finset.ne_of_mem_erase hj
      have h2 : ¬ i < j := fun h ↦ hj' (Finset.mem_Ioi.mpr h)
      rw [hT (lt_of_le_of_ne (not_lt.mp h2) h1), zero_mul]
  have hrb : ∀ i, ‖r i‖ ^ 2 ≤ n * C ^ 2 * ∑ j ∈ Finset.Ioi i, ‖z j‖ ^ 2 := fun i ↦ by
    have h1 : ‖r i‖ ≤ ∑ j ∈ Finset.Ioi i, C * ‖z j‖ := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul]; gcongr; exact hTC i j)
    calc ‖r i‖ ^ 2 ≤ (∑ j ∈ Finset.Ioi i, C * ‖z j‖) ^ 2 := by gcongr
      _ ≤ (Finset.Ioi i).card * ∑ j ∈ Finset.Ioi i, (C * ‖z j‖) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ n * ∑ j ∈ Finset.Ioi i, (C * ‖z j‖) ^ 2 := by
        gcongr
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      _ = _ := by simp only [mul_pow, ← Finset.mul_sum]; ring
  -- the estimate for one row
  have hrowle : ∀ i, 2 * (star (z i) * (T *ᵥ z) i).re + m * ‖(T *ᵥ z) i‖ ^ 2 ≤
      -(ε / 2) * ‖z i‖ ^ 2 + K * ‖r i‖ ^ 2 := fun i ↦ by
    have hmM : m ≤ M := mu_le_of_g hε hm (hg i)
    have e1 : (star (z i) * (T *ᵥ z) i).re =
        (T i i).re * ‖z i‖ ^ 2 + (star (z i) * r i).re := by
      rw [hrow, mul_add, Complex.add_re]
      congr 1
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have e2 : ‖(T *ᵥ z) i‖ ^ 2 = ‖T i i‖ ^ 2 * ‖z i‖ ^ 2 + 2 * (star (T i i * z i) * r i).re +
        ‖r i‖ ^ 2 := by
      rw [hrow, ← mul_pow, ← norm_mul]
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have b1 : 2 * (star (z i) * r i).re ≤ 2 * (‖z i‖ * ‖r i‖) := by
      have := Complex.re_le_norm (star (z i) * r i)
      rw [norm_mul, norm_star] at this; linarith
    have b2 : m * (2 * (star (T i i * z i) * r i).re) ≤ 2 * (M * C) * (‖z i‖ * ‖r i‖) := by
      have h1 := Complex.re_le_norm (star (T i i * z i) * r i)
      rw [norm_mul, norm_star, norm_mul] at h1
      calc m * (2 * (star (T i i * z i) * r i).re)
          ≤ m * (2 * (‖T i i‖ * ‖z i‖ * ‖r i‖)) := by gcongr
        _ ≤ M * (2 * (C * ‖z i‖ * ‖r i‖)) := by gcongr; exact hTC i i
        _ = _ := by ring
    have b3 := row_bound hε b1 b2 rfl
    have b4 : m * ‖r i‖ ^ 2 ≤ M * ‖r i‖ ^ 2 := by gcongr
    have b5 := mul_le_mul_of_nonneg_right (hg i) (sq_nonneg ‖z i‖)
    unfold g at b5
    rw [e1, e2, hKdef]
    linarith
  -- sum over the rows, exchanging the order of summation
  have hswap : ∑ i : Fin n, R ^ (i : ℕ) * (K * ‖r i‖ ^ 2) ≤
      ε / 4 * ∑ j : Fin n, R ^ (j : ℕ) * ‖z j‖ ^ 2 := by
    calc ∑ i : Fin n, R ^ (i : ℕ) * (K * ‖r i‖ ^ 2)
        ≤ ∑ i : Fin n, R ^ (i : ℕ) * (K * (n * C ^ 2 * ∑ j ∈ Finset.Ioi i, ‖z j‖ ^ 2)) := by
          gcongr with i _; exact hrb i
      _ = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, K * n * C ^ 2 * (R ^ (i : ℕ) * ‖z j‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = ∑ j : Fin n, ∑ i ∈ Finset.Iio j, K * n * C ^ 2 * (R ^ (i : ℕ) * ‖z j‖ ^ 2) := by
          refine Finset.sum_comm' fun i j ↦ ?_
          simp
      _ ≤ ∑ j : Fin n, ∑ _i ∈ Finset.Iio j,
            K * n * C ^ 2 * (R ^ (j : ℕ) / R * ‖z j‖ ^ 2) := by
          gcongr with j _ i hi
          rw [le_div_iff₀ hR0, ← pow_succ]
          exact pow_le_pow_right₀ hR1 (Fin.lt_def.mp (Finset.mem_Iio.mp hi))
      _ ≤ ∑ j : Fin n, n * (K * n * C ^ 2 * (R ^ (j : ℕ) / R * ‖z j‖ ^ 2)) := by
          gcongr with j _
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      _ ≤ ∑ j : Fin n, ε / 4 * (R ^ (j : ℕ) * ‖z j‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : K * n ^ 2 * C ^ 2 ≤ ε / 4 * R := by
            rw [hR]
            have : ε / 4 * (1 + 4 * K * n ^ 2 * C ^ 2 / ε) = ε / 4 + K * n ^ 2 * C ^ 2 := by
              field_simp
            rw [this]; linarith
          have h2 : 0 ≤ R ^ (j : ℕ) * ‖z j‖ ^ 2 / R := by positivity
          calc n * (K * n * C ^ 2 * (R ^ (j : ℕ) / R * ‖z j‖ ^ 2))
              = K * n ^ 2 * C ^ 2 * (R ^ (j : ℕ) * ‖z j‖ ^ 2 / R) := by ring
            _ ≤ ε / 4 * R * (R ^ (j : ℕ) * ‖z j‖ ^ 2 / R) := by gcongr
            _ = _ := by field_simp
      _ = _ := by rw [Finset.mul_sum]
  calc diagForm T (fun i ↦ R ^ (i : ℕ)) m z
      ≤ ∑ i : Fin n, R ^ (i : ℕ) * (-(ε / 2) * ‖z i‖ ^ 2 + K * ‖r i‖ ^ 2) := by
        unfold diagForm
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrowle i) (by positivity)
    _ = -(ε / 2) * ∑ i : Fin n, R ^ (i : ℕ) * ‖z i‖ ^ 2 +
        ∑ i : Fin n, R ^ (i : ℕ) * (K * ‖r i‖ ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ _ := by linarith

/-! ### Transfer to real matrices -/

/-- A real vector as a complex vector. -/
def cv (x : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (x i : ℂ)

theorem cx_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    cx A *ᵥ cv x = cv (A *ᵥ x) := by
  ext i; simp [cx, cv, Matrix.mulVec, dotProduct]

/-- The real part of `U* diag(p) U`. -/
noncomputable def lyapP (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (star U * diagonal (fun i ↦ (p i : ℂ)) * U).map Complex.re

theorem dot_lyapP (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ lyapP U p *ᵥ y = ∑ i, p i * (star ((U *ᵥ cv x) i) * (U *ᵥ cv y) i).re := by
  have h1 : x ⬝ᵥ lyapP U p *ᵥ y =
      (star (cv x) ⬝ᵥ (star U * diagonal (fun i ↦ (p i : ℂ)) * U) *ᵥ cv y).re := by
    simp only [dotProduct, Matrix.mulVec, lyapP, cv, Matrix.map_apply, Complex.re_sum,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have h2 : star (cv x) ⬝ᵥ (star U * diagonal (fun i ↦ (p i : ℂ)) * U) *ᵥ cv y =
      star (U *ᵥ cv x) ⬝ᵥ diagonal (fun i ↦ (p i : ℂ)) *ᵥ (U *ᵥ cv y) := by
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc]
    rfl
  rw [h1, h2]
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]

theorem quad_lyapP (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) (x : Fin n → ℝ) :
    quad (lyapP U p) x = ∑ i, p i * ‖(U *ᵥ cv x) i‖ ^ 2 := by
  rw [quad, dot_lyapP]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp

/-- On real vectors the form of `U* D U` is real and equals that of its real part. -/
theorem quad_lyapP_complex (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) (x : Fin n → ℝ) :
    (quad (lyapP U p) x : ℂ) =
      star (cv x) ⬝ᵥ (star U * diagonal (fun i ↦ (p i : ℂ)) * U) *ᵥ cv x := by
  have h2 : star (cv x) ⬝ᵥ (star U * diagonal (fun i ↦ (p i : ℂ)) * U) *ᵥ cv x =
      star (U *ᵥ cv x) ⬝ᵥ diagonal (fun i ↦ (p i : ℂ)) *ᵥ (U *ᵥ cv x) := by
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc]
    rfl
  rw [h2, quad_lyapP]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : star ((U *ᵥ cv x) i) * (U *ᵥ cv x) i = ((‖(U *ᵥ cv x) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_left_comm, this]; push_cast; ring

theorem lyapP_posDef {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) : (lyapP U p).PosDef := by
  have hH : (star U * diagonal (fun i ↦ (p i : ℂ)) * U).IsHermitian := by
    have : (diagonal (fun i ↦ (p i : ℂ))).IsHermitian :=
      isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
    exact isHermitian_conjTranspose_mul_mul U this
  have hs : (lyapP U p).IsHermitian := by
    ext i j
    have := congrArg Complex.re (hH.apply i j)
    simpa [lyapP] using this
  rw [posDef_iff hs]
  intro x hx
  rw [quad_lyapP]
  have hy : U *ᵥ cv x ≠ 0 := fun h ↦ hx (by
    have h1 : star U *ᵥ (U *ᵥ cv x) = 0 := by rw [h, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff').mp hU, Matrix.one_mulVec] at h1
    ext i
    simpa [cv] using congrFun h1 i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp j).le (by positivity)) ⟨i, Finset.mem_univ i, ?_⟩
  have : 0 < ‖(U *ᵥ cv x) i‖ := norm_pos_iff.mpr hi
  exact mul_pos (hp i) (by positivity)

/-- The Lyapunov form of `A` with `P = re (U* D U)` is that of `T = U A U*` with `D`. -/
theorem quad_LTa_lyapP {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (A : Matrix (Fin n) (Fin n) ℝ) (m : ℝ) (x : Fin n → ℝ) :
    quad (LTa A (lyapP U p) m) x = diagForm (U * cx A * star U) p m (U *ᵥ cv x) := by
  have h : (U * cx A * star U) *ᵥ (U *ᵥ cv x) = U *ᵥ cv (A *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      (Matrix.mem_unitaryGroup_iff').mp hU, Matrix.mul_one, ← Matrix.mulVec_mulVec, cx_mulVec]
  rw [quad_LTa (lyapP_posDef hU hp).isHermitian, dot_lyapP, quad_lyapP, diagForm, h,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For `T = U A U*` upper triangular, the spectrum of `A` is the diagonal of `T`. -/
theorem mem_spec_iff {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hT : (U * cx A * star U).IsUpperTriangular) (z : ℂ) :
    z ∈ spec A ↔ ∃ i, (U * cx A * star U) i i = z := by
  have hc : (U * cx A * star U).charpoly = (cx A).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (Matrix.mem_unitaryGroup_iff').mp hU,
      Matrix.one_mul]
  rw [spec, Matrix.mem_spectrum_iff_isRoot_charpoly, ← hc,
    Matrix.charpoly_of_isUpperTriangular _ hT, Polynomial.IsRoot, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]
  exact exists_congr fun _ ↦ eq_comm

theorem norm_conj_le {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hA : ∀ i j, |A i j| ≤ C) (i j : Fin n) :
    ‖(U * cx A * star U) i j‖ ≤ n * (n * C) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hA i j)
  have hUb := entry_norm_bound_of_unitary hU
  have h1 : ∀ k, ‖(U * cx A) i k‖ ≤ n * C := fun k ↦ by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ ?_).trans_eq (b := ∑ _l : Fin n, C)
      (by simp))
    rw [norm_mul]
    calc _ ≤ 1 * C := by
          gcongr
          · exact hUb i l
          · simpa [cx] using hA l k
      _ = C := one_mul C
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ ?_).trans_eq
    (b := ∑ _l : Fin n, n * C) (by simp))
  rw [norm_mul, Matrix.star_apply, norm_star]
  calc _ ≤ (n * C) * 1 := by gcongr; exacts [h1 l, hUb j l]
    _ = n * C := mul_one _

/-- **One Lyapunov matrix for a uniformly Hilger family.** Let the real matrices `Aᵢ` with bounded
entries be triangularized by one unitary `U`. There are `D = diag p > 0` and `c > 0` such that
`P = re (U* D U)` satisfies `L(Aᵢ, P, μ) ≤ -c P` for every pair `(i, μ)` with `g(λ, μ) ≤ -ε` on
the spectrum of `Aᵢ`. -/
theorem exists_common {A : ι → Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hT : ∀ i, (U * cx (A i) * star U).IsUpperTriangular)
    {C ε : ℝ} (hA : ∀ i a b, |A i a b| ≤ C) (hε : 0 < ε) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ (lyapP U p).PosDef ∧ ∃ c > 0, ∀ i m, 0 ≤ m →
      (∀ z ∈ spec (A i), g z m ≤ -ε) →
      ∀ x, quad (LTa (A i) (lyapP U p) m) x ≤ -c * quad (lyapP U p) x := by
  obtain ⟨p, hp, c, hc, h⟩ := exists_diag n hε (C := n * (n * |C|))
  refine ⟨p, hp, lyapP_posDef hU hp, c, hc, fun i m hm hg x ↦ ?_⟩
  rw [quad_LTa_lyapP hU hp, quad_lyapP]
  exact h _ m (hT i) (norm_conj_le hU fun a b ↦ (hA i a b).trans (le_abs_self C)) hm
    (fun k ↦ hg _ ((mem_spec_iff hU (hT i) _).mpr ⟨k, rfl⟩)) _

/-- A uniform inequality gives negative definiteness. -/
theorem negDef_of_uniform {A P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {c m : ℝ} (hc : 0 < c)
    (h : ∀ x, quad (LTa A P m) x ≤ -c * quad P x) : NegDef (LTa A P m) := by
  rw [negDef_LTa_iff hP.isHermitian]
  intro x hx
  have := (posDef_iff hP.isHermitian).mp hP x hx
  exact (h x).trans_lt (by nlinarith)

end SwitchedTri
