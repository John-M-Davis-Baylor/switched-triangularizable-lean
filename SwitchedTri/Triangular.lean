/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Hilger

/-!
# Simultaneous triangularization (Theorem 4.1, Definitions 4.4–4.7, Lemma 4.5, Theorem 4.8)

* `SimTri` (Definition 4.4) and `lemma_4_5`: an invertible triangularizing matrix can be replaced
  by a unitary one (Gram–Schmidt).
* `schur` (Theorem 4.1): Schur triangularization with the eigenvalues in any prescribed order.
* `MutuallyDeflatable` (Definition 4.7) and `theorem_4_8`.
-/

@[expose] public section
open Matrix Polynomial

namespace SwitchedTri

variable {𝕂 : Type*} [RCLike 𝕂] {ι : Type*} {n : ℕ}

/-- **Definition 4.4.** One invertible `M` makes every `M Aᵢ M⁻¹` upper triangular. -/
def SimTri (A : ι → Matrix (Fin n) (Fin n) 𝕂) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) 𝕂, IsUnit M ∧ ∀ i, (M * A i * M⁻¹).IsUpperTriangular

/-- Simultaneous triangularization by a unitary matrix. -/
def SimTriU (A : ι → Matrix (Fin n) (Fin n) 𝕂) : Prop :=
  ∃ U ∈ unitaryGroup (Fin n) 𝕂, ∀ i, (U * A i * star U).IsUpperTriangular

/-- **Lemma 4.5.** A simultaneously triangularizable set is simultaneously triangularizable by a
unitary matrix. -/
theorem lemma_4_5 {A : ι → Matrix (Fin n) (Fin n) 𝕂} (h : SimTri A) : SimTriU A := by
  obtain ⟨M, hM, hA⟩ := h
  let f : Fin n → EuclideanSpace 𝕂 (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ M⁻¹ i j)
  have hc : Module.finrank 𝕂 (EuclideanSpace 𝕂 (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hc f
  let R := b.toBasis.toMatrix f
  have hR : R.IsUpperTriangular :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular hc f
  let Q : Matrix (Fin n) (Fin n) 𝕂 := Matrix.of fun i j ↦ b j i
  have hQR : Q * R = M⁻¹ := by
    ext i j
    have := congrArg (fun v : EuclideanSpace 𝕂 (Fin n) ↦ v i) (b.sum_repr (f j))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) this
    rw [mul_comm]; rfl
  have hQ : star Q * Q = 1 := by
    ext i j
    have := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [PiLp.inner_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Q, Matrix.star_apply, mul_comm]
  have hdM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hQ' : star Q = R * M := by
    calc star Q = star Q * (M⁻¹ * M) := by rw [Matrix.nonsing_inv_mul _ hdM, mul_one]
      _ = (star Q * Q) * R * M := by rw [← hQR]; simp only [Matrix.mul_assoc]
      _ = R * M := by rw [hQ, one_mul]
  have hRu : R * (M * Q) = 1 := by rw [← Matrix.mul_assoc, ← hQ', hQ]
  have hRi : R⁻¹ = M * Q := Matrix.inv_eq_right_inv hRu
  have hRinv : R⁻¹.IsUpperTriangular := by
    have : Invertible R := Matrix.invertibleOfIsUnitDet _
      ((Matrix.isUnit_iff_isUnit_det R).mp (IsUnit.of_mul_eq_one _ hRu))
    exact Matrix.blockTriangular_inv_of_blockTriangular hR
  have hQm : Q ∈ unitaryGroup (Fin n) 𝕂 := (Matrix.mem_unitaryGroup_iff').mpr hQ
  refine ⟨star Q, Unitary.star_mem hQm, fun i ↦ ?_⟩
  have e : star Q * A i * star (star Q) = R * (M * A i * M⁻¹) * R⁻¹ := by
    rw [hQ', hRi, ← hQ', star_star, hQ']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul _ hdM, Matrix.one_mul]
  rw [e]
  exact (hR.mul (hA i)).mul hRinv

theorem SimTriU.simTri {A : ι → Matrix (Fin n) (Fin n) 𝕂} (h : SimTriU A) : SimTri A := by
  obtain ⟨U, hU, hA⟩ := h
  have h1 : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  refine ⟨U, IsUnit.of_mul_eq_one _ h1, fun i ↦ ?_⟩
  rw [Matrix.inv_eq_right_inv h1]
  exact hA i

/-! ### Deflation -/

/-- **Definition 4.6** for `j = 1`: delete the first row and column. -/
def S1 {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  A.submatrix Fin.succ Fin.succ

/-- The block matrix `diag(1, W)`. -/
def border (W : Matrix (Fin n) (Fin n) 𝕂) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂 :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (W i') j) i

@[simp] theorem border_zero_zero (W : Matrix (Fin n) (Fin n) 𝕂) : border W 0 0 = 1 := rfl
@[simp] theorem border_zero_succ (W : Matrix (Fin n) (Fin n) 𝕂) (j : Fin n) :
    border W 0 j.succ = 0 := rfl
@[simp] theorem border_succ_zero (W : Matrix (Fin n) (Fin n) 𝕂) (i : Fin n) :
    border W i.succ 0 = 0 := rfl
@[simp] theorem border_succ_succ (W : Matrix (Fin n) (Fin n) 𝕂) (i j : Fin n) :
    border W i.succ j.succ = W i j := rfl

theorem star_border (W : Matrix (Fin n) (Fin n) 𝕂) : star (border W) = border (star W) := by
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [Matrix.star_apply]

theorem border_mem {W : Matrix (Fin n) (Fin n) 𝕂} (hW : W ∈ unitaryGroup (Fin n) 𝕂) :
    border W ∈ unitaryGroup (Fin (n + 1)) 𝕂 := by
  rw [Matrix.mem_unitaryGroup_iff] at hW ⊢
  rw [star_border]
  ext i j
  have h := fun i j ↦ congrFun (congrFun hW i) j
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply] at h
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, h, Matrix.one_apply, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm]

/-- Conjugating by `diag(1, W)` a matrix whose first column vanishes below the diagonal. -/
theorem border_conj {B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂} (hB : ∀ i : Fin n, B i.succ 0 = 0)
    (W : Matrix (Fin n) (Fin n) 𝕂) :
    (border W * B * star (border W)) 0 0 = B 0 0 ∧
      (∀ i : Fin n, (border W * B * star (border W)) i.succ 0 = 0) ∧
      ∀ i j : Fin n, (border W * B * star (border W)) i.succ j.succ =
        (W * S1 B * star W) i j := by
  rw [star_border]
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, hB, S1]

/-- A nonzero vector can be normalized and completed to a unitary matrix. -/
theorem exists_unitary_col {v : Fin (n + 1) → 𝕂} (hv : v ≠ 0) :
    ∃ U ∈ unitaryGroup (Fin (n + 1)) 𝕂, ∃ c : 𝕂, c ≠ 0 ∧ (fun k ↦ U k 0) = c • v := by
  let w : EuclideanSpace 𝕂 (Fin (n + 1)) := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun h ↦ hv (by simpa [w] using congrArg WithLp.ofLp h)
  let c : 𝕂 := ((‖w‖⁻¹ : ℝ) : 𝕂)
  have hc : c ≠ 0 := by simpa [c] using hw
  have hu : ‖c • w‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  have ho : Orthonormal 𝕂 (Set.domRestrict ({0} : Set (Fin (n + 1))) fun _ ↦ c • w) := by
    refine ⟨fun _ ↦ hu, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun i j ↦ b j i, ?_, c, hc, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [PiLp.inner_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.star_apply, mul_comm]
  · funext k
    have := hb 0 rfl
    simp only [Matrix.of_apply, this]
    rfl

/-- If the first column of the unitary `U` is an eigenvector of `A`, then `U* A U` is block upper
triangular. -/
theorem conj_col {A U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂}
    (hU : U ∈ unitaryGroup (Fin (n + 1)) 𝕂) {l : 𝕂}
    (h : A *ᵥ (fun k ↦ U k 0) = l • fun k ↦ U k 0) :
    (star U * A * U) 0 0 = l ∧ ∀ i : Fin n, (star U * A * U) i.succ 0 = 0 := by
  have key : ∀ i, (star U * A * U) i 0 = l * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) i 0 := by
    intro i
    have e : (star U * A * U) i 0 = (star U *ᵥ (A *ᵥ fun k ↦ U k 0)) i := by
      rw [Matrix.mulVec_mulVec]; rfl
    rw [e, h, Matrix.mulVec_smul, ← (Matrix.mem_unitaryGroup_iff').mp hU]
    rfl
  exact ⟨by simp [key], fun i ↦ by simp [key]⟩

/-- One deflation step. -/
theorem simTriU_step {A : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂}
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂} (hU : U ∈ unitaryGroup (Fin (n + 1)) 𝕂)
    (h : ∀ i, ∃ l : 𝕂, A i *ᵥ (fun k ↦ U k 0) = l • fun k ↦ U k 0)
    (hs : SimTriU fun i ↦ S1 (star U * A i * U)) : SimTriU A := by
  obtain ⟨W, hW, hWA⟩ := hs
  refine ⟨border W * star U, mul_mem (border_mem hW) (Unitary.star_mem hU), fun i ↦ ?_⟩
  obtain ⟨l, hl⟩ := h i
  obtain ⟨-, h2, h3⟩ := border_conj (conj_col hU hl).2 W
  have e : border W * star U * A i * star (border W * star U) =
      border W * (star U * A i * U) * star (border W) := by
    rw [star_mul, star_star]; simp only [Matrix.mul_assoc]
  rw [e]
  intro a b hab
  revert hab
  refine Fin.cases ?_ (fun a ↦ ?_) a
  · intro h; exact absurd h (Fin.not_lt_zero _)
  · refine Fin.cases ?_ (fun b ↦ ?_) b
    · intro _; exact h2 a
    · intro h; rw [h3]; exact hWA i (Fin.succ_lt_succ_iff.mp h)

/-! ### Mutually deflatable matrices -/

/-- **Definition 4.7.** The matrices share an eigenvector, the first column of a unitary `U`, and
after deleting the first row and column of `U* Aᵢ U` they are again mutually deflatable. -/
def MutuallyDeflatable : ∀ {n : ℕ}, (ι → Matrix (Fin n) (Fin n) 𝕂) → Prop
  | 0, _ => True
  | 1, _ => True
  | _ + 2, A => ∃ U ∈ unitaryGroup _ 𝕂,
      (∀ i, ∃ l : 𝕂, A i *ᵥ (fun k ↦ U k 0) = l • fun k ↦ U k 0) ∧
        MutuallyDeflatable fun i ↦ S1 (star U * A i * U)

/-- **Theorem 4.8.** Mutually deflatable matrices are simultaneously triangularizable. -/
theorem theorem_4_8 : ∀ {n : ℕ} {A : ι → Matrix (Fin n) (Fin n) 𝕂}, MutuallyDeflatable A →
    SimTriU A
  | 0, _, _ => ⟨1, one_mem _, fun _ i ↦ i.elim0⟩
  | 1, _, _ => ⟨1, one_mem _, fun _ i j h ↦ absurd h (by
      rw [Subsingleton.elim i j]; exact lt_irrefl _)⟩
  | _ + 2, _, ⟨_, hU, h, hs⟩ => simTriU_step hU h (theorem_4_8 hs)

/-- The converse of Theorem 4.8. -/
theorem mutuallyDeflatable_of_simTriU : ∀ {n : ℕ} {A : ι → Matrix (Fin n) (Fin n) 𝕂},
    SimTriU A → MutuallyDeflatable A
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | n + 2, A, ⟨U, hU, hA⟩ => by
    have h1 : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    refine ⟨star U, Unitary.star_mem hU, fun i ↦ ⟨(U * A i * star U) 0 0, ?_⟩,
      mutuallyDeflatable_of_simTriU ⟨1, one_mem _, fun i ↦ ?_⟩⟩
    · have e : A i * star U = star U * (U * A i * star U) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      funext k
      have := congrFun (congrFun e k) 0
      rw [Matrix.mul_apply (M := star U), Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at this
      · rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact this
      · intro j _
        exact mul_eq_zero_of_right _ (hA i (show (0 : Fin (n + 2)) < j.succ from Fin.succ_pos j))
    · rw [one_mul, star_one, mul_one, star_star]
      intro a b hab
      exact hA i (Fin.succ_lt_succ_iff.mpr hab)

/-! ### Schur's theorem -/

theorem charpoly_of_col {B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂}
    (hB : ∀ i : Fin n, B i.succ 0 = 0) :
    B.charpoly = (X - C (B 0 0)) * (S1 B).charpoly := by
  rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq]
    congr 1
    rw [Matrix.charpoly]
    congr 1
    ext i j : 2
    simp [S1, Matrix.charmatrix_apply, Matrix.diagonal_apply]
  · intro i _
    rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i), hB]
    simp

/-- **Theorem 4.1 (Schur).** For any ordering `l` of the eigenvalues of `A` there is a unitary `U`
such that `U A U*` is upper triangular with diagonal `l`. -/
theorem schur : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ),
    A.charpoly = ∏ i, (X - C (l i)) →
    ∃ U ∈ unitaryGroup (Fin n) ℂ, (U * A * star U).IsUpperTriangular ∧
      ∀ i, (U * A * star U) i i = l i
  | 0, _, _, _ => ⟨1, one_mem _, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, A, l, hl => by
    have hroot : A.charpoly.IsRoot (l 0) := by
      rw [hl, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    have hev : Module.End.HasEigenvalue (Matrix.toLin' A) (l 0) := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
        Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact hroot
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hAv : A *ᵥ v = l 0 • v := by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
    obtain ⟨U, hU, c, -, hUv⟩ := exists_unitary_col hv.2
    have hcol : A *ᵥ (fun k ↦ U k 0) = l 0 • fun k ↦ U k 0 := by
      rw [hUv, Matrix.mulVec_smul, hAv, smul_comm]
    obtain ⟨h00, hz⟩ := conj_col hU hcol
    have hU1 : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    have hch : (star U * A * U).charpoly = A.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    have hS : (S1 (star U * A * U)).charpoly = ∏ i : Fin n, (X - C (l i.succ)) := by
      have := charpoly_of_col hz
      rw [hch, hl, h00, Fin.prod_univ_succ] at this
      exact (mul_left_cancel₀ (X_sub_C_ne_zero (l 0)) this).symm
    obtain ⟨W, hW, hWt, hWd⟩ := schur _ (fun i ↦ l i.succ) hS
    obtain ⟨e0, e1, e2⟩ := border_conj hz W
    have e : border W * star U * A * star (border W * star U) =
        border W * (star U * A * U) * star (border W) := by
      rw [star_mul, star_star]; simp only [Matrix.mul_assoc]
    refine ⟨border W * star U, mul_mem (border_mem hW) (Unitary.star_mem hU), ?_, ?_⟩ <;> rw [e]
    · intro a b hab
      revert hab
      refine Fin.cases ?_ (fun a ↦ ?_) a
      · intro h; exact absurd h (Fin.not_lt_zero _)
      · refine Fin.cases ?_ (fun b ↦ ?_) b
        · intro _; exact e1 a
        · intro h; rw [e2]; exact hWt (Fin.succ_lt_succ_iff.mp h)
    · intro i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · rw [e0, h00]
      · rw [e2, hWd]

/-- Every complex matrix is unitarily triangularizable. -/
theorem simTriU_single (A : Matrix (Fin n) (Fin n) ℂ) : SimTriU fun _ : Unit ↦ A := by
  obtain ⟨s, hs⟩ : ∃ s : List ℂ, A.charpoly.roots = s := ⟨_, (Multiset.coe_toList _).symm⟩
  have hsp : A.charpoly = (A.charpoly.roots.map fun a ↦ X - C a).prod :=
    ((IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic A))
  have hlen : s.length = n := by
    have := congrArg natDegree hsp
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Matrix.charpoly_natDegree_eq_dim, hs] at this
    simpa using this.symm
  subst hlen
  obtain ⟨U, hU, h, -⟩ := schur A (fun i ↦ s.get i) (by
    rw [hsp, hs]
    simp only [Multiset.map_coe, Multiset.prod_coe]
    rw [← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp))
  exact ⟨U, hU, fun _ ↦ h⟩

end SwitchedTri
