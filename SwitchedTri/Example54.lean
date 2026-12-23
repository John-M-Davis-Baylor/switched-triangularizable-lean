/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Small
public import SwitchedTri.Constrained
public import SwitchedTri.Counterexamples

/-!
# Example 5.4

Two matrices on a time scale with the graininesses `1` and `1/5`. The paper gives the matrices to
four decimals. Here they are defined from the printed triangular matrices and the printed
orthogonal matrix, and `A_printed` compares them with the printed decimals. The triangularization
is `U A Uᵀ`, not `Uᵀ A U`.
-/

@[expose] public section
open Matrix TimeScale

namespace SwitchedTri.Example54

/-- `√2`. -/
noncomputable def r : ℝ := Real.sqrt 2
/-- `1/√11`. -/
noncomputable def q : ℝ := (Real.sqrt 11)⁻¹

theorem r_sq : r * r = 2 := Real.mul_self_sqrt (by norm_num)
theorem q_sq : q * q = 1 / 11 := by
  rw [q, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The orthogonal matrix of the example. -/
noncomputable def U : Matrix (Fin 2) (Fin 2) ℝ := !![3 * q, r * q; -(r * q), 3 * q]

theorem U_mem : U ∈ unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 := r_sq
  have h2 := q_sq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · linear_combination 11 * h2 + q * q * h1
  · ring
  · ring
  · linear_combination 11 * h2 + q * q * h1

/-- The printed triangular matrices. -/
noncomputable def Tr : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![-1, -2.6484; 0, -0.5], !![-6, -0.1943; 0, -8]]

/-- The matrices of the example. -/
noncomputable def A (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := star U * Tr i * U

/-- The printed decimals of the two matrices. -/
noncomputable def printed : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![0.1124, -2.3597; 0.2887, -1.6124], !![-6.2887, 0.6124; 0.8067, -7.7113]]

theorem r_bounds : 1.41421 < r ∧ r < 1.41422 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem conj_formula (t u v : ℝ) : star U * !![t, u; 0, v] * U =
    !![(9 * t - 3 * r * u + 2 * v) / 11, (3 * r * t + 9 * u - 3 * r * v) / 11;
       (3 * r * t - 2 * u - 3 * r * v) / 11, (2 * t + 3 * r * u + 9 * v) / 11] := by
  have h1 := r_sq
  have h2 := q_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · linear_combination (9 * t - 3 * r * u + r * r * v) * h2 + v / 11 * h1
  · linear_combination (3 * r * t + 9 * u - 3 * r * v) * h2
  · linear_combination (3 * r * t - r * r * u - 3 * r * v) * h2 - u / 11 * h1
  · linear_combination (r * r * t + 3 * r * u + 9 * v) * h2 + t / 11 * h1

/-- The matrices agree with the printed ones to four decimals. -/
theorem A_printed (i a b : Fin 2) : |A i a b - printed i a b| < 1 / 10000 := by
  obtain ⟨h3, h4⟩ := r_bounds
  have e2 : A 0 = _ := conj_formula (-1) (-2.6484) (-0.5)
  have e3 : A 1 = _ := conj_formula (-6) (-0.1943) (-8)
  fin_cases i
  · change |A 0 a b - printed 0 a b| < _
    rw [e2]
    fin_cases a <;> fin_cases b <;> norm_num [printed, abs_lt] <;> constructor <;> linarith
  · change |A 1 a b - printed 1 a b| < _
    rw [e3]
    fin_cases a <;> fin_cases b <;> norm_num [printed, abs_lt] <;> constructor <;> linarith

theorem Tr_zero : Tr 0 = !![-1, -2.6484; 0, -0.5] := rfl
theorem Tr_one : Tr 1 = !![-6, -0.1943; 0, -8] := rfl

theorem Tr_upper (i : Fin 2) : (Tr i).IsUpperTriangular := by
  intro a b h
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [Tr]

/-- `U Aᵢ Uᵀ = Tᵢ`. -/
theorem conj_eq (i : Fin 2) : U * A i * star U = Tr i := by
  have h : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp U_mem
  calc U * A i * star U = (U * star U) * Tr i * (U * star U) := by
        simp only [A, Matrix.mul_assoc]
    _ = Tr i := by rw [h, Matrix.one_mul, Matrix.mul_one]

/-- `D = diag(1, 11)`. -/
noncomputable def D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 11]

/-- The printed `P = Uᵀ D U`. -/
noncomputable def P : Matrix (Fin 2) (Fin 2) ℝ :=
  !![31 / 11, -(30 * Real.sqrt 2) / 11; -(30 * Real.sqrt 2) / 11, 101 / 11]

theorem P_eq : P = star U * D * U := by
  have h1 := r_sq
  have h2 := q_sq
  change !![31 / 11, -(30 * r) / 11; -(30 * r) / 11, 101 / 11] = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, D, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, diagonal_apply]
  · linear_combination -(9 + 11 * (r * r)) * h2 - h1
  · linear_combination 30 * r * h2
  · linear_combination 30 * r * h2
  · linear_combination -(r * r + 99) * h2 - h1 / 11

theorem conjP : U * P * star U = D := by
  have h : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp U_mem
  calc U * P * star U = (U * star U) * D * (U * star U) := by
        simp only [P_eq, Matrix.mul_assoc]
    _ = D := by rw [h, Matrix.one_mul, Matrix.mul_one]

/-- Definiteness can be checked on the triangular matrices. -/
theorem posDef_iff_tri (i : Fin 2) (m c : ℝ) :
    (c • LTa (A i) P m).PosDef ↔ (c • LTa (Tr i) D m).PosDef := by
  have hu : IsUnit (star U) := by
    exact IsUnit.star (Unitary.isUnit_coe (U := ⟨U, U_mem⟩))
  rw [← conj_eq i, ← conjP, LTa_conj U_mem, ← hu.posDef_star_left_conjugate_iff, star_star]
  simp

theorem P_posDef : P.PosDef := by
  refine posDef_two (by norm_num) ?_
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

theorem LTr (t u v x m : ℝ) (c : ℝ) :
    c • LTa !![t, u; 0, v] (diagonal ![1, x]) m =
      !![c * (2 * t + m * t * t), c * (u + m * t * u); c * (u + m * t * u),
        c * (2 * x * v + m * (u * u + x * v * v))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [LTa, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul, star_trivial] <;>
    norm_num <;> left <;> ring

theorem negDef_iff_tri (i : Fin 2) (m : ℝ) :
    NegDef (LTa (A i) P m) ↔ ((-1 : ℝ) • LTa (Tr i) D m).PosDef := by
  rw [← posDef_iff_tri, NegDef, neg_one_smul]

/-- `L(A₁, P, 1)`, `L(A₁, P, 1/5)` and `L(A₂, P, 1/5)` are negative definite. -/
theorem negDef_A : NegDef (LTa (A 0) P 1) ∧ NegDef (LTa (A 0) P (1 / 5)) ∧
    NegDef (LTa (A 1) P (1 / 5)) := by
  simp only [negDef_iff_tri, D]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Tr_zero, Tr_one, LTr] <;>
    refine posDef_two ?_ ?_ <;> norm_num

/-- `L(A₂, P, 1)` is positive definite, so `P` does not give a common Lyapunov function. -/
theorem posDef_A2 : (LTa (A 1) P 1).PosDef := by
  have := (posDef_iff_tri 1 1 1).mpr (by
    simp only [Tr_one, D, LTr]
    refine posDef_two ?_ ?_ <;> norm_num)
  simpa using this

/-- The value of `J₂` for a real triangular `2 × 2` matrix and `p₁ = 1`. -/
theorem J_two (t u v m : ℝ) :
    J !![(t : ℂ), u; 0, v] (fun _ : Fin 1 ↦ 1) m =
      ((m * u ^ 2 * -g (t : ℂ) m + (u + m * t * u) ^ 2) / (g (t : ℂ) m * g (v : ℂ) m) : ℝ) := by
  have h0 : ∀ i j, negL !![(t : ℂ), u; 0, v] (fun _ : Fin 1 ↦ 1) 0 m i j =
      ((!![-(2 * t + m * t * t), -(u + m * t * u); -(u + m * t * u), -(m * (u * u))] i j : ℝ) :
        ℂ) := by
    intro i j
    have h2 : negL !![(t : ℂ), u; 0, v] (fun _ : Fin 1 ↦ 1) 0 m =
        -LTa !![(t : ℂ), u; 0, v] (diagonal ![1, 0]) m := by
      unfold negL
      congr 2
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Fin.snoc]
    rw [h2]
    fin_cases i <;> fin_cases j <;>
      simp [LTa, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> ring
  have h1 : minorLast !![(t : ℂ), u; 0, v] (fun _ : Fin 1 ↦ 1) m (Fin.last 1) =
      ((-g (t : ℂ) m : ℝ) : ℂ) := by
    rw [minorLast, det_fin_one, submatrix_apply, h0, g_ofReal]
    simp; ring
  have h2 : minorLast !![(t : ℂ), u; 0, v] (fun _ : Fin 1 ↦ 1) m (Fin.castSucc 0) =
      ((-(u + m * t * u) : ℝ) : ℂ) := by
    rw [minorLast, det_fin_one, submatrix_apply, h0]
    simp
  have h3 : negL !![(t : ℂ), u; 0, v] (fun _ : Fin 1 ↦ 1) 0 m (Fin.last 1) (Fin.castSucc 0) =
      ((-(u + m * t * u) : ℝ) : ℂ) := by
    rw [h0]; simp
  rw [J, Fin.sum_univ_one, Fin.sum_univ_one, h1, h2, h3]
  have h4 : (!![(t : ℂ), u; 0, v]) (Fin.last 1) (Fin.last 1) = v := rfl
  have h5 : (!![(t : ℂ), u; 0, v]) (Fin.castSucc 0) (Fin.last 1) = u := rfl
  rw [h4, h5, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h6 : (-1 : ℂ) ^ (1 + ((0 : Fin 1) : ℕ)) = ((-1 : ℝ) : ℂ) := by simp
  rw [h6, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  norm_cast
  congr 1
  · push_cast; ring
  · ring

/-- The three values `J₂(A₁, 1) ≈ 9.3520`, `J₂(A₁, 1/5) ≈ 4.1018` and `J₂(A₂, 1/5) ≈ 0.0025`. The
paper has `4.1017` for the second. -/
theorem J_values :
    |(J (cx (Tr 0)) (fun _ : Fin 1 ↦ 1) 1).re - 9.3520| < 1 / 10000 ∧
    |(J (cx (Tr 0)) (fun _ : Fin 1 ↦ 1) (1 / 5)).re - 4.1018| < 1 / 10000 ∧
    |(J (cx (Tr 1)) (fun _ : Fin 1 ↦ 1) (1 / 5)).re - 0.0025| < 1 / 10000 := by
  have h : ∀ t u v : ℝ, cx !![t, u; 0, v] = !![(t : ℂ), u; 0, v] := fun t u v ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cx]
  simp only [Tr_zero, Tr_one, h]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [J_two, Complex.ofReal_re, g_ofReal, g_ofReal, abs_lt] <;> norm_num

theorem cx_star (V : Matrix (Fin 2) (Fin 2) ℝ) : star (cx V) = cx (star V) := by
  ext i j; simp [cx, Matrix.star_apply]

theorem cx_U_mem : cx U ∈ unitaryGroup (Fin 2) ℂ := by
  have h : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp U_mem
  rw [Matrix.mem_unitaryGroup_iff, cx_star, ← cx_mul, h]
  ext i j; simp [cx, Matrix.one_apply]; split_ifs <;> simp

theorem cx_conj_eq (i : Fin 2) : cx U * cx (A i) * star (cx U) = cx (Tr i) := by
  rw [cx_star, ← cx_mul, ← cx_mul, conj_eq]

theorem A_simTri : SimTri fun i ↦ cx (A i) :=
  SimTriU.simTri ⟨cx U, cx_U_mem, fun i ↦ by
    rw [cx_conj_eq]; exact isUpperTriangular_cx (Tr_upper i)⟩

/-- The eigenvalues are `-1, -1/2` for `A₁` and `-6, -8` for `A₂`. -/
theorem mem_spec_A (i : Fin 2) (z : ℂ) : z ∈ spec (A i) ↔ ∃ a, (Tr i a a : ℂ) = z := by
  rw [mem_spec_iff cx_U_mem (by rw [cx_conj_eq]; exact isUpperTriangular_cx (Tr_upper i)),
    cx_conj_eq]
  rfl

theorem hilger_A (i : Fin 2) {m : ℝ} (hm : 0 ≤ m) :
    spec (A i) ⊆ hilgerCircle m ↔ ∀ a, Tr i a a * (2 + m * Tr i a a) < 0 := by
  constructor
  · intro h a
    rw [← g_ofReal]
    exact (mem_hilgerCircle_iff hm).mp (h ((mem_spec_A i _).mpr ⟨a, rfl⟩))
  · rintro h z hz
    obtain ⟨a, rfl⟩ := (mem_spec_A i z).mp hz
    rw [mem_hilgerCircle_iff hm, g_ofReal]; exact h a

/-- The sets of (5.1): `S₁ = {A₁}` and `S_{1/5} = {A₁, A₂}`. -/
theorem stable_sets (i : Fin 2) :
    (spec (A i) ⊆ hilgerCircle 1 ↔ i = 0) ∧ spec (A i) ⊆ hilgerCircle (1 / 5) := by
  rw [hilger_A i zero_le_one, hilger_A i (by norm_num)]
  fin_cases i
  · simp only [Tr, Fin.forall_fin_two]; norm_num
  · simp only [Tr, Fin.forall_fin_two]; norm_num

/-- **Example 5.4.** On a time scale with the graininesses `1` and `1/5`, each signal for which the
active matrix is Hilger at every point (that is, `A₁` is active where `μ = 1`) has the quadratic
Lyapunov function `xᵀ P x`, and the switched system is exponentially stable. -/
theorem stable {T : TimeScale} (hμ : ∀ t ∈ T, T.μ t = 1 ∨ T.μ t = 1 / 5) {i : ℝ → Fin 2}
    (hi : ∀ t ∈ T, T.μ t = 1 → i t = 0) :
    IsQLF T (signal A i) (fun _ ↦ P) ∧ GUES T (signal A i) := by
  refine gues_of_finite ((Set.toFinite {(1 : ℝ), 1 / 5}).subset ?_) P_posDef (A := A) ?_
  · rintro _ ⟨t, ht, rfl⟩; exact hμ t ht
  · rintro t ht _ rfl
    refine ⟨i t, rfl, ?_⟩
    rcases hμ t ht with h | h
    · rw [hi t ht h, h]; exact negDef_A.1
    · rw [h]
      have := negDef_A
      generalize i t = j
      fin_cases j
      exacts [this.2.1, this.2.2]

/-! ### `A₂` alone is not exponentially stable -/

/-- The steps: groups of five steps `1` and groups of five steps `1/5`. -/
noncomputable def step (k : ℕ) : ℝ := if k % 10 < 5 then 1 else 1 / 5

theorem step_ge (k : ℕ) : 1 / 5 ≤ step k := by unfold step; split_ifs <;> norm_num

/-- The time scale of the example. -/
noncomputable def Tex : TimeScale := grid step (1 / 5) (by norm_num) step_ge

/-- An eigenvector of `A₂` for the eigenvalue `-8`. -/
noncomputable def ev : Fin 2 → ℝ := star U *ᵥ ![0.09715, 1]

theorem A2_ev : A 1 *ᵥ ev = (-8 : ℝ) • ev := by
  have h : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp U_mem
  have h1 : Tr 1 *ᵥ ![0.09715, 1] = (-8 : ℝ) • ![0.09715, 1] := by
    ext i; fin_cases i <;> simp [Tr, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  rw [ev, A, Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    h1, Matrix.mulVec_smul]

/-- `A₂` is not exponentially stable on this time scale. The factor over ten steps for the
eigenvalue `-8` is `(-7)⁵ (-3/5)⁵ = 4.2⁵`. -/
theorem A2_not_stable : ¬ GUES Tex fun _ ↦ {A 1} := by
  intro hG
  let c : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 - 8 * step j)
  have hx : IsSol Tex (fun _ ↦ {A 1}) fun t ↦ (fun k ↦ c k • ev) (idx step t) :=
    isSol_grid (u := fun k ↦ c k • ev) (B := fun _ ↦ A 1) (fun _ ↦ rfl) fun k ↦ by
      rw [Matrix.mulVec_smul, A2_ev]
      simp only [c, Finset.prod_range_succ, smul_smul, ← add_smul]
      congr 1; ring
  have h1 := hG.tendsto hx
  simp only [idx_pt (show (0 : ℝ) < 1 / 5 by norm_num) step_ge] at h1
  have hc : ∀ j, c (10 * j) = (4.2 ^ 5) ^ j := by
    intro j
    induction j with
    | zero => simp [c]
    | succ j ih =>
      have hs : ∀ l < 10, step (10 * j + l) = if l < 5 then 1 else 1 / 5 := fun l hl ↦ by
        have : (10 * j + l) % 10 = l := by omega
        simp [step, this]
      have : c (10 * (j + 1)) = c (10 * j) * ∏ l ∈ Finset.range 10, (1 - 8 * step (10 * j + l)) :=
        by rw [Nat.mul_succ]; exact Finset.prod_range_add _ _ _
      rw [this, ih, pow_succ, Finset.prod_congr rfl fun l hl ↦ by
        rw [hs l (Finset.mem_range.mp hl)]]
      congr 1
      simp [Finset.prod_range_succ]; norm_num
  have h2 := h1.comp (Filter.tendsto_id.const_mul_atTop' (show 0 < 10 by norm_num))
  have hev : 0 < eu ev := by
    have h : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp U_mem
    have hne : ev ≠ 0 := fun h0 ↦ by
      have : U *ᵥ ev = ![0.09715, 1] := by rw [ev, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this
      exact zero_ne_one (congrFun this 1)
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) ?_)
    exact fun h0 ↦ hne (dotProduct_self_eq_zero.mp h0.symm)
  have h3 : eu ev ≤ 0 := ge_of_tendsto' h2 fun j ↦ by
    simp only [Function.comp, id]
    rw [hc]
    have h1 : (1 : ℝ) ≤ (4.2 ^ 5) ^ j := one_le_pow₀ (by norm_num)
    have h2 : eu (((4.2 ^ 5) ^ j : ℝ) • ev) = (4.2 ^ 5) ^ j * eu ev := by
      rw [eu, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by positivity), eu]
    rw [h2]
    nlinarith
  linarith

end SwitchedTri.Example54
