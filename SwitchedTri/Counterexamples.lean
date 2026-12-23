/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Constrained
public import Mathlib.Algebra.Order.Star.Real

/-!
# Counterexamples to printed statements

* `counterexample_4_3`: Theorems 4.3 and 4.9 when the graininess is bounded but does not attain
  its supremum.
* `counterexample_5_3`: Corollary 5.3 with the pointwise Hilger condition.
* `counterexample_4_11`: Corollary 4.11 without compactness of the family.
* `counterexample_5_2_complete`: the complete version of Theorem 5.2 for a compact family on a
  countable time scale.
* `counterexample_5_2_finite`: the same for three matrices.
* `counterexample_2_9`: part (2) of the quoted Theorem 2.9.
* `counterexample_proof_3_4`: a step in the printed proof of Lemma 3.4.
-/

@[expose] public section
open Matrix TimeScale Filter Topology

namespace SwitchedTri

variable {n : ℕ} {s : ℕ → ℝ} {d : ℝ} {hd : 0 < d} {hs : ∀ k, d ≤ s k}

/-! ### Tools -/

/-- On a grid, solutions of an exponentially stable system tend to zero. -/
theorem GUES.tendsto {F : ℝ → Set (Matrix (Fin n) (Fin n) ℝ)} (h : GUES (grid s d hd hs) F)
    {x : ℝ → Fin n → ℝ} (hx : IsSol (grid s d hd hs) F x) :
    Tendsto (fun k ↦ eu (x (pt s k))) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, l, hl, hpr, h⟩ := h
  have hpos : ∀ k, 0 < 1 - s k * l := fun k ↦ by
    have := hpr.one_add_mu_mul_pos (pt_mem (hd := hd) (hs := hs) k)
    rw [mu_pt] at this; linarith
  have h1 : 0 ≤ 1 - d * l := (hpos 0).le.trans (by nlinarith [hs 0])
  have hE : ∀ k, (grid s d hd hs).deltaExpReal (fun _ ↦ -l) (pt s k) (pt s 0) ≤
      (1 - d * l) ^ k := by
    intro k
    induction k with
    | zero => rw [TimeScale.deltaExpReal_self, pow_zero]
    | succ k ih =>
      rw [← sigma_pt (hd := hd) (hs := hs), TimeScale.deltaExpReal_sigma _ hpr.isRegressive
        (pt_mem k) (pt_mem 0), mu_pt, pow_succ, mul_comm]
      exact mul_le_mul ih (by nlinarith [hs k]) (by linarith [hpos k]) (by positivity)
  have h2 : Tendsto (fun k ↦ eu (x (pt s 0)) * γ * (1 - d * l) ^ k) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one h1 (by nlinarith [mul_pos hd hl])
    simpa using this.const_mul (eu (x (pt s 0)) * γ)
  refine squeeze_zero (fun k ↦ Real.sqrt_nonneg _) (fun k ↦ ?_) h2
  refine (h x hx _ (pt_mem 0) _ (pt_mem k)
    ((strictMono_pt hd hs).monotone (Nat.zero_le k))).trans ?_
  exact mul_le_mul_of_nonneg_left (hE k) (mul_nonneg (Real.sqrt_nonneg _) hγ.le)

/-- With a constant quadratic Lyapunov function all solutions are bounded. -/
theorem bounded_of_isQLF {F : ℝ → Set (Matrix (Fin n) (Fin n) ℝ)} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : IsQLF (grid s d hd hs) F fun _ ↦ P) {x : ℝ → Fin n → ℝ}
    (hx : IsSol (grid s d hd hs) F x) : ∃ R, ∀ k, eu (x (pt s k)) ≤ R := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_quad_bounds (h.1 _ (pt_mem 0))
  refine ⟨Real.sqrt (quad P (x (pt s 0)) / a), fun k ↦ Real.sqrt_le_sqrt ?_⟩
  rw [le_div_iff₀ ha, mul_comm]
  exact (hab _).1.trans (quad_antitone h hx (pt_mem 0) (pt_mem k)
    ((strictMono_pt hd hs).monotone (Nat.zero_le k)))

theorem conj_one (A : Matrix (Fin n) (Fin n) ℂ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) * A * star 1 = A := by simp

theorem isUpperTriangular_cx {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsUpperTriangular) :
    (cx A).IsUpperTriangular := fun i j h ↦ by simp [cx, hA h]

/-- The spectrum of an upper triangular matrix. -/
theorem mem_spec_upper {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsUpperTriangular) {z : ℂ} :
    z ∈ spec A ↔ ∃ i, (A i i : ℂ) = z := by
  rw [mem_spec_iff (one_mem _) (by rw [conj_one]; exact isUpperTriangular_cx hA), conj_one]
  rfl

theorem simTri_of_upper {ι : Type*} {A : ι → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsUpperTriangular) : SimTri fun i ↦ cx (A i) :=
  SimTriU.simTri ⟨1, one_mem _, fun i ↦ by rw [conj_one]; exact isUpperTriangular_cx (hA i)⟩

theorem g_ofReal (r m : ℝ) : g (r : ℂ) m = r * (2 + m * r) := by
  rw [g, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, sq_abs]; ring

theorem hilger_upper {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsUpperTriangular) {m : ℝ}
    (hm : 0 ≤ m) : spec A ⊆ hilgerCircle m ↔ ∀ i, A i i * (2 + m * A i i) < 0 := by
  constructor
  · intro h i
    rw [← g_ofReal]
    exact (mem_hilgerCircle_iff hm).mp (h ((mem_spec_upper hA).mpr ⟨i, rfl⟩))
  · rintro h z hz
    obtain ⟨i, rfl⟩ := (mem_spec_upper hA).mp hz
    rw [mem_hilgerCircle_iff hm, g_ofReal]; exact h i

/-- The matrix `[[a, b], [0, a]]`. -/
def jordan (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; 0, a]

theorem jordan_upper (a b : ℝ) : (jordan a b).IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [jordan]

theorem hilger_jordan {a b m : ℝ} (hm : 0 ≤ m) (h : a * (2 + m * a) < 0) :
    spec (jordan a b) ⊆ hilgerCircle m :=
  (hilger_upper (jordan_upper a b) hm).mpr fun i ↦ by fin_cases i <;> simpa [jordan] using h

/-! ### A recurrence with linear growth -/

/-- `1 / (k+2)²`. -/
noncomputable def dl (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2) ^ 2

theorem dl_pos (k : ℕ) : 0 < dl k := by unfold dl; positivity

theorem dl_le (k : ℕ) : dl k ≤ 1 / 4 := by
  unfold dl
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

/-- `∏_{j<k} (1 - 1/(j+2)²)` in closed form. -/
noncomputable def pr (k : ℕ) : ℝ := ((k : ℝ) + 2) / (2 * (k + 1))

theorem pr_succ (k : ℕ) : pr (k + 1) = (1 - dl k) * pr k := by
  unfold pr dl; push_cast; field_simp; ring

theorem half_le_pr (k : ℕ) : 1 / 2 ≤ pr k := by
  unfold pr
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

/-- The solution of `u_{k+1} = [[-a_k, b_k], [0, -a_k]] u_k`, `a_k = 1 - 1/(k+2)²`, `u_0 = e₂`. -/
noncomputable def sol (b : ℕ → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  ![(-1) ^ (k + 1) * (pr k * ∑ j ∈ Finset.range k, b j / (1 - dl j)), (-1) ^ k * pr k]

theorem sol_succ (b : ℕ → ℝ) (k : ℕ) :
    sol b (k + 1) = jordan (-(1 - dl k)) (b k) *ᵥ sol b k := by
  have h : 1 - dl k ≠ 0 := by linarith [dl_le k]
  ext i
  fin_cases i
  · simp [sol, jordan, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pr_succ,
      Finset.sum_range_succ, pow_succ]
    field_simp
    ring
  · simp [sol, jordan, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pr_succ, pow_succ]
    ring

theorem abs_le_eu (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ eu x := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i ↦ x i * x i) (fun i _ ↦ mul_self_nonneg _)
    (Finset.mem_univ i)

theorem sol_growth {b : ℕ → ℝ} (hb : ∀ k, 3 / 4 ≤ b k) (k : ℕ) : 3 / 8 * k ≤ eu (sol b k) := by
  have h1 : 3 / 4 * (k : ℝ) ≤ ∑ j ∈ Finset.range k, b j / (1 - dl j) := by
    have : ∑ _j ∈ Finset.range k, (3 / 4 : ℝ) ≤ ∑ j ∈ Finset.range k, b j / (1 - dl j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := dl_le j
      have h2 := dl_pos j
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hb j]
    simpa [mul_comm] using this
  refine le_trans ?_ (abs_le_eu _ 0)
  have h2 := half_le_pr k
  have h3 : (0 : ℝ) ≤ k := k.cast_nonneg
  simp only [sol, Matrix.cons_val_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  nlinarith

theorem sol_unbounded {b : ℕ → ℝ} (hb : ∀ k, 3 / 4 ≤ b k) (R : ℝ) : ∃ k, R < eu (sol b k) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (3 / 8))
  refine ⟨k, lt_of_lt_of_le ?_ (sol_growth hb k)⟩
  rw [div_lt_iff₀ (by norm_num)] at hk; linarith

/-- A system with an unbounded solution is not exponentially stable and has no constant quadratic
Lyapunov function. -/
theorem unstable_of_sol {F : ℝ → Set (Matrix (Fin 2) (Fin 2) ℝ)} {b : ℕ → ℝ}
    (hb : ∀ k, 3 / 4 ≤ b k) {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hB : ∀ k, B k ∈ F (pt s k))
    (h : ∀ k, 1 + s k • B k = jordan (-(1 - dl k)) (b k)) :
    ¬ GUES (grid s d hd hs) F ∧ ∀ P, ¬ IsQLF (grid s d hd hs) F fun _ ↦ P := by
  have hx : IsSol (grid s d hd hs) F fun t ↦ sol b (idx s t) :=
    isSol_grid hB fun k ↦ by
      rw [sol_succ, ← h, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  constructor
  · intro hG
    obtain ⟨R, hR⟩ := (hG.tendsto hx).bddAbove_range
    obtain ⟨k, hk⟩ := sol_unbounded hb R
    have := hR ⟨k, rfl⟩
    simp only [idx_pt hd hs] at this
    exact absurd this (not_le.mpr hk)
  · intro P hP
    obtain ⟨R, hR⟩ := bounded_of_isQLF hP hx
    obtain ⟨k, hk⟩ := sol_unbounded hb R
    have := hR k
    simp only [idx_pt hd hs] at this
    exact absurd this (not_le.mpr hk)

/-! ### The counterexamples -/

/-- **Theorems 4.3 and 4.9 need an attained maximum.** On a time scale with graininess below `1`
and supremum `1`, the matrix `[[-2, 1], [0, -2]]` is Hilger at every point. The system is not
exponentially stable, and no constant `P` gives a quadratic Lyapunov function. -/
theorem counterexample_4_3 : ∃ (T : TimeScale) (A : Matrix (Fin 2) (Fin 2) ℝ),
    A.IsUpperTriangular ∧ (∀ t ∈ T, T.μ t < 1) ∧ (∀ t ∈ T, spec A ⊆ hilgerCircle (T.μ t)) ∧
      ¬ GUES T (fun _ ↦ {A}) ∧ ∀ P, ¬ IsQLF T (fun _ ↦ {A}) fun _ ↦ P := by
  let s : ℕ → ℝ := fun k ↦ 1 - dl k / 2
  have hs : ∀ k, (3 / 4 : ℝ) ≤ s k := fun k ↦ by simp only [s]; linarith [dl_le k]
  have hs1 : ∀ t ∈ grid s (3 / 4) (by norm_num) hs, (grid s (3 / 4) (by norm_num) hs).μ t < 1 := by
    rintro _ ⟨k, rfl⟩
    rw [mu_pt]; simp only [s]; linarith [dl_pos k]
  refine ⟨grid s (3 / 4) (by norm_num) hs, jordan (-2) 1, jordan_upper _ _, hs1, fun t ht ↦ ?_,
    unstable_of_sol (b := s) (B := fun _ ↦ jordan (-2) 1) hs (fun _ ↦ rfl) fun k ↦ ?_⟩
  · exact hilger_jordan (TimeScale.mu_nonneg _ t) (by linarith [hs1 t ht])
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan, s] <;> ring

/-- The family of the counterexample to Corollary 5.3: `[[-2 + 1/(k+2)², 1], [0, -2 + 1/(k+2)²]]`
together with its limit. -/
noncomputable def fam : Option ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | none => jordan (-2) 1
  | some k => jordan (-2 + dl k) 1

theorem tendsto_dl : Tendsto dl atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact (h1.inv_tendsto_atTop).congr fun k ↦ by simp [dl]

theorem isCompact_fam : IsCompact (Set.range fam) := by
  have h1 : Tendsto (fun k ↦ fam (some k)) atTop (𝓝 (fam none)) := by
    have : Continuous fun a : ℝ ↦ jordan (-2 + a) 1 := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j
      exacts [by simpa [jordan] using by fun_prop, by simpa [jordan] using continuous_const,
        by simpa [jordan] using continuous_const, by simpa [jordan] using by fun_prop]
    have := (this.tendsto 0).comp tendsto_dl
    simpa [fam, Function.comp_def] using this
  have h2 := h1.isCompact_insert_range
  have : Set.range fam = insert (fam none) (Set.range fun k ↦ fam (some k)) := by
    ext B; constructor
    · rintro ⟨_ | k, rfl⟩
      · exact Set.mem_insert _ _
      · exact Or.inr ⟨k, rfl⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some k, rfl⟩
  rw [this]; exact h2

/-- **Corollary 5.3 needs a uniform bound.** For a compact upper triangular family on a time scale
with graininess `1`, the active matrix is Hilger at every point. The switched system is not
exponentially stable, and no constant `P` gives a quadratic Lyapunov function. -/
theorem counterexample_5_3 : ∃ (T : TimeScale) (i : ℝ → Option ℕ),
    (∀ t ∈ T, T.μ t = 1) ∧ (∀ j, (fam j).IsUpperTriangular) ∧ IsCompact (Set.range fam) ∧
      (∀ t ∈ T, spec (fam (i t)) ⊆ hilgerCircle (T.μ t)) ∧
      ¬ GUES T (signal fam i) ∧ ∀ P, ¬ IsQLF T (signal fam i) fun _ ↦ P := by
  let s : ℕ → ℝ := fun _ ↦ 1
  have hs : ∀ k, (1 : ℝ) ≤ s k := fun _ ↦ le_rfl
  have hμ : ∀ t ∈ grid s 1 one_pos hs, (grid s 1 one_pos hs).μ t = 1 := by
    rintro _ ⟨k, rfl⟩; rw [mu_pt]
  refine ⟨grid s 1 one_pos hs, fun t ↦ some (idx s t), hμ, ?_, isCompact_fam, fun t ht ↦ ?_,
    unstable_of_sol (b := fun _ ↦ 1) (B := fun k ↦ fam (some k)) (fun _ ↦ by norm_num)
      (fun k ↦ ?_) fun k ↦ ?_⟩
  · rintro (_ | k) <;> exact jordan_upper _ _
  · rw [hμ t ht]
    refine hilger_jordan zero_le_one ?_
    have h1 := dl_pos (idx s t)
    have h2 := dl_le (idx s t)
    nlinarith
  · simp [signal, idx_pt one_pos hs]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan, fam, s] <;> ring

/-- The `1 × 1` matrix `[a]`. -/
def scal (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := !![a]

theorem scal_upper (a : ℝ) : (scal a).IsUpperTriangular := by
  intro i j h; exact absurd h (by simp [Subsingleton.elim i j])

theorem hilger_scal {a m : ℝ} (hm : 0 ≤ m) :
    spec (scal a) ⊆ hilgerCircle m ↔ a * (2 + m * a) < 0 := by
  rw [hilger_upper (scal_upper a) hm]; simp [scal]

/-- **Corollary 4.11 needs compactness.** The scalars `-1/(k+2)²` commute, so they generate a
solvable Lie algebra. All of them are Hilger on a time scale with graininess `1`. The system under
arbitrary switching is not exponentially stable. -/
theorem counterexample_4_11 : ∃ T : TimeScale, (∀ t ∈ T, T.μ t = 1) ∧
    (∀ j k, scal (-dl j) * scal (-dl k) = scal (-dl k) * scal (-dl j)) ∧
    (∀ k, ∀ t ∈ T, spec (scal (-dl k)) ⊆ hilgerCircle (T.μ t)) ∧
      ¬ GUES T (arbitrary fun k ↦ scal (-dl k)) := by
  let s : ℕ → ℝ := fun _ ↦ 1
  have hs : ∀ k, (1 : ℝ) ≤ s k := fun _ ↦ le_rfl
  have hμ : ∀ t ∈ grid s 1 one_pos hs, (grid s 1 one_pos hs).μ t = 1 := by
    rintro _ ⟨k, rfl⟩; rw [mu_pt]
  refine ⟨grid s 1 one_pos hs, hμ, fun j k ↦ ?_, fun k t ht ↦ ?_, fun hG ↦ ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [scal, mul_comm]
  · rw [hμ t ht, hilger_scal zero_le_one]
    nlinarith [dl_pos k, dl_le k]
  · have hx : IsSol (grid s 1 one_pos hs) (arbitrary fun k ↦ scal (-dl k))
        fun t ↦ (fun k _ ↦ pr k) (idx s t) :=
      isSol_grid (u := fun k _ ↦ pr k) (B := fun k ↦ scal (-dl k)) (fun k ↦ ⟨k, rfl⟩) fun k ↦ by
        ext i; fin_cases i
        simp [scal, s, pr_succ, dotProduct]; ring
    have h1 := hG.tendsto hx
    simp only [idx_pt one_pos hs] at h1
    have h2 := ge_of_tendsto' h1 fun k ↦ (half_le_pr k).trans
      ((le_abs_self _).trans (abs_le_eu (fun _ : Fin 1 ↦ pr k) 0))
    norm_num at h2

/-- **The complete version of Theorem 5.2 fails for uncountable compact families.** The scalars
`-r`, `1 ≤ r ≤ 3/2`, are Hilger at every point of a time scale with graininess `1`. The time scale
is countable, so no switching signal takes all values. -/
theorem counterexample_5_2_complete : ∃ T : TimeScale, (∀ t ∈ T, T.μ t = 1) ∧
    SimTri (fun r : Set.Icc (1 : ℝ) (3 / 2) ↦ cx (scal (-r))) ∧
    IsCompact (Set.range fun r : Set.Icc (1 : ℝ) (3 / 2) ↦ scal (-r)) ∧
    CompletelyAdmissible T (fun r : Set.Icc (1 : ℝ) (3 / 2) ↦ scal (-r)) ∧
      ¬ ∃ i : ℝ → Set.Icc (1 : ℝ) (3 / 2), IsComplete T i := by
  let s : ℕ → ℝ := fun _ ↦ 1
  have hs : ∀ k, (1 : ℝ) ≤ s k := fun _ ↦ le_rfl
  have hμ : ∀ t ∈ grid s 1 one_pos hs, (grid s 1 one_pos hs).μ t = 1 := by
    rintro _ ⟨k, rfl⟩; rw [mu_pt]
  have hH : ∀ r : Set.Icc (1 : ℝ) (3 / 2), ∀ t ∈ grid s 1 one_pos hs,
      spec (scal (-r)) ⊆ hilgerCircle ((grid s 1 one_pos hs).μ t) := fun r t ht ↦ by
    rw [hμ t ht, hilger_scal zero_le_one]
    nlinarith [r.2.1, r.2.2]
  refine ⟨grid s 1 one_pos hs, hμ, simTri_of_upper fun r ↦ scal_upper _, ?_,
    ⟨⟨fun r z hz ↦ ?_, fun t ht ↦ ⟨⟨1, by norm_num⟩, hH _ t ht⟩⟩,
      fun r ↦ ⟨_, pt_mem 0, hH r _ (pt_mem 0)⟩⟩, ?_⟩
  · refine isCompact_range (continuous_matrix fun i j ↦ ?_)
    fin_cases i; fin_cases j
    simpa [scal] using continuous_subtype_val
  · obtain ⟨i, rfl⟩ := (mem_spec_upper (scal_upper _)).mp hz
    fin_cases i
    have := r.2.1
    simp [scal]; linarith
  · rintro ⟨i, hi⟩
    have h1 : (Set.range (pt s)).Countable := Set.countable_range _
    have h2 : (Set.univ : Set (Set.Icc (1 : ℝ) (3 / 2))).Countable :=
      (h1.image i).mono fun r _ ↦ hi r
    have h3 : (Set.Icc (1 : ℝ) (3 / 2)).Countable := by
      have := h2.image Subtype.val
      rwa [Set.image_univ, Subtype.range_coe] at this
    exact (Cardinal.Real.Icc_countable_iff.not.mpr (by norm_num)) h3

/-- The three scalars of the finite counterexample. -/
noncomputable def three : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := ![scal (-15), scal (-16), scal (-1)]

/-- **The complete version of Theorem 5.2 fails for three matrices.** The time scale is
`{0} ∪ {1/10, 11/10, 21/10, …}`. The scalars `-15` and `-16` are Hilger only at `t = 0`, so no
complete signal has the active matrix Hilger at every point, and no complete signal has a constant
quadratic Lyapunov function. -/
theorem counterexample_5_2_finite : ∃ T : TimeScale, (T.μ '' (T : Set ℝ)).Finite ∧
    SimTri (fun j ↦ cx (three j)) ∧ CompletelyAdmissible T three ∧
      ∀ i : ℝ → Fin 3, IsComplete T i →
        (¬ ∀ t ∈ T, spec (three (i t)) ⊆ hilgerCircle (T.μ t)) ∧
        ∀ P, ¬ IsQLF T (signal three i) fun _ ↦ P := by
  let s : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 10 else 1
  have hs : ∀ k, (1 / 10 : ℝ) ≤ s k := fun k ↦ by simp only [s]; split_ifs <;> norm_num
  have hd : (0 : ℝ) < 1 / 10 := by norm_num
  have hH : ∀ j k, spec (three j) ⊆ hilgerCircle ((grid s _ hd hs).μ (pt s k)) ↔
      j = 2 ∨ k = 0 := by
    intro j k
    rw [mu_pt]
    have h0 : 0 ≤ s k := hd.le.trans (hs k)
    by_cases hk : k = 0
    · have : s k = 1 / 10 := by simp [s, hk]
      rw [this] at h0 ⊢
      simp only [hk, or_true, iff_true]
      fin_cases j <;> simp only [three] <;> refine (hilger_scal h0).mpr ?_ <;> norm_num
    · have : s k = 1 := by simp [s, hk]
      rw [this] at h0 ⊢
      fin_cases j
      · refine (hilger_scal h0).trans ?_; norm_num [hk]
      · refine (hilger_scal h0).trans ?_; norm_num [hk]
      · refine (hilger_scal h0).trans ?_; norm_num
  have hup : ∀ j, (three j).IsUpperTriangular := fun j ↦ by
    fin_cases j <;> exact scal_upper _
  have hnot : ∀ i : ℝ → Fin 3, IsComplete (grid s _ hd hs) i →
      ¬ ∀ t ∈ grid s _ hd hs, spec (three (i t)) ⊆ hilgerCircle ((grid s _ hd hs).μ t) := by
    intro i hi h
    obtain ⟨_, ⟨k, rfl⟩, h0⟩ := hi 0
    obtain ⟨_, ⟨l, rfl⟩, h1⟩ := hi 1
    have hk := (hH _ _).mp (h _ (pt_mem k))
    have hl := (hH _ _).mp (h _ (pt_mem l))
    rw [h0] at hk; rw [h1] at hl
    have hk' : k = 0 := hk.resolve_left (by decide)
    have hl' : l = 0 := hl.resolve_left (by decide)
    rw [hk'] at h0; rw [hl', h0] at h1
    exact absurd h1 (by decide)
  refine ⟨grid s _ hd hs, ?_, simTri_of_upper hup, ⟨⟨fun j z hz ↦ ?_, ?_⟩, fun j ↦ ?_⟩,
    fun i hi ↦ ⟨hnot i hi, fun P hP ↦ hnot i hi ?_⟩⟩
  · refine (Set.toFinite {(1 / 10 : ℝ), 1}).subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [mu_pt]; simp only [s]; split_ifs <;> simp
  · obtain ⟨i, rfl⟩ := (mem_spec_upper (hup j)).mp hz
    fin_cases i; fin_cases j <;> simp [three, scal]
  · rintro _ ⟨k, rfl⟩; exact ⟨2, (hH 2 k).mpr (Or.inl rfl)⟩
  · exact ⟨_, pt_mem 0, (hH j 0).mpr (Or.inr rfl)⟩
  · -- a constant scalar Lyapunov function forces the Hilger condition
    intro t ht
    have hPp := hP.1 _ ht
    obtain ⟨-, P', hP', hneg⟩ := hP
    have hk : t ∈ (grid s _ hd hs).kappa := kappa_grid ▸ ht
    have h0 : P' t = 0 := by
      ext a b
      exact (hP' t hk a b).unique (hasDeltaDerivAt_const _ _ _) hk
    have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have h1 := hneg t hk _ rfl _ hne
    have h2 := (posDef_iff hPp.isHermitian).mp hPp _ hne
    rw [h0] at h1
    rw [hilger_upper (hup _) (TimeScale.mu_nonneg _ t)]
    intro a
    fin_cases a
    simp only [lyapMatrix, LTa, quad, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.conjTranspose_apply, Finset.univ_unique, Finset.sum_singleton,
      Matrix.zero_apply, mul_zero, zero_mul, add_zero, mul_one, one_mul, star_trivial,
      smul_eq_mul] at h1 h2
    by_contra hcon
    have := mul_nonneg h2.le (not_lt.mp hcon)
    change _ < (0 : ℝ) at h1
    simp only [Fin.default_eq_zero, Fin.zero_eta] at h1 h2 this
    nlinarith

/-- **Theorem 2.9 (2), as quoted.** The zero matrix is regressive, and its only eigenvalue `0` is
uniformly regressive (`1 + μ(t) · 0 = 1`). The system `x^Δ = 0` is not exponentially stable. -/
theorem counterexample_2_9 : ∃ T : TimeScale, (∀ t ∈ T, T.μ t = 1) ∧
    (∀ z ∈ spec (scal 0), ∀ t ∈ T, ‖1 + (T.μ t : ℂ) * z‖ = 1) ∧ ¬ GUES T fun _ ↦ {scal 0} := by
  let s : ℕ → ℝ := fun _ ↦ 1
  have hs : ∀ k, (1 : ℝ) ≤ s k := fun _ ↦ le_rfl
  refine ⟨grid s 1 one_pos hs, ?_, fun z hz t _ ↦ ?_, fun hG ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩; rw [mu_pt]
  · obtain ⟨i, rfl⟩ := (mem_spec_upper (scal_upper _)).mp hz
    fin_cases i; simp [scal]
  · have hx : IsSol (grid s 1 one_pos hs) (fun _ ↦ {scal 0})
        fun t ↦ (fun (_ : ℕ) (_ : Fin 1) ↦ (1 : ℝ)) (idx s t) :=
      isSol_grid (u := fun _ _ ↦ 1) (B := fun _ ↦ scal 0) (fun k ↦ rfl) fun k ↦ by
        ext i; fin_cases i; simp [scal, dotProduct]
    have h1 := ge_of_tendsto' (hG.tendsto hx) fun k ↦
      (le_abs_self _).trans (abs_le_eu (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
    norm_num at h1

/-- **A step in the printed proof of Lemma 3.4.** For `A = diag(-1, -10)`, `P = I` and
`μ = 3/20`, the matrix `L(A, P, μ)` is negative definite. The largest eigenvalue of `AᵀPA` is
`100`, and `AᵀP + PA + μ · 100 I` is not negative definite. -/
theorem counterexample_proof_3_4 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, -10]
    NegDef (LTa A 1 (3 / 20)) ∧ Aᴴ * 1 * A = diagonal ![1, 100] ∧
      ¬ NegDef (Aᴴ * 1 + 1 * A + (3 / 20 : ℝ) • (100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro A
  have h1 : Aᴴ * 1 * A = diagonal ![1, 100] := by
    simp only [A, Matrix.diagonal_conjTranspose, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num
  refine ⟨?_, h1, fun h ↦ ?_⟩
  · have : -LTa A 1 (3 / 20) = diagonal ![37 / 20, 5] := by
      rw [LTa, h1]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    rw [NegDef, this]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · have := h.diag_pos (i := 0)
    norm_num [A] at this

end SwitchedTri
