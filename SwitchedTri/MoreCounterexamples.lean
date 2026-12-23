/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Region

/-!
# Three more hypotheses that are needed

* `counterexample_sylvester`: Sylvester's criterion for a matrix that is not Hermitian.
* `counterexample_backward`: the estimates of Definitions 2.7 and 3.2 without `t ≥ t₀`.
* `counterexample_2_9_uniform`: part (2) of the quoted Theorem 2.9, with the hypothesis
  `spec A ⊆ S_ℂ(T)` added, when one constant `γ` is required for all `t₀` as in Definition 2.7.
  The correct form is `theorem_2_9_2`.
-/

@[expose] public section
open Matrix TimeScale Filter Topology

namespace SwitchedTri

variable {n : ℕ} {s : ℕ → ℝ} {d : ℝ} {hd : 0 < d} {hs : ∀ k, d ≤ s k}

/-- **Theorem 4.2 needs a Hermitian matrix.** The leading principal minors of `[[1, -3], [0, 1]]`
are positive, and the quadratic form takes a negative value. -/
theorem counterexample_sylvester :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -3; 0, 1]
    (∀ k (hk : k ≤ 2), 0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det) ∧
      ∃ x, quad M x < 0 := by
  intro M
  refine ⟨fun k hk ↦ ?_, fun _ ↦ 1, ?_⟩
  · interval_cases k
    · simp
    · simp [M]
    · simp [M, det_fin_two]
  · norm_num [quad, M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-! ### The estimate backward in time -/

/-- The matrix `diag(-1/2, -3/4)`. -/
noncomputable def twoRates : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1 / 2, -3 / 4]

/-- **Definitions 2.7 and 3.2 need `t ≥ t₀`.** On a time scale with graininess `1` the system with
matrix `diag(-1/2, -3/4)` is exponentially stable. No `γ` and `l` give the estimate for all
`t, t₀ ∈ T`. -/
theorem counterexample_backward : ∃ T : TimeScale, (∀ t ∈ T, T.μ t = 1) ∧
    GUES T (fun _ ↦ {twoRates}) ∧
      ¬ ∃ γ > 0, ∃ l > 0, T.IsPosRegressive (fun _ ↦ -l) ∧ ∀ x, IsSol T (fun _ ↦ {twoRates}) x →
        ∀ t₀ ∈ T, ∀ t ∈ T, eu (x t) ≤ eu (x t₀) * γ * T.deltaExpReal (fun _ ↦ -l) t t₀ := by
  let s : ℕ → ℝ := fun _ ↦ 1
  have hs : ∀ k, (1 : ℝ) ≤ s k := fun _ ↦ le_rfl
  have hμ : ∀ t ∈ grid s 1 one_pos hs, (grid s 1 one_pos hs).μ t = 1 := by
    rintro _ ⟨k, rfl⟩; rw [mu_pt]
  have hup : twoRates.IsUpperTriangular := fun i j h ↦ diagonal_apply_ne _ (ne_of_gt h)
  refine ⟨grid s 1 one_pos hs, hμ, ?_, ?_⟩
  · obtain ⟨p, -, -, -, -, h⟩ := theorem_4_3 (T := grid s 1 one_pos hs) (A := twoRates)
      (U := 1) (one_mem _) (by rw [conj_one]; exact isUpperTriangular_cx hup)
      (fun t ht ↦ (hμ t ht).le) ((hilger_upper hup zero_le_one).mpr fun i ↦ by
        fin_cases i <;> norm_num [twoRates])
    exact h
  · rintro ⟨γ, hγ, l, hl, hpr, h⟩
    set q := 1 - l
    have hq : 0 < q := by
      have := hpr.one_add_mu_mul_pos (pt_mem (hd := one_pos) (hs := hs) 0)
      rw [mu_pt] at this; simp only [s] at this; linarith
    have hE : ∀ k j, (grid s 1 one_pos hs).deltaExpReal (fun _ ↦ -l) (pt s k) (pt s j) =
        q ^ k * (grid s 1 one_pos hs).deltaExpReal (fun _ ↦ -l) (pt s 0) (pt s j) := by
      intro k j
      induction k with
      | zero => rw [pow_zero, one_mul]
      | succ k ih =>
        rw [← sigma_pt (hd := one_pos) (hs := hs), TimeScale.deltaExpReal_sigma _
          hpr.isRegressive (pt_mem k) (pt_mem j), mu_pt, ih]
        simp only [s, q]; ring
    have hsol : ∀ i : Fin 2, IsSol (grid s 1 one_pos hs) (fun _ ↦ {twoRates})
        fun t ↦ (fun k ↦ (![1 / 2, 1 / 4] i : ℝ) ^ k • (Pi.single i 1 : Fin 2 → ℝ)) (idx s t) :=
      fun i ↦ isSol_grid (u := fun k ↦ (![1 / 2, 1 / 4] i : ℝ) ^ k • Pi.single i 1)
        (B := fun _ ↦ twoRates) (fun _ ↦ rfl) fun k ↦ by
          ext j
          fin_cases i <;> fin_cases j <;>
            simp [twoRates, s, Matrix.mulVec_diagonal, pow_succ] <;> ring
    have heu : ∀ (i : Fin 2) (c : ℝ), 0 ≤ c → eu (c • (Pi.single i 1 : Fin 2 → ℝ)) = c :=
      fun i c hc ↦ by
        rw [eu, smul_dotProduct, dotProduct_smul]
        simp [Real.sqrt_mul_self hc]
    have h1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ γ * q ^ k := fun k ↦ by
      have := h _ (hsol 0) _ (pt_mem 0) _ (pt_mem k)
      simp only [idx_pt one_pos hs, hE k 0, TimeScale.deltaExpReal_self] at this
      rw [heu _ _ (by simp), heu _ _ (by simp)] at this
      simpa using this
    have h2 : ∀ k : ℕ, q ^ k ≤ (1 / 4 : ℝ) ^ k * γ := fun k ↦ by
      have := h _ (hsol 1) _ (pt_mem k) _ (pt_mem 0)
      have h3 := hE k k
      rw [TimeScale.deltaExpReal_self] at h3
      simp only [idx_pt one_pos hs] at this
      rw [heu _ _ (by simp), heu _ _ (by simp)] at this
      norm_num only [Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_zero] at this
      have h4 := mul_le_mul_of_nonneg_left this (pow_pos hq k).le
      calc q ^ k = q ^ k * 1 := (mul_one _).symm
        _ ≤ _ := h4
        _ = (1 / 4 : ℝ) ^ k * γ * (q ^ k * (grid s 1 one_pos hs).deltaExpReal (fun _ ↦ -l)
            (pt s 0) (pt s k)) := by ring
        _ = _ := by rw [← h3, mul_one]
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (γ * γ) (show (1 : ℝ) < 2 by norm_num)
    have h3 : (1 / 2 : ℝ) ^ k ≤ γ * ((1 / 4) ^ k * γ) :=
      (h1 k).trans (mul_le_mul_of_nonneg_left (h2 k) hγ.le)
    have h4 : (1 / 2 : ℝ) ^ k = 2 ^ k * (1 / 4) ^ k := by rw [← mul_pow]; norm_num
    rw [h4] at h3
    have h5 : (0 : ℝ) < (1 / 4) ^ k := by positivity
    nlinarith [mul_lt_mul_of_pos_right hk h5]

/-! ### Theorem 2.9 (2) with a uniform constant -/

/-- Step `k` is large if it is one of the first `n` steps after step `4ⁿ`. -/
def Large (k : ℕ) : Prop := 0 < k ∧ k < 4 ^ Nat.log 4 k + Nat.log 4 k

instance : DecidablePred Large := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The graininesses: `1` for the large steps and `1/4` for the others. -/
noncomputable def bstep (k : ℕ) : ℝ := if Large k then 1 else 1 / 4

theorem bstep_ge (k : ℕ) : 1 / 4 ≤ bstep k := by unfold bstep; split_ifs <;> norm_num

theorem bstep_le (k : ℕ) : bstep k ≤ 1 := by unfold bstep; split_ifs <;> norm_num

/-- The time scale of the counterexample. -/
noncomputable def Tblock : TimeScale := grid bstep (1 / 4) (by norm_num) bstep_ge

/-- The number of large steps before step `k`. -/
def cnt (k : ℕ) : ℕ := ((Finset.range k).filter Large).card

theorem cnt_succ (k : ℕ) : cnt (k + 1) = cnt k + if Large k then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cnt_bound (k : ℕ) (hk : 1 ≤ k) :
    2 * cnt k ≤ Nat.log 4 k * (Nat.log 4 k - 1) + 2 * min (k - 4 ^ Nat.log 4 k) (Nat.log 4 k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 4 ^ Nat.log 4 k ≤ k := Nat.pow_log_le_self 4 (by omega)
    have h2 : k < 4 ^ (Nat.log 4 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have hc : cnt (k + 1) = cnt k + 1 ∧ k < 4 ^ Nat.log 4 k + Nat.log 4 k ∨
        cnt (k + 1) = cnt k ∧ 4 ^ Nat.log 4 k + Nat.log 4 k ≤ k := by
      rw [cnt_succ]
      by_cases h : Large k
      · exact Or.inl ⟨by simp [h], h.2⟩
      · exact Or.inr ⟨by simp [h], not_lt.mp fun h' ↦ h ⟨hk, h'⟩⟩
    by_cases h : k + 1 = 4 ^ (Nat.log 4 k + 1)
    · have h3 : Nat.log 4 (k + 1) = Nat.log 4 k + 1 := by
        rw [h, Nat.log_pow (by norm_num)]
      rw [h3]
      generalize hn : Nat.log 4 k = n at *
      have h4 : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
      have h5 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
      have h6 : cnt (k + 1) = cnt k := by omega
      have h7 : n * (n - 1) + 2 * n = (n + 1) * (n + 1 - 1) := by
        rcases n with _ | n
        · rfl
        · simp only [Nat.add_sub_cancel]; ring
      have h8 : min (k - 4 ^ n) n ≤ n := min_le_right _ _
      omega
    · have h3 : Nat.log 4 (k + 1) = Nat.log 4 k :=
        Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
      rw [h3]
      generalize Nat.log 4 k = n at *
      omega

/-- At most a quarter of the first `k` steps are large. -/
theorem four_cnt_le (k : ℕ) : 4 * cnt k ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  have h := cnt_bound k hk
  have h1 : 4 ^ Nat.log 4 k ≤ k := Nat.pow_log_le_self 4 (by omega)
  generalize Nat.log 4 k = n at *
  have h2 : ∀ n : ℕ, 2 * (n * (n - 1) + 2 * n) ≤ 4 ^ n := by
    intro n
    rcases n with _ | n
    · decide
    · simp only [Nat.add_sub_cancel]
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; nlinarith
  have h3 := h2 n
  have h4 : min (k - 4 ^ n) n ≤ n := min_le_right _ _
  omega

/-- Every function is rd-continuous on a grid. -/
theorem isRdContinuous_grid {α : Type*} [TopologicalSpace α] [Nonempty α] (f : ℝ → α) :
    (grid s d hd hs).IsRdContinuous f := by
  refine ⟨fun t ht _ ↦ continuousWithinAt_grid f ht, fun t hld ↦ ⟨f t, ?_⟩⟩
  exact (continuousWithinAt_grid f hld.1).mono_left (nhdsWithin_mono _ Set.inter_subset_left)

/-- The delta integral on a grid. -/
theorem integral_grid (f : ℝ → ℝ) (k : ℕ) :
    (grid s d hd hs).deltaIntegral f (pt s 0) (pt s k) =
      ∑ i ∈ Finset.range k, s i * f (pt s i) := by
  induction k with
  | zero => rw [TimeScale.deltaIntegral_self, Finset.sum_range_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← TimeScale.deltaIntegral_add_adjacent _
      (isRdContinuous_grid f) (pt_mem 0) (pt_mem k) (pt_mem (k + 1))]
    congr 1
    rw [← sigma_pt (hd := hd) (hs := hs), TimeScale.deltaIntegral_sigma _ _ (pt_mem k), mu_pt,
      smul_eq_mul]

theorem log_sum (k : ℕ) : ∑ i ∈ Finset.range k, Real.log |1 + bstep i * -5| =
    Real.log 4 * (2 * cnt k - k) := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, cnt_succ]
    unfold bstep
    split_ifs with h
    · rw [show |(1 : ℝ) + 1 * -5| = 4 by norm_num]; push_cast; ring
    · rw [show |(1 : ℝ) + 1 / 4 * -5| = 4⁻¹ by norm_num [abs_of_neg], Real.log_inv]
      push_cast; ring

/-- **Theorem 2.9 (2) needs a constant that depends on `t₀`.** For `A = [-5]` on `Tblock`, the
eigenvalue is uniformly regressive and lies in `S_ℂ(T)`, and the graininess is at most `1`. The
system is not exponentially stable in the sense of Definition 2.7, which has one `γ` for all
`t₀`. -/
theorem counterexample_2_9_uniform :
    (∀ t ∈ Tblock, Tblock.μ t ≤ 1) ∧ spec (scal (-5)) ⊆ SC Tblock ∧
    (∀ z ∈ spec (scal (-5)), UniformlyRegressive Tblock z) ∧
    ¬ GUES Tblock fun _ ↦ {scal (-5)} := by
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hmono : StrictMono (pt bstep) := strictMono_pt h14 bstep_ge
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hspec : ∀ z ∈ spec (scal (-5)), z = ((-5 : ℝ) : ℂ) := fun z hz ↦ by
    obtain ⟨i, rfl⟩ := (mem_spec_upper (scal_upper _)).mp hz
    fin_cases i; simp [scal]
  refine ⟨?_, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (mu_pt k).trans_le (bstep_le k)
  · rw [hspec z hz]
    rintro _ ⟨j, rfl⟩
    refine ⟨-(Real.log 4 / 4), by linarith, pt bstep (4 * j), ?_⟩
    rintro _ ⟨k, rfl⟩ hk
    have hk' : 4 * j < k := hmono.lt_iff_lt.mp hk
    set f : ℝ → ℝ := fun r ↦ growth (Tblock.μ r) ((-5 : ℝ) : ℂ)
    have hI : ∀ k, Tblock.deltaIntegral f (pt bstep 0) (pt bstep k) =
        Real.log 4 * (2 * cnt k - k) := fun k ↦ by
      rw [← log_sum]
      refine (integral_grid f k).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have h1 : Tblock.μ (pt bstep i) = bstep i := mu_pt i
      have h2 : bstep i ≠ 0 := (h14.trans_le (bstep_ge i)).ne'
      have h3 : ‖(1 : ℂ) + (bstep i : ℂ) * ((-5 : ℝ) : ℂ)‖ = |1 + bstep i * -5| := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_eq_abs]
      simp only [f, h1, growth, h2, ite_false, h3]
      field_simp
    have hadd := TimeScale.deltaIntegral_add_adjacent Tblock (f := f)
      (isRdContinuous_grid f) (pt_mem 0) (pt_mem j) (pt_mem k)
    rw [hI, hI] at hadd
    have hpt : pt bstep k - pt bstep j ≤ k := by
      have h1 : pt bstep k ≤ k := by
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range k) ↦ bstep_le i
        simpa [pt] using this
      have h2 : 0 ≤ pt bstep j := by rw [← pt_zero bstep]; exact hmono.monotone (Nat.zero_le j)
      linarith
    have hpos : 0 < pt bstep k - pt bstep j := sub_pos.mpr (hmono (by omega))
    have hc : (4 * cnt k : ℝ) ≤ k := by exact_mod_cast four_cnt_le k
    have hj : (4 * j : ℝ) ≤ k := by exact_mod_cast hk'.le
    have hj0 : (0 : ℝ) ≤ cnt j := Nat.cast_nonneg _
    rw [one_div, inv_mul_le_iff₀ hpos]
    have h3 : Tblock.deltaIntegral f (pt bstep j) (pt bstep k) ≤ Real.log 4 * (-(k / 4)) := by
      have : Tblock.deltaIntegral f (pt bstep j) (pt bstep k) =
          Real.log 4 * ((2 * cnt k - k) - (2 * cnt j - j)) := by linarith
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hlog.le
    nlinarith
  · rw [hspec z hz]
    refine ⟨1, one_pos, ?_⟩
    rintro _ ⟨k, rfl⟩ -
    have h1 : Tblock.μ (pt bstep k) = bstep k := mu_pt k
    rw [h1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    unfold bstep
    split_ifs <;> norm_num
  · rintro ⟨γ, hγ, l, hl, hpr, h⟩
    let c : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.range k, (1 + bstep i * -5)
    have hne : ∀ k, c k ≠ 0 := fun k ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      unfold bstep; split_ifs <;> norm_num
    have hx : IsSol Tblock (fun _ ↦ {scal (-5)})
        fun t ↦ (fun k (_ : Fin 1) ↦ c k) (idx bstep t) :=
      isSol_grid (u := fun k _ ↦ c k) (B := fun _ ↦ scal (-5)) (fun _ ↦ rfl) fun k ↦ by
        ext i; fin_cases i
        simp [scal, c, Finset.prod_range_succ, dotProduct]; ring
    have heu : ∀ a : ℝ, eu (fun _ : Fin 1 ↦ a) = |a| := fun a ↦ by
      simp [eu, dotProduct, Real.sqrt_mul_self_eq_abs]
    have hE : ∀ a m, Tblock.deltaExpReal (fun _ ↦ -l) (pt bstep (a + m)) (pt bstep a) ≤ 1 := by
      intro a m
      induction m with
      | zero => exact (TimeScale.deltaExpReal_self _ _ _).le
      | succ m ih =>
        have h1 : pt bstep (a + (m + 1)) = Tblock.σ (pt bstep (a + m)) := (sigma_pt _).symm
        have h2 : Tblock.μ (pt bstep (a + m)) = bstep (a + m) := mu_pt _
        have h3 := hpr.one_add_mu_mul_pos (pt_mem (a + m))
        rw [h1, TimeScale.deltaExpReal_sigma _ hpr.isRegressive (pt_mem _) (pt_mem _)]
        rw [h2] at h3 ⊢
        have h4 : 1 + bstep (a + m) * -l ≤ 1 := by nlinarith [bstep_ge (a + m)]
        exact (mul_le_mul h4 ih (TimeScale.deltaExpReal_pos _ hpr (pt_mem _) (pt_mem _)).le
          zero_le_one).trans_eq (one_mul 1)
    have hgrow : ∀ n, |c (4 ^ n + n)| = 4 ^ n * |c (4 ^ n)| := by
      intro n
      have h1 : ∀ m ≤ n, |c (4 ^ n + m)| = 4 ^ m * |c (4 ^ n)| := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have h2 : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
          have h3 : Nat.log 4 (4 ^ n + m) = n :=
            Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
          have h4 : bstep (4 ^ n + m) = 1 := by
            exact ite_eq_left ⟨by omega, by rw [h3]; omega⟩
          have h5 : c (4 ^ n + (m + 1)) = c (4 ^ n + m) * (1 + bstep (4 ^ n + m) * -5) :=
            Finset.prod_range_succ _ _
          rw [h5, h4, abs_mul, ih (by omega), pow_succ]
          norm_num; ring
      exact h1 n le_rfl
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt γ (show (1 : ℝ) < 4 by norm_num)
    have h1 := h _ hx _ (pt_mem (4 ^ n)) _ (pt_mem (4 ^ n + n))
      (hmono.monotone (Nat.le_add_right _ _))
    simp only [idx_pt h14 bstep_ge, heu, hgrow] at h1
    have h2 : 0 < |c (4 ^ n)| := abs_pos.mpr (hne _)
    have h3 := mul_le_mul_of_nonneg_left (hE (4 ^ n) n) (mul_pos h2 hγ).le
    have h4 : 4 ^ n * |c (4 ^ n)| ≤ γ * |c (4 ^ n)| := by linarith
    exact absurd (le_of_mul_le_mul_right h4 h2) (not_le.mpr hn)

end SwitchedTri
