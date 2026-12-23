/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Counterexamples
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The region of exponential stability (Definition 2.8, Theorem 2.9 (2))

The paper quotes Theorem 2.9 from Pötzsche, Siegmund and Wirth. `theorem_2_9_2` is a correct form
of part (2): the graininess is bounded, the eigenvalues of `A` are uniformly regressive and lie in
`S_ℂ(T)`, and the constant `γ` may depend on `t₀`. The rate `l` does not depend on `t₀`.

* `counterexample_2_9`: the inclusion `spec A ⊆ S_ℂ(T)` is needed.
* `counterexample_2_9_uniform` (in `MoreCounterexamples`): `γ` has to depend on `t₀`.
* `mu_le_of_posRegressive`: bounded graininess is needed, because an estimate with `e_{-l}`,
  `-l` positively regressive, only makes sense for bounded graininess.

For the proof, let `w` be a row vector with `w (A - z)ᵏ = 0`. The function `w x(t) / e_z(t, t₀)`
has the delta derivative `w (A - z) x(t) / ((1 + μ(t) z) e_z(t, t₀))`, so by induction on `k` it
grows at most like a power of `t - t₀`. Such vectors `w` span the space of row vectors.
-/

@[expose] public section
open Matrix TimeScale Filter Topology

namespace SwitchedTri

variable {n : ℕ} {T : TimeScale} {z : ℂ}

/-- The integrand of Definition 2.8 at a point of graininess `h`: the limit of `log |1 + s z| / s`
as `s ↘ h`, for regressive `z`. -/
noncomputable def growth (h : ℝ) (z : ℂ) : ℝ :=
  if h = 0 then z.re else Real.log ‖1 + (h : ℂ) * z‖ / h

/-- `growth` is the limit in Definition 2.8. -/
theorem tendsto_growth {h : ℝ} (hz : 1 + (h : ℂ) * z ≠ 0) :
    Tendsto (fun s : ℝ ↦ Real.log ‖1 + (s : ℂ) * z‖ / s) (𝓝[>] h) (𝓝 (growth h z)) := by
  unfold growth
  split_ifs with h0
  · subst h0
    have hg : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * z)) (z / 1) 0 := by
      simpa using hg.clog_real (by simp)
    have hre : HasDerivAt (fun s : ℝ ↦ Real.log ‖1 + (s : ℂ) * z‖) z.re 0 := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlog
      simpa [Function.comp_def, Complex.log_re] using this
    refine hre.tendsto_slope_zero_right.congr' (Eventually.of_forall fun s ↦ ?_)
    simp [div_eq_inv_mul]
  · have hc : ContinuousAt (fun s : ℝ ↦ Real.log ‖1 + (s : ℂ) * z‖ / s) h := by
      refine ContinuousAt.div ?_ continuousAt_id h0
      exact ContinuousAt.log (by fun_prop) (norm_ne_zero_iff.mpr hz)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Definition 2.8**, the set `S_ℂ(T)`: for each `t₀` the averages of the integrand over
`[t₀, t]` have a negative limit superior as `t → ∞`, that is, they are eventually below a negative
constant. -/
def SC (T : TimeScale) : Set ℂ :=
  {z | ∀ t₀ ∈ T, ∃ c < 0, ∃ R, ∀ t ∈ T, R < t →
    1 / (t - t₀) * T.deltaIntegral (fun r ↦ growth (T.μ r) z) t₀ t ≤ c}

/-- **Definition 2.3**, uniformly regressive: `-1/μ(t)` stays outside a ball around `z`. -/
def UniformlyRegressive (T : TimeScale) (z : ℂ) : Prop :=
  ∃ ε > 0, ∀ t ∈ T, 0 < T.μ t → ε ≤ ‖z - ((-1 / T.μ t : ℝ) : ℂ)‖

/-- Uniform regressivity bounds `|1 + μ(t) z|` from below. -/
theorem UniformlyRegressive.exists_le (h : UniformlyRegressive T z) :
    ∃ δ > 0, ∀ t ∈ T, δ ≤ ‖1 + (T.μ t : ℂ) * z‖ := by
  obtain ⟨ε, hε, h⟩ := h
  have hN : 0 < ‖z‖ + 1 := by positivity
  refine ⟨min (1 / 2) (ε * (1 / (2 * (‖z‖ + 1)))), by positivity, fun t ht ↦ ?_⟩
  have hμ : 0 ≤ T.μ t := T.mu_nonneg t
  rcases le_total (T.μ t) (1 / (2 * (‖z‖ + 1))) with h1 | h1
  · refine (min_le_left _ _).trans ?_
    have h2 : T.μ t * ‖z‖ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [norm_nonneg z]
    have h3 := norm_sub_norm_le (1 : ℂ) (-((T.μ t : ℂ) * z))
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ, sub_neg_eq_add,
      norm_one] at h3
    linarith
  · refine (min_le_right _ _).trans ?_
    have hpos : 0 < T.μ t := lt_of_lt_of_le (by positivity) h1
    have e : 1 + (T.μ t : ℂ) * z = (T.μ t : ℂ) * (z - ((-1 / T.μ t : ℝ) : ℂ)) := by
      have : (T.μ t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast; field_simp; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ, mul_comm (T.μ t)]
    exact mul_le_mul (h t ht hpos) h1 (by positivity) (norm_nonneg _)

theorem UniformlyRegressive.isRegressive (h : UniformlyRegressive T z) :
    T.IsRegressive (fun _ ↦ z) := by
  obtain ⟨δ, hδ, h⟩ := h.exists_le
  refine ⟨isRdContinuous_const T z, fun t ht h0 ↦ ?_⟩
  have := h t (T.kappa_subset ht)
  rw [Complex.real_smul] at h0
  rw [h0, norm_zero] at this
  linarith

/-- If `-l` is positively regressive for some `l > 0`, the graininess is bounded. -/
theorem mu_le_of_posRegressive {l : ℝ} (hl : 0 < l) (h : T.IsPosRegressive (fun _ ↦ -l)) :
    ∀ t ∈ T.kappa, T.μ t ≤ 1 / l := fun t ht ↦ by
  have := h.posRegressive t ht
  rw [le_div_iff₀ hl]; linarith

theorem growth_eq (h : ℝ) (z : ℂ) : growth h z = (cylinder h z).re := by
  by_cases hh : h = 0
  · simp [hh, growth]
  · rw [growth, ite_eq_right hh, cylinder_of_ne_zero hh, Complex.div_ofReal_re, Complex.log_re]

theorem isRdContinuous_growth (T : TimeScale) (z : ℂ) :
    T.IsRdContinuous fun r ↦ growth (T.μ r) z := by
  have h := T.isRdContinuous_cylinder (isRdContinuous_const T z)
  have e : (fun r ↦ growth (T.μ r) z) = fun r ↦ Complex.reCLM (cylinder (T.μ r) z) := by
    funext r; exact growth_eq _ _
  rw [e]
  refine ⟨fun t ht hr ↦ Complex.reCLM.continuous.continuousAt.comp_continuousWithinAt
    (h.1 t ht hr), fun t hld ↦ ?_⟩
  obtain ⟨a, ha⟩ := h.2 t hld
  exact ⟨Complex.reCLM a, (Complex.reCLM.continuous.tendsto a).comp ha⟩

/-- `|e_z(t, t₀)|` is the exponential of the integral in Definition 2.8. -/
theorem norm_deltaExp_const {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    ‖T.deltaExp (fun _ ↦ z) t t₀‖ =
      Real.exp (T.deltaIntegral (fun r ↦ growth (T.μ r) z) t₀ t) := by
  have hf := T.isRdContinuous_cylinder (isRdContinuous_const T z)
  have hre : (fun r ↦ growth (T.μ r) z) = fun r ↦ Complex.reCLM (cylinder (T.μ r) z) := by
    funext r; exact growth_eq _ _
  have key : ∀ a b : ℝ, a ∈ T → b ∈ T →
      ∫ r in Set.Ico a b, Complex.reCLM (cylinder (T.μ r) z) ∂T.deltaMeasure =
        Complex.reCLM (∫ r in Set.Ico a b, cylinder (T.μ r) z ∂T.deltaMeasure) :=
    fun a b ha hb ↦ Complex.reCLM.integral_comp_comm (hf.integrableOn_Ico ha hb)
  rw [deltaExp, Complex.norm_exp, hre]
  congr 1
  rcases le_or_gt t₀ t with h | h
  · rw [T.deltaIntegral_of_le _ h, T.deltaIntegral_of_le _ h, key _ _ ht₀ ht]; rfl
  · rw [T.deltaIntegral_of_gt _ h, T.deltaIntegral_of_gt _ h, key _ _ ht ht₀]; simp

/-- For `z ∈ S_ℂ(T)` the function `e_z(·, t₀)` decays exponentially, with a rate that does not
depend on `t₀`. -/
theorem exists_decay (hz : z ∈ SC T) (hr : UniformlyRegressive T z) :
    ∃ α > 0, ∀ t₀ ∈ T, ∃ K ≥ 0, ∀ t ∈ T, t₀ ≤ t →
      ‖T.deltaExp (fun _ ↦ z) t t₀‖ ≤ K * Real.exp (-α * (t - t₀)) := by
  obtain ⟨a, ha⟩ := T.nonempty
  obtain ⟨c, hc, R, h⟩ := hz a ha
  refine ⟨-c, by linarith, fun t₀ ht₀ ↦ ?_⟩
  have hS : IsCompact ((T : Set ℝ) ∩ Set.Icc t₀ (max R a)) := isCompact_Icc.inter_left T.isClosed
  have hcont : ContinuousOn (fun t ↦ T.deltaExp (fun _ ↦ z) t t₀ * (Real.exp (-c * (t - t₀)) : ℝ))
      (T : Set ℝ) := (T.continuousOn_deltaExp hr.isRegressive ht₀).mul (by fun_prop)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hcont.mono Set.inter_subset_left)
  have hinv : ∀ t, Real.exp (-c * (t - t₀)) * Real.exp (- -c * (t - t₀)) = 1 := fun t ↦ by
    rw [← Real.exp_add]; simp
  set K := ‖T.deltaExp (fun _ ↦ z) a t₀‖ * Real.exp (c * (t₀ - a))
  have hK : 0 ≤ K := by positivity
  refine ⟨max M K, hK.trans (le_max_right _ _), fun t ht hle ↦ ?_⟩
  have he := Real.exp_pos (- -c * (t - t₀))
  rcases le_or_gt t (max R a) with h1 | h1
  · have h2 := hM t ⟨ht, hle, h1⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    calc ‖T.deltaExp (fun _ ↦ z) t t₀‖
        = ‖T.deltaExp (fun _ ↦ z) t t₀‖ * Real.exp (-c * (t - t₀)) *
          Real.exp (- -c * (t - t₀)) := by rw [mul_assoc, hinv, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) he.le
  · have h2 := h t ht ((le_max_left _ _).trans_lt h1)
    have h3 : 0 < t - a := sub_pos.mpr ((le_max_right _ _).trans_lt h1)
    rw [one_div, inv_mul_le_iff₀ h3] at h2
    rw [← T.deltaExp_mul_deltaExp (isRdContinuous_const T z) ht ha ht₀, norm_mul,
      norm_deltaExp_const ht ha, mul_comm]
    calc _ ≤ ‖T.deltaExp (fun _ ↦ z) a t₀‖ * Real.exp ((t - a) * c) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (norm_nonneg _)
      _ = K * Real.exp (- -c * (t - t₀)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) he.le

/-- A power times a decaying exponential decays exponentially. -/
theorem pow_mul_exp_le {α : ℝ} (hα : 0 < α) (m : ℕ) : ∃ C ≥ 0, ∀ r ≥ 0,
    (1 + r) ^ m * Real.exp (-α * r) ≤ C * Real.exp (-(α / 2) * r) := by
  refine ⟨m.factorial * Real.exp (α / 2) / (α / 2) ^ m, by positivity, fun r hr ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := α / 2 * (1 + r)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have h1 : (1 + r) ^ m ≤ m.factorial * Real.exp (α / 2) / (α / 2) ^ m * Real.exp (α / 2 * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = (α / 2) ^ m * (1 + r) ^ m := mul_comm _ _
      _ ≤ _ := h
      _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The row vector `w` applied to a real vector. -/
noncomputable def row (w : Fin n → ℂ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ w ⬝ᵥ fun i ↦ (x i : ℂ)
      map_add' := fun x y ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }

theorem row_apply (w : Fin n → ℂ) (x : Fin n → ℝ) : row w x = w ⬝ᵥ fun i ↦ (x i : ℂ) := rfl

theorem norm_row_le (w : Fin n → ℂ) (x : Fin n → ℝ) : ‖row w x‖ ≤ (∑ i, ‖w i‖) * eu x := by
  rw [row_apply, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (abs_le_eu x i) (norm_nonneg _)

theorem row_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) (x : Fin n → ℝ) :
    row w (A *ᵥ x) = z * row w x + row (w ᵥ* (cx A - z • 1)) x := by
  have e : (fun i ↦ ((A *ᵥ x) i : ℂ)) = cx A *ᵥ fun i ↦ (x i : ℂ) := by
    ext i; simp [Matrix.mulVec, dotProduct, cx]
  simp only [row_apply]
  rw [e, dotProduct_mulVec, vecMul_sub, vecMul_smul, vecMul_one, sub_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

/-- The estimate for a generalized left eigenvector. -/
theorem row_bound {A : Matrix (Fin n) (Fin n) ℝ} (hr : UniformlyRegressive T z) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) : ∀ (k : ℕ) (w : Fin n → ℂ), w ᵥ* (cx A - z • 1) ^ k = 0 →
      ∃ C ≥ 0, ∀ x, IsSol T (fun _ ↦ {A}) x → ∀ t ∈ T, t₀ ≤ t →
        ‖row w (x t)‖ ≤ C * eu (x t₀) * (1 + (t - t₀)) ^ k * ‖T.deltaExp (fun _ ↦ z) t t₀‖ := by
  intro k
  induction k with
  | zero =>
    intro w hw
    rw [pow_zero, vecMul_one] at hw
    exact ⟨0, le_rfl, fun x _ t _ _ ↦ by simp [hw, row_apply]⟩
  | succ k ih =>
    intro w hw
    rw [pow_succ', ← vecMul_vecMul] at hw
    obtain ⟨C, hC, h⟩ := ih _ hw
    obtain ⟨δ, hδ, hδ'⟩ := hr.exists_le
    set E := fun t ↦ T.deltaExp (fun _ ↦ z) t t₀
    have hE : ∀ t, E t ≠ 0 := fun t ↦ T.deltaExp_ne_zero _ _ _
    have hσ : ∀ t ∈ T, E (T.σ t) = (1 + (T.μ t : ℂ) * z) * E t := fun t ht ↦ by
      have := T.deltaExp_sigma hr.isRegressive ht ht₀
      rwa [Complex.real_smul] at this
    refine ⟨(∑ i, ‖w i‖) + C / δ, by positivity, fun x hx t ht hle ↦ ?_⟩
    have hb := h x hx
    obtain ⟨x', D, hD, hF⟩ := hx
    have heu : 0 ≤ eu (x t₀) := Real.sqrt_nonneg _
    have hz : T.HasPreDeltaDeriv (fun s ↦ row w (x s) / E s)
        (fun s ↦ row (w ᵥ* (cx A - z • 1)) (x s) / E (T.σ s)) D := by
      refine ⟨((row w).continuous.comp_continuousOn hD.continuousOn).div
        (T.continuousOn_deltaExp hr.isRegressive ht₀) fun s _ ↦ hE s, hD.subset_kappa,
        hD.countable_diff, hD.not_isRightScattered, fun s hs ↦ ?_⟩
      have hsT := T.kappa_subset (hD.subset_kappa hs)
      have h1 := ((hD.hasDeltaDerivAt s hs).clm_comp (row w)).div
        (T.hasDeltaDerivAt_deltaExp hr.isRegressive ht₀ hsT) hsT (hE s) (hE _)
      obtain ⟨B, hB, hxB⟩ := hF s hs
      rw [hxB, Set.mem_singleton_iff.mp hB, row_mulVec (z := z)] at h1
      convert h1 using 1
      have h2 := hE s
      have h3 := hE (T.σ s)
      change _ = ((z * row w (x s) + row (w ᵥ* (cx A - z • 1)) (x s)) * E s -
        row w (x s) * (z * E s)) / (E s * E (T.σ s))
      field_simp
      ring
    set r := t - t₀
    have hr0 : 0 ≤ r := sub_nonneg.mpr hle
    have h1 := hz.norm_sub_le_mul (M := C / δ * eu (x t₀) * (1 + r) ^ k) ht₀ ht hle
      fun s hs h0 hst ↦ by
        have hsT := T.kappa_subset (hD.subset_kappa hs)
        have hEs : 0 < ‖E s‖ := norm_pos_iff.mpr (hE s)
        have hd := hδ' s hsT
        rw [hσ s hsT, norm_div, norm_mul, div_le_iff₀ (mul_pos (hδ.trans_le hd) hEs)]
        have hp : (1 + (s - t₀)) ^ k ≤ (1 + r) ^ k :=
          pow_le_pow_left₀ (by linarith) (by simp only [r]; linarith) _
        calc _ ≤ C * eu (x t₀) * (1 + (s - t₀)) ^ k * ‖E s‖ := hb s hsT h0
          _ ≤ C * eu (x t₀) * (1 + r) ^ k * ‖E s‖ := by gcongr
          _ = C / δ * eu (x t₀) * (1 + r) ^ k * (δ * ‖E s‖) := by field_simp
          _ ≤ _ := by gcongr
    have hE0 : E t₀ = 1 := T.deltaExp_self _ _
    rw [hE0, div_one] at h1
    have h2 : ‖row w (x t) / E t‖ ≤ ((∑ i, ‖w i‖) + C / δ) * eu (x t₀) * (1 + r) ^ (k + 1) := by
      have h3 := norm_le_norm_add_norm_sub' (row w (x t) / E t) (row w (x t₀))
      have h4 := norm_row_le w (x t₀)
      have h5 : 1 ≤ (1 + r) ^ (k + 1) := one_le_pow₀ (by linarith)
      have h6 : (1 + r) ^ k * r ≤ (1 + r) ^ (k + 1) := by
        rw [pow_succ]; gcongr; linarith
      have h7 : 0 ≤ ∑ i, ‖w i‖ := by positivity
      calc _ ≤ (∑ i, ‖w i‖) * eu (x t₀) * 1 + C / δ * eu (x t₀) * ((1 + r) ^ k * r) := by
            linarith
        _ ≤ (∑ i, ‖w i‖) * eu (x t₀) * (1 + r) ^ (k + 1) +
            C / δ * eu (x t₀) * (1 + r) ^ (k + 1) := by gcongr
        _ = _ := by ring
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hE t))] at h2
    exact h2

/-- Every row vector gives an exponentially decaying function along the solutions. -/
theorem row_decay {A : Matrix (Fin n) (Fin n) ℝ} (hA : spec A ⊆ SC T)
    (hr : ∀ z ∈ spec A, UniformlyRegressive T z) (w : Fin n → ℂ) :
    ∃ β > 0, ∀ t₀ ∈ T, ∃ C ≥ 0, ∀ x, IsSol T (fun _ ↦ {A}) x → ∀ t ∈ T, t₀ ≤ t →
      ‖row w (x t)‖ ≤ C * eu (x t₀) * Real.exp (-β * (t - t₀)) := by
  have htop := Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' (cx A)ᵀ)
  refine Submodule.iSup_induction _ (motive := fun w ↦ ∃ β > 0, ∀ t₀ ∈ T, ∃ C ≥ 0, ∀ x,
    IsSol T (fun _ ↦ {A}) x → ∀ t ∈ T, t₀ ≤ t →
      ‖row w (x t)‖ ≤ C * eu (x t₀) * Real.exp (-β * (t - t₀)))
    (htop ▸ Submodule.mem_top : w ∈ _) ?_ ?_ ?_
  · intro z w hw
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hw
    have hk' : w ᵥ* (cx A - z • 1) ^ k = 0 := by
      have e : Matrix.toLin' (cx A)ᵀ - z • 1 = Matrix.toLin' ((cx A - z • 1)ᵀ) := by
        rw [transpose_sub, transpose_smul, transpose_one, map_sub, map_smul, Matrix.toLin'_one]
        rfl
      rw [e, ← Matrix.toLin'_pow, Matrix.toLin'_apply, ← transpose_pow, mulVec_transpose] at hk
      exact hk
    by_cases hz : z ∈ spec A
    · obtain ⟨α, hα, hd⟩ := exists_decay (hA hz) (hr z hz)
      refine ⟨α / 2, by positivity, fun t₀ ht₀ ↦ ?_⟩
      obtain ⟨K, hK, hd⟩ := hd t₀ ht₀
      obtain ⟨C, hC, h⟩ := row_bound (hr z hz) ht₀ k w hk'
      obtain ⟨C', hC', h'⟩ := pow_mul_exp_le hα k
      refine ⟨C * K * C', by positivity, fun x hx t ht hle ↦ (h x hx t ht hle).trans ?_⟩
      have heu : 0 ≤ eu (x t₀) := Real.sqrt_nonneg _
      have hs : 0 ≤ t - t₀ := sub_nonneg.mpr hle
      calc _ ≤ C * eu (x t₀) * (1 + (t - t₀)) ^ k * (K * Real.exp (-α * (t - t₀))) := by
            gcongr; exact hd t ht hle
        _ = C * K * eu (x t₀) * ((1 + (t - t₀)) ^ k * Real.exp (-α * (t - t₀))) := by ring
        _ ≤ C * K * eu (x t₀) * (C' * Real.exp (-(α / 2) * (t - t₀))) := by
            exact mul_le_mul_of_nonneg_left (h' _ hs) (by positivity)
        _ = _ := by ring
    · have hu : IsUnit (cx A - z • 1) := by
        have := spectrum.notMem_iff.mp hz
        rw [Algebra.algebraMap_eq_smul_one] at this
        simpa using this.neg
      have hw0 : w = 0 := by
        obtain ⟨u, hu⟩ := hu.pow k
        have h1 : w ᵥ* ((u : Matrix (Fin n) (Fin n) ℂ) *
            ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) =
            0 := by rw [← vecMul_vecMul, hu, hk', zero_vecMul]
        simpa using h1
      exact ⟨1, one_pos, fun t₀ _ ↦ ⟨0, le_rfl, fun x _ t _ _ ↦ by simp [hw0, row_apply]⟩⟩
  · exact ⟨1, one_pos, fun t₀ _ ↦ ⟨0, le_rfl, fun x _ t _ _ ↦ by simp [row_apply]⟩⟩
  · rintro v w ⟨β, hβ, hv⟩ ⟨β', hβ', hw⟩
    refine ⟨min β β', by positivity, fun t₀ ht₀ ↦ ?_⟩
    obtain ⟨C, hC, hv⟩ := hv t₀ ht₀
    obtain ⟨C', hC', hw⟩ := hw t₀ ht₀
    refine ⟨C + C', by positivity, fun x hx t ht hle ↦ ?_⟩
    have heu : 0 ≤ eu (x t₀) := Real.sqrt_nonneg _
    have hs : 0 ≤ t - t₀ := sub_nonneg.mpr hle
    have e : row (v + w) (x t) = row v (x t) + row w (x t) := by simp [row_apply]
    have h1 : Real.exp (-β * (t - t₀)) ≤ Real.exp (-min β β' * (t - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hs)
    have h2 : Real.exp (-β' * (t - t₀)) ≤ Real.exp (-min β β' * (t - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hs)
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * eu (x t₀) * Real.exp (-β * (t - t₀)) +
          C' * eu (x t₀) * Real.exp (-β' * (t - t₀)) := add_le_add (hv x hx t ht hle)
            (hw x hx t ht hle)
      _ ≤ C * eu (x t₀) * Real.exp (-min β β' * (t - t₀)) +
          C' * eu (x t₀) * Real.exp (-min β β' * (t - t₀)) := by gcongr
      _ = _ := by ring

/-- For bounded graininess an exponential bound is a bound by `e_{-l}`. -/
theorem exp_le_deltaExpReal {H α : ℝ} (hH : ∀ t ∈ T, T.μ t ≤ H) (hα : 0 < α) :
    ∃ l > 0, T.IsPosRegressive (fun _ ↦ -l) ∧ ∀ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t →
      Real.exp (-α * (t - t₀)) ≤ T.deltaExpReal (fun _ ↦ -l) t t₀ := by
  obtain ⟨a, ha⟩ := T.nonempty
  have hH0 : 0 ≤ H := (T.mu_nonneg a).trans (hH a ha)
  have hd : 0 < 1 + α * H := by positivity
  set l := α / (1 + α * H)
  have hl : 0 < l := by positivity
  have hll : l * (1 + α * H) = α := by simp only [l]; field_simp
  -- `(1 - μ l) (1 + α μ) ≥ 1`
  have hkey : ∀ t ∈ T, 1 ≤ (1 + T.μ t * -l) * (1 + α * T.μ t) := fun t ht ↦ by
    have h1 := T.mu_nonneg t
    have h2 := mul_le_mul_of_nonneg_left (hH t ht) (mul_nonneg h1 (mul_pos hα hl).le)
    nlinarith
  have hpos : ∀ t ∈ T, 0 < 1 + T.μ t * -l := fun t ht ↦ by
    have h1 := T.mu_nonneg t
    have h2 := hkey t ht
    by_contra h3
    have : (1 + T.μ t * -l) * (1 + α * T.μ t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h3) (by positivity)
    linarith
  have hpr : T.IsPosRegressive (fun _ ↦ -l) :=
    ⟨isRdContinuous_const T _, fun t ht ↦ hpos t (T.kappa_subset ht)⟩
  refine ⟨l, hl, hpr, fun t₀ ht₀ t ht hle ↦ ?_⟩
  have hp := T.deltaExpReal_pos hpr ht ht₀
  have e : T.deltaExpReal (fun _ ↦ -l) t t₀ = ‖T.deltaExp (fun _ ↦ ((-l : ℝ) : ℂ)) t t₀‖ := by
    rw [← T.ofReal_deltaExpReal hpr.isRegressive ht ht₀, Complex.norm_real,
      Real.norm_of_nonneg hp.le]
  rw [e, norm_deltaExp_const ht ht₀]
  refine Real.exp_le_exp.mpr ?_
  have h1 := T.deltaIntegral_const ht₀ ht (-α)
  rw [smul_eq_mul, mul_comm] at h1
  rw [← h1]
  refine T.deltaIntegral_mono (isRdContinuous_const T _) (isRdContinuous_growth T _) ht₀ ht hle
    fun s hs ↦ ?_
  replace hs : s ∈ T := hs.1
  unfold growth
  have hs0 := T.mu_nonneg s
  split_ifs with h0
  · rw [Complex.ofReal_re, neg_le_neg_iff]
    exact div_le_self hα.le (by nlinarith)
  · have hμ : 0 < T.μ s := lt_of_le_of_ne hs0 (Ne.symm h0)
    have e2 : ‖1 + (T.μ s : ℂ) * ((-l : ℝ) : ℂ)‖ = 1 + T.μ s * -l := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (hpos s hs).le]
    rw [e2, le_div_iff₀ hμ, Real.le_log_iff_exp_le (hpos s hs), neg_mul, Real.exp_neg]
    refine (inv_anti₀ (by positivity) (Real.add_one_le_exp (α * T.μ s))).trans ?_
    rw [inv_le_iff_one_le_mul₀ (by positivity), add_comm (α * T.μ s)]
    exact hkey s hs

/-- **Theorem 2.9 (2), corrected.** Let the graininess of `T` be bounded, and let the eigenvalues
of `A` be uniformly regressive and lie in `S_ℂ(T)`. Then `x^Δ = A x` is exponentially stable, with a
constant `γ` that may depend on `t₀`. -/
theorem theorem_2_9_2 {H : ℝ} (hH : ∀ t ∈ T, T.μ t ≤ H) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : spec A ⊆ SC T) (hr : ∀ z ∈ spec A, UniformlyRegressive T z) :
    ∃ l > 0, T.IsPosRegressive (fun _ ↦ -l) ∧ ∀ t₀ ∈ T, ∃ γ > 0,
      ∀ x, IsSol T (fun _ ↦ {A}) x → ∀ t ∈ T, t₀ ≤ t →
        eu (x t) ≤ eu (x t₀) * γ * T.deltaExpReal (fun _ ↦ -l) t t₀ := by
  choose β hβ h using fun i : Fin n ↦ row_decay hA hr (Pi.single i 1)
  obtain ⟨α, hα, hαβ⟩ : ∃ α > 0, ∀ i, α ≤ β i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun i ↦ hn.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min β
      exact ⟨β i, hβ i, hi⟩
  obtain ⟨l, hl, hpr, hexp⟩ := exp_le_deltaExpReal hH hα
  refine ⟨l, hl, hpr, fun t₀ ht₀ ↦ ?_⟩
  choose C hC h using fun i ↦ h i t₀ ht₀
  have hCs : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ hC i
  refine ⟨(∑ i, C i) + 1, by positivity, fun x hx t ht hle ↦ ?_⟩
  have heu : 0 ≤ eu (x t₀) := Real.sqrt_nonneg _
  have hs : 0 ≤ t - t₀ := sub_nonneg.mpr hle
  have h1 : ∀ i, |x t i| ≤ C i * eu (x t₀) * Real.exp (-α * (t - t₀)) := fun i ↦ by
    have h2 := h i x hx t ht hle
    have e : row (Pi.single i 1) (x t) = (x t i : ℂ) := by simp [row_apply]
    rw [e, Complex.norm_real] at h2
    refine h2.trans ?_
    have := hC i
    gcongr
    exact hαβ i
  have h2 : eu (x t) ≤ ∑ i, |x t i| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [sq, Finset.sum_mul, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i ↦ |x t i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      (abs_nonneg _)
  calc eu (x t) ≤ _ := h2
    _ ≤ ∑ i, C i * eu (x t₀) * Real.exp (-α * (t - t₀)) := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = eu (x t₀) * (∑ i, C i) * Real.exp (-α * (t - t₀)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ ≤ eu (x t₀) * ((∑ i, C i) + 1) * T.deltaExpReal (fun _ ↦ -l) t t₀ := by
        gcongr
        · linarith
        · exact hexp t₀ ht₀ t ht hle

end SwitchedTri
