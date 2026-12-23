/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import SwitchedTri.Lyapunov

/-!
# Time scales with prescribed graininesses

For a sequence `s` of graininesses bounded below by `d > 0`, `grid s` is the time scale
`{0, s 0, s 0 + s 1, …}`. Theorem 5.7, Example 5.4 and the counterexamples live on such time
scales. A solution of a system on `grid s` is the same as a solution of a recurrence
(`isSol_grid`).
-/

@[expose] public section
open Matrix TimeScale Set Filter

namespace SwitchedTri

/-- The points `0, s 0, s 0 + s 1, …`. -/
def pt (s : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, s i

@[simp] theorem pt_zero (s : ℕ → ℝ) : pt s 0 = 0 := by simp [pt]

theorem pt_succ (s : ℕ → ℝ) (k : ℕ) : pt s (k + 1) = pt s k + s k := Finset.sum_range_succ _ _

variable {s : ℕ → ℝ} {d : ℝ}

theorem strictMono_pt (hd : 0 < d) (hs : ∀ k, d ≤ s k) : StrictMono (pt s) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [pt_succ]; linarith [hs k]

theorem dist_pt (hd : 0 < d) (hs : ∀ k, d ≤ s k) {j k : ℕ} (h : j < k) :
    pt s j + d ≤ pt s k := by
  have h1 := (strictMono_pt hd hs).monotone (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, pt_succ] at h1
  linarith [hs j]

theorem pairwise_range (hd : 0 < d) (hs : ∀ k, d ≤ s k) :
    (range (pt s)).Pairwise fun x y ↦ d ≤ dist x y := by
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
  rw [Real.dist_eq]
  rcases lt_trichotomy j k with h | rfl | h
  · have := dist_pt hd hs h; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · exact absurd rfl hne
  · have := dist_pt hd hs h; exact le_trans (by linarith) (le_abs_self _)

/-- The time scale `{0, s 0, s 0 + s 1, …}`. -/
def grid (s : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (hs : ∀ k, d ≤ s k) : TimeScale where
  carrier := range (pt s)
  isClosed' := Metric.isClosed_of_pairwise_le_dist hd (pairwise_range hd hs)
  nonempty' := range_nonempty _

variable {hd : 0 < d} {hs : ∀ k, d ≤ s k}

theorem mem_grid {t : ℝ} : t ∈ grid s d hd hs ↔ ∃ k, pt s k = t := Iff.rfl

theorem pt_mem (k : ℕ) : pt s k ∈ grid s d hd hs := ⟨k, rfl⟩

theorem sigma_pt (k : ℕ) : (grid s d hd hs).σ (pt s k) = pt s (k + 1) := by
  have hlt := strictMono_pt hd hs k.lt_succ_self
  refine le_antisymm ((grid s d hd hs).sigma_le_of_lt (pt_mem _) hlt) ?_
  rw [(grid s d hd hs).sigma_eq_sInf ⟨_, pt_mem (k + 1), hlt⟩]
  refine le_csInf ⟨_, pt_mem (k + 1), hlt⟩ ?_
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact (strictMono_pt hd hs).monotone ((strictMono_pt hd hs).lt_iff_lt.mp hj)

theorem mu_pt (k : ℕ) : (grid s d hd hs).μ (pt s k) = s k := by
  rw [TimeScale.μ, sigma_pt, pt_succ]; ring

theorem scattered_pt (k : ℕ) : (grid s d hd hs).IsRightScattered (pt s k) :=
  ⟨pt_mem k, by rw [sigma_pt]; exact strictMono_pt hd hs k.lt_succ_self⟩

theorem iterate_sigma (k : ℕ) : (grid s d hd hs).σ^[k] 0 = pt s k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, sigma_pt]

theorem kappa_grid : (grid s d hd hs).kappa = (grid s d hd hs : Set ℝ) :=
  Subset.antisymm (TimeScale.kappa_subset _) fun _ ⟨k, hk⟩ ↦
    hk ▸ TimeScale.mem_kappa_of_isRightScattered _ (scattered_pt k)

theorem continuousWithinAt_grid {α : Type*} [TopologicalSpace α] (f : ℝ → α) {t : ℝ}
    (ht : t ∈ grid s d hd hs) : ContinuousWithinAt f (grid s d hd hs : Set ℝ) t := by
  have hev : ∀ᶠ x in nhdsWithin t (grid s d hd hs : Set ℝ), x = t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hd)]
      with x hx hxd
    by_contra hne
    exact absurd (pairwise_range hd hs hx ht hne) (not_le.mpr hxd)
  exact tendsto_nhds_of_eventually_eq (hev.mono fun x hx ↦ by rw [hx])

/-- The index of a point of the grid. -/
noncomputable def idx (s : ℕ → ℝ) (t : ℝ) : ℕ := Function.invFun (pt s) t

theorem idx_pt (hd : 0 < d) (hs : ∀ k, d ≤ s k) (k : ℕ) : idx s (pt s k) = k :=
  Function.leftInverse_invFun (strictMono_pt hd hs).injective k

/-- Solutions of the recurrence `u (k+1) = (1 + s k • B k) u k` are solutions on the grid. -/
theorem isSol_grid {n : Type*} [Fintype n] [DecidableEq n] {F : ℝ → Set (Matrix n n ℝ)}
    {u : ℕ → n → ℝ} {B : ℕ → Matrix n n ℝ} (hB : ∀ k, B k ∈ F (pt s k))
    (hu : ∀ k, u (k + 1) = u k + s k • B k *ᵥ u k) :
    IsSol (grid s d hd hs) F fun t ↦ u (idx s t) := by
  refine ⟨fun t ↦ B (idx s t) *ᵥ u (idx s t), (grid s d hd hs).kappa,
    TimeScale.hasPreDeltaDeriv_kappa fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := TimeScale.kappa_subset _ ht
    rw [TimeScale.hasDeltaDerivAt_iff_of_isRightScattered _ (scattered_pt k)]
    refine ⟨continuousWithinAt_grid _ (pt_mem k), ?_⟩
    have h0 : s k ≠ 0 := (hd.trans_le (hs k)).ne'
    rw [mu_pt, sigma_pt, idx_pt hd hs, idx_pt hd hs, hu, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ h0, one_smul]
  · obtain ⟨k, rfl⟩ := TimeScale.kappa_subset _ ht
    simp only [idx_pt hd hs]
    exact ⟨B k, hB k, rfl⟩

end SwitchedTri
