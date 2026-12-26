module

public import ThompsonSampling.Law
public import ThompsonSampling.Schedule

/-!
# Values under geometric discounting

The Bellman equation for the value of a policy.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ThompsonSampling

variable {A E : Type}
variable {g : ℝ} {hg : 0 < g} {hg' : g < 1} {r : Reward E}

/-- The discounted reward of the next `n` interactions. -/
noncomputable def partialReward (g : ℝ) (r : Reward E) : ℕ → History A E → ℝ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, x :: l => (r x.2).val + g * partialReward g r n l

theorem partialReward_ofFn (n : ℕ) (ω : ℕ → A × E) :
    partialReward g r n (List.ofFn fun j : Fin n ↦ ω j) =
      ∑ k ∈ Finset.range n, g ^ k * (r (ω k).2).val := by
  induction n generalizing ω with
  | zero => simp [partialReward]
  | succ n ih =>
    rw [List.ofFn_succ, partialReward, Finset.sum_range_succ']
    have := ih fun k ↦ ω (k + 1)
    simp only [Fin.val_succ, Fin.val_zero] at this ⊢
    rw [this, Finset.mul_sum, pow_zero, one_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring

variable [Fintype A] [Fintype E]

theorem expect_add_mul (ν : Environment A E) (π : Policy A E) (n : ℕ) (h : History A E)
    (F : History A E → ℝ) (c d : ℝ) :
    expect ν π n h (fun l ↦ c + d * F l) = c + d * expect ν π n h F := by
  induction n generalizing h F with
  | zero => rfl
  | succ n ih =>
    simp only [expect, ih, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem expect_congr {ν : Environment A E} {π π' : Policy A E} {h h' : History A E}
    (hν : ∀ l, ν (h ++ l) = ν (h' ++ l)) (hπ : ∀ l, π (h ++ l) = π' (h' ++ l)) (n : ℕ)
    (F : History A E → ℝ) : expect ν π n h F = expect ν π' n h' F := by
  induction n generalizing h h' F with
  | zero => rfl
  | succ n ih =>
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h₁ := hν []
    have h₂ := hπ []
    rw [List.append_nil, List.append_nil] at h₁ h₂
    rw [ih (h := h ++ [x]) (h' := h' ++ [x]) (fun l ↦ by simpa using hν (x :: l))
      fun l ↦ by simpa using hπ (x :: l)]
    simp only [prob, step, h₁, h₂]

theorem sum_toReal {X : Type} [Fintype X] (p : PMF X) : ∑ e, (p e).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top _ _, ← tsum_fintype (L := .unconditional _),
    PMF.tsum_coe, ENNReal.toReal_one]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem value_geo (ν : Environment A E) (π : Policy A E) (h : History A E) :
    value (geo g hg hg') r ν π h =
      (1 - g) * ∫ ω, ∑' k : ℕ, g ^ k * (r (ω k).2).val ∂law ν π h := by
  have h₁ : (0 : ℝ) < g ^ (h.length + 1) := by positivity
  have h₂ : (0 : ℝ) < 1 - g := by linarith
  simp only [value]
  rw [Γ_geo, ite_eq_right (by positivity)]
  simp only [geo, pow_add g (h.length + 1), mul_assoc, tsum_mul_left]
  rw [integral_const_mul]
  field_simp

omit [Fintype A] [Fintype E] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace E]
  [MeasurableSingletonClass E] in
theorem summable_reward (hg : 0 < g) (hg' : g < 1) (ω : ℕ → A × E) : Summable fun k : ℕ ↦ g ^ k * (r (ω k).2).val :=
  .of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hg.le k) (r _).2.1)
    (fun k ↦ mul_le_of_le_one_right (pow_nonneg hg.le k) (r _).2.2)
    (summable_geometric_of_lt_one hg.le hg')

theorem tendsto_expect (hg : 0 < g) (hg' : g < 1) (ν : Environment A E) (π : Policy A E) (h : History A E) :
    Tendsto (fun n ↦ expect ν π n h (partialReward g r n)) atTop
      (𝓝 (∫ ω, ∑' k : ℕ, g ^ k * (r (ω k).2).val ∂law ν π h)) := by
  have h₁ (n : ℕ) : expect ν π n h (partialReward g r n) =
      ∫ ω, ∑ k ∈ Finset.range n, g ^ k * (r (ω k).2).val ∂law ν π h := by
    rw [← integral_law]
    simp only [partialReward_ofFn]
  simp only [h₁]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ∑' k : ℕ, g ^ k) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_)
    (.of_forall fun ω ↦ (summable_reward hg hg' ω).hasSum.tendsto_sum_nat)
  · refine (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_).aestronglyMeasurable
    exact (measurable_of_finite fun x : A × E ↦ (r x.2).val).comp (measurable_pi_apply k)
  · have h₂ (k : ℕ) : 0 ≤ g ^ k * (r (ω k).2).val := mul_nonneg (pow_nonneg hg.le k) (r _).2.1
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ h₂ k)]
    calc _ ≤ ∑ k ∈ Finset.range n, g ^ k :=
          Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (pow_nonneg hg.le k) (r _).2.2
      _ ≤ _ := (summable_geometric_of_lt_one hg.le hg').sum_le_tsum _
          fun k _ ↦ pow_nonneg hg.le k

/-- The Bellman equation. -/
theorem value_eq (ν : Environment A E) (π : Policy A E) (h : History A E) :
    value (geo g hg hg') r ν π h = ∑ x, prob ν π h x *
      ((1 - g) * (r x.2).val + g * value (geo g hg hg') r ν π (h ++ [x])) := by
  have h₁ := (tendsto_expect (r := r) hg hg' ν π h).comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun n ↦ ∑ x, prob ν π h x *
      ((r x.2).val + g * expect ν π n (h ++ [x]) (partialReward g r n))) atTop
      (𝓝 (∑ x, prob ν π h x * ((r x.2).val +
        g * ∫ ω, ∑' k : ℕ, g ^ k * (r (ω k).2).val ∂law ν π (h ++ [x])))) :=
    tendsto_finsetSum _ fun x _ ↦ ((((tendsto_expect hg hg' ν π
      (h ++ [x])).const_mul g).const_add _).const_mul _)
  have h₃ := tendsto_nhds_unique h₁ (h₂.congr fun n ↦ by
    simp only [Function.comp, expect, partialReward, expect_add_mul])
  simp only [value_geo, h₃, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem value_congr {ν : Environment A E} {π π' : Policy A E} {h h' : History A E}
    (hν : ∀ l, ν (h ++ l) = ν (h' ++ l)) (hπ : ∀ l, π (h ++ l) = π' (h' ++ l)) :
    value (geo g hg hg') r ν π h = value (geo g hg hg') r ν π' h' := by
  have h₁ := tendsto_expect (r := r) hg hg' ν π h
  simp only [expect_congr hν hπ] at h₁
  rw [value_geo, value_geo, tendsto_nhds_unique h₁ (tendsto_expect hg hg' ν π' h')]

theorem value_mem (ν : Environment A E) (π : Policy A E) (h : History A E) :
    value (geo g hg hg') r ν π h ∈ Set.Icc (0 : ℝ) 1 := by
  have h₂ : (0 : ℝ) < 1 - g := by linarith
  have h₀ (ω : ℕ → A × E) (k : ℕ) : 0 ≤ g ^ k * (r (ω k).2).val :=
    mul_nonneg (pow_nonneg hg.le k) (r _).2.1
  rw [value_geo]
  refine ⟨mul_nonneg h₂.le (integral_nonneg fun ω ↦ tsum_nonneg (h₀ ω)), ?_⟩
  have h₃ : ∫ ω, ∑' k : ℕ, g ^ k * (r (ω k).2).val ∂law ν π h ≤ (1 - g)⁻¹ := by
    calc _ ≤ ∫ _, (1 - g)⁻¹ ∂law ν π h := by
          refine integral_mono_of_nonneg (.of_forall fun ω ↦ tsum_nonneg (h₀ ω))
            (integrable_const _) (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [← tsum_geometric_of_lt_one hg.le hg']
          exact (summable_reward hg hg' ω).tsum_le_tsum
            (fun k ↦ mul_le_of_le_one_right (pow_nonneg hg.le k) (r _).2.2)
            (summable_geometric_of_lt_one hg.le hg')
      _ = _ := by simp
  calc _ ≤ (1 - g) * (1 - g)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ h₂.ne'

end ThompsonSampling
