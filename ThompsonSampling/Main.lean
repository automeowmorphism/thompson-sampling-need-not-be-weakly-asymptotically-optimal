module

public import ThompsonSampling.Sampling

/-!
# Thompson sampling is neither weakly asymptotically optimal nor optimal in mean

In environment `0`, trying never pays with probability at least `1 / 2`. So in every late round
the policy waits with probability at least `1 / 4`, and then loses at least `(1 - g) / 2` in
value during the second half of the round.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ThompsonSampling

section measurable

variable {A E : Type} [Fintype A] [Fintype E]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem measurable_prefix (n : ℕ) (F : History A E → ℝ) :
    Measurable fun ω : ℕ → A × E ↦ F (List.ofFn fun j : Fin n ↦ ω j) :=
  (measurable_of_finite fun y : Fin n → A × E ↦ F (List.ofFn y)).comp (by fun_prop)

theorem integrable_prefix (ν : Environment A E) (π : Policy A E) (n : ℕ) (F : History A E → ℝ) :
    Integrable (fun ω ↦ F (List.ofFn fun j : Fin n ↦ ω j)) (law ν π []) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun y : Fin n → A × E ↦ ‖F (List.ofFn y)‖).bddAbove
  exact .of_bound (measurable_prefix n F).aestronglyMeasurable C
    (.of_forall fun ω ↦ hC ⟨fun j ↦ ω j, rfl⟩)

variable {g : ℝ} {hg : 0 < g} {hg' : g < 1} {r : Reward E}

theorem gap_mem [Nonempty A] (ν : Environment A E) (π : Policy A E) (ω : ℕ → A × E) (n : ℕ) :
    gap (geo g hg hg') r ν π ω n ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [gap]
  have h₁ := value_le (hg := hg) (hg' := hg') (r := r) ν π (List.ofFn fun j : Fin n ↦ ω j)
  have h₂ := (value_mem (hg := hg) (hg' := hg') (r := r) ν π (List.ofFn fun j : Fin n ↦ ω j)).1
  have h₃ := (optimalValue_mem (hg := hg) (hg' := hg') (r := r) ν
    (List.ofFn fun j : Fin n ↦ ω j)).2
  constructor <;> linarith

theorem integrable_gap (ν : Environment A E) (π : Policy A E) (n : ℕ) :
    Integrable (fun ω ↦ gap (geo g hg hg') r ν π ω n) (law ν π []) :=
  integrable_prefix ν π n fun h ↦
    optimalValue (geo g hg hg') r ν h - value (geo g hg hg') r ν π h

/-- If the averages of the gap tend to zero almost surely, so do the averages of its
expectation. -/
theorem tendsto_average_integral [Nonempty A] (ν : Environment A E) (π : Policy A E)
    (h : ∀ᵐ ω ∂law ν π [], Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), gap (geo g hg hg') r ν π ω k) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1),
      ∫ ω, gap (geo g hg hg') r ν π ω k ∂law ν π []) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h₁ := tendsto_integral_of_dominated_convergence (μ := law ν π []) (fun _ ↦ (1 : ℝ))
    (F := fun (n : ℕ) ω ↦
      (∑ k ∈ Finset.range (n + 1), gap (geo g hg hg') r ν π ω k) / ((n : ℝ) + 1))
    (f := fun _ ↦ 0)
    (fun n ↦ ((integrable_finsetSum _ fun k _ ↦ integrable_gap ν π k).div_const _).1)
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_) h
  · simp only [integral_zero] at h₁
    refine h₁.congr fun n ↦ ?_
    rw [integral_div, integral_finsetSum _ fun k _ ↦ integrable_gap ν π k]
  · rw [Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ (gap_mem ν π ω k).1)
      (by positivity)), div_le_one (by positivity)]
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (gap_mem ν π ω k).2
      _ = _ := by simp

end measurable

variable {g : ℝ} {hg : 0 < g} {hg' : g < 1}
variable (best : OptimalFamily (geo g hg hg') rew (cls g hg hg'))

local notation "T" => thompson (geo g hg hg') eps rew (cls g hg hg') best
local notation "P" => law (env g hg hg' 0) T []

open Classical in
/-- One if trying has paid, and zero otherwise. -/
noncomputable def lucky (g : ℝ) (hg : 0 < g) (hg' : g < 1)
    (h : History (Fin 2) (Fin (2 + 1))) : ℝ :=
  if Lucky g hg hg' h then 1 else 0

open Classical in
/-- A bound for the probability that trying pays at time `n + 1`. -/
noncomputable def chance (g : ℝ) (n : ℕ) : ℝ :=
  if firstLate g ≤ n + 1 then 2 / ((1 - g) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) else 0

include hg hg' in
theorem sum_chance_le (n : ℕ) : ∑ k ∈ Finset.range n, chance g k ≤ 1 / 2 := by
  have h₀ : 0 < 1 - g := by linarith
  have hf := (late_bounds (le_refl (firstLate g)) hg hg').1
  have hf₀ : (0 : ℝ) < firstLate g := lt_of_lt_of_le (by positivity) hf
  have key (n : ℕ) : (n + 1 ≤ firstLate g → ∑ k ∈ Finset.range n, chance g k = 0) ∧
      (firstLate g ≤ n + 1 → ∑ k ∈ Finset.range n, chance g k ≤
        2 / (1 - g) * (1 / firstLate g - 1 / ((n : ℝ) + 1))) := by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ by simp, fun h ↦ ?_⟩
      have h₁ : (firstLate g : ℝ) = 1 := by
        have : 0 < firstLate g := by exact_mod_cast hf₀
        exact_mod_cast (by omega : firstLate g = 1)
      simp [h₁]
    | succ n ih =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [Finset.sum_range_succ, ih.1 (by omega), chance, ite_eq_right (by omega), add_zero]
      by_cases h₁ : firstLate g ≤ n + 1
      · rw [Finset.sum_range_succ, chance, ite_eq_left h₁]
        have h₂ : 2 / ((1 - g) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
            2 / (1 - g) * (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
          rw [← div_div, div_eq_mul_one_div (2 / (1 - g))]
          gcongr
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        have h₃ := ih.2 h₁
        rw [mul_sub] at h₂ h₃ ⊢
        linarith
      · rw [Finset.sum_range_succ, ih.1 (by omega), chance, ite_eq_right h₁,
          show firstLate g = n + 1 + 1 by omega]
        push_cast
        simp
  by_cases h : firstLate g ≤ n + 1
  · refine ((key n).2 h).trans ?_
    calc 2 / (1 - g) * (1 / firstLate g - 1 / ((n : ℝ) + 1))
        ≤ 2 / (1 - g) * (1 / firstLate g) := by
          gcongr
          exact sub_le_self _ (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_le_iff₀ h₀] at hf
          linarith
  · rw [(key n).1 (by omega)]
    norm_num

theorem integral_lucky_le (n : ℕ) :
    ∫ ω, lucky g hg hg' (List.ofFn fun j : Fin n ↦ ω j) ∂P ≤
      ∑ k ∈ Finset.range n, chance g k := by
  classical
  induction n with
  | zero =>
    have : ¬ Lucky g hg hg' [] := by rintro ⟨j, -, -, h⟩; simp at h
    simp [lucky, this]
  | succ n ih =>
    rw [integral_succ, Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add_left ih _)
    have h₁ : ∫ ω, (lucky g hg hg' (List.ofFn fun j : Fin n ↦ ω j) + chance g n) ∂P =
        ∫ ω, lucky g hg hg' (List.ofFn fun j : Fin n ↦ ω j) ∂P + chance g n := by
      rw [integral_add (integrable_prefix _ _ n (lucky g hg hg')) (integrable_const _)]
      simp
    rw [← h₁]
    refine integral_mono (integrable_prefix _ _ n fun l ↦ ∑ x, prob (env g hg hg' 0) T ([] ++ l) x *
      lucky g hg hg' (l ++ [x])) ((integrable_prefix _ _ n (lucky g hg hg')).add
        (integrable_const _)) fun ω ↦ ?_
    dsimp only
    rw [List.nil_append]
    set h := List.ofFn fun j : Fin n ↦ ω j with hh
    have hl : h.length = n := by simp [hh]
    have hc : 0 ≤ chance g n := by
      have : 0 < 1 - g := by linarith
      rw [chance]; positivity
    by_cases hx : Lucky g hg hg' h
    · calc _ ≤ ∑ x, prob (env g hg hg' 0) T h x * 1 := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ _ _ _)
            rw [lucky]; split_ifs <;> norm_num
        _ = 1 := by simp [sum_prob]
        _ ≤ _ := by rw [lucky, ite_eq_left hx]; linarith
    rw [lucky, ite_eq_right hx, zero_add]
    by_cases hs : firstLate g ≤ n + 1 ∧ start g hg hg' n = n + 1
    swap
    · refine (Finset.sum_eq_zero fun x _ ↦ ?_).le.trans hc
      rw [lucky, ite_eq_right, mul_zero]
      rw [lucky_append, hl]
      rintro (h | h)
      · exact hx h
      · exact hs ⟨h.1, h.2.1⟩
    have h₂ (x : Fin 2 × Fin (2 + 1)) : prob (env g hg hg' 0) T h x * lucky g hg hg' (h ++ [x]) ≤
        if x = (1, 2) then chance g n else 0 := by
      obtain ⟨a, e⟩ := x
      have h₃ : lucky g hg hg' (h ++ [(a, e)]) = if e = 2 then 1 else 0 := by
        have : Lucky g hg hg' (h ++ [(a, e)]) ↔ e = 2 := by
          rw [lucky_append, hl]
          exact ⟨fun h ↦ h.elim (absurd · hx) fun h ↦ h.2.2, fun h ↦ .inr ⟨hs.1, hs.2, h⟩⟩
        simp only [lucky, this]
      rw [h₃]
      by_cases he : e = 2
      swap
      · rw [ite_eq_right he, mul_zero]; split_ifs <;> first | exact hc | exact le_rfl
      subst he
      rw [ite_eq_left rfl, mul_one, prob, step_apply, env_start (by rw [hl]; exact hs.2)
        (by rw [hl]; exact hs.1), hl]
      by_cases ha : a = 1
      · subst ha
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, bonusLaw_two, ENNReal.toReal_mul,
          ENNReal.coe_toReal, coe_bonus hs.1 hg hg', chance, ite_eq_left hs.1]
        have : 0 < 1 - g := by linarith
        exact mul_le_of_le_one_left (by positivity)
          (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _))
      · rw [ite_eq_right (fun h ↦ ha h.2), ite_eq_right (by simp [ha])]
        simp [PMF.pure_apply]
    exact (Finset.sum_le_sum fun x _ ↦ h₂ x).trans (by simp)

open Classical in
theorem quarter_le_waited {n : ℕ} (hs : start g hg hg' n = n + 1) (hlate : firstLate g ≤ n + 1) :
    1 / 4 ≤ ∫ ω, (if (ω n).1 = 0 then (1 : ℝ) else 0) ∂P := by
  let F (l : History (Fin 2) (Fin (2 + 1))) : ℝ := if (l[n]?).map Prod.fst = some 0 then 1 else 0
  have h₁ : ∫ ω, (if (ω n).1 = 0 then (1 : ℝ) else 0) ∂P =
      ∫ ω, F (List.ofFn fun j : Fin (n + 1) ↦ ω j) ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [F, List.getElem?_ofFn, Nat.lt_succ_self, dite_true, Option.map_some,
      Option.some.injEq]
  rw [h₁, integral_succ]
  have h₂ : ∫ ω, (1 / 2 * (1 - lucky g hg hg' (List.ofFn fun j : Fin n ↦ ω j))) ∂P ≤
      ∫ ω, ∑ x, prob (env g hg hg' 0) T ([] ++ List.ofFn fun j : Fin n ↦ ω j) x *
        F ((List.ofFn fun j : Fin n ↦ ω j) ++ [x]) ∂P := by
    refine integral_mono_ae
      (integrable_prefix _ _ n fun l ↦ 1 / 2 * (1 - lucky g hg hg' l))
      (integrable_prefix _ _ n fun l ↦ ∑ x, prob (env g hg hg' 0) T ([] ++ l) x * F (l ++ [x]))
      ((ae_inv best n).mono fun ω hω ↦ ?_)
    dsimp only
    rw [List.nil_append]
    set h := List.ofFn fun j : Fin n ↦ ω j with hh
    have hl : h.length = n := by simp [hh]
    have h₃ : ∑ x, prob (env g hg hg' 0) T h x * F (h ++ [x]) = (T h 0).toReal := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have h₄ (a : Fin 2) (e : Fin (2 + 1)) : F (h ++ [(a, e)]) = if a = 0 then 1 else 0 := by
        simp [F, ← hl]
      simp only [h₄, prob, step_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
      simp [sum_toReal]
    rw [h₃]
    by_cases hx : Lucky g hg hg' h
    · rw [lucky, ite_eq_left hx]
      simp
    · rw [lucky, ite_eq_right hx, sub_zero, mul_one]
      have h₅ := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (half_le_thompson best hω hx (by rw [hl]; exact hs) (by rw [hl]; exact hlate))
      simpa using h₅
  refine le_trans ?_ h₂
  have h₆ := (integral_lucky_le best n).trans (sum_chance_le (hg := hg) (hg' := hg') n)
  rw [integral_const_mul, integral_sub (integrable_const _)
    (integrable_prefix _ _ n (lucky g hg hg'))]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- In the second half of a late round the expected gap is at least `(1 - g) / 8`. -/
theorem le_integral_gap {n : ℕ} (hlate : firstLate g ≤ start g hg hg' n)
    (hp : len g hg hg' (start g hg hg' n) ≤ 2 * (n + 1 - start g hg hg' n)) :
    (1 - g) / 8 ≤ ∫ ω, gap (geo g hg hg') rew (env g hg hg' 0) T ω n ∂P := by
  classical
  have h₀ : 0 < 1 - g := by linarith
  have hb := start_bounds (hg := hg) (hg' := hg') n
  have hlen := one_le_len (hg := hg) (hg' := hg') (start g hg hg' n)
  obtain ⟨s, hs⟩ : ∃ s, start g hg hg' n = s + 1 := ⟨_, (Nat.sub_add_cancel hb.1).symm⟩
  have hsn : s < n := by omega
  have hss : start g hg hg' s = s + 1 := (start_eq hsn.le hs.le).symm.trans hs
  have h₁ := quarter_le_waited best hss (hs ▸ hlate)
  have h₂ : Integrable (fun ω : ℕ → Fin 2 × Fin (2 + 1) ↦ if (ω s).1 = 0 then (1 : ℝ) else 0) P := by
    refine (integrable_prefix (env g hg hg' 0) T n
      fun l ↦ if (l[s]?).map Prod.fst = some 0 then 1 else 0).congr (.of_forall fun ω ↦ ?_)
    simp [hsn]
  calc (1 - g) / 8 = (1 - g) / 2 * (1 / 4) := by ring
    _ ≤ (1 - g) / 2 * ∫ ω, (if (ω s).1 = 0 then (1 : ℝ) else 0) ∂P := by gcongr
    _ = ∫ ω, (1 - g) / 2 * (if (ω s).1 = 0 then (1 : ℝ) else 0) ∂P :=
      (integral_const_mul _ _).symm
    _ ≤ _ := by
      refine integral_mono_ae (h₂.const_mul _) (integrable_gap _ _ n)
        ((ae_inv best n).mono fun ω hω ↦ ?_)
      dsimp only
      split_ifs with hw
      swap
      · rw [mul_zero]; exact (gap_mem _ _ ω n).1
      rw [mul_one]
      simp only [gap]
      set h := List.ofFn fun j : Fin n ↦ ω j with hh
      have hl : h.length = n := by simp [hh]
      have hw' : Waited g hg hg' h := by
        rw [Waited, hl, hs, Nat.add_sub_cancel]
        simp [hh, hsn, hw]
      have h₃ := hω.1 (by rw [hl]; exact hlate) (by rw [hl]; omega) hw'
      refine gap_pays (by rw [hl]; exact hlate) (by rw [hl]; omega) hw' (by rw [hl]; exact hp) ?_
      rw [thompson_eq_best best h₃.1 h₃.2]
      exact eq_pure (best_one_pays (best 1).2 (by rw [hl]; exact hlate) (by rw [hl]; omega) hw'
        (by rw [hl]; exact hp))

theorem not_tendsto_average_gap : ¬ Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1),
    ∫ ω, gap (geo g hg hg') rew (env g hg hg' 0) T ω k ∂P) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  not_tendsto_average (hg := hg) (hg' := hg') (c := (1 - g) / 8) (by linarith)
    (fun n ↦ integral_nonneg fun ω ↦ (gap_mem _ _ ω n).1) (fun _ hs ↦ two_le_len hs)
    fun _ h₁ h₂ ↦ le_integral_gap best h₁ h₂

/-- Thompson sampling can fail both optimality criteria, even with
two environments, binary actions and geometric discounting. -/
theorem thompson_sampling_not_optimal
    (g : ℝ) (hg : 0 < g) (hg' : g < 1) :
    let d : Discount :=
      ⟨fun t ↦ g ^ t,
       fun t ↦ pow_nonneg hg.le t,
       summable_geometric_of_lt_one hg.le hg'⟩
    let ε : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1) ^ 4
    ∃ (m : ℕ) (r : Reward (Fin (m + 1)))
        (M : ModelClass (Fin 2) (Fin 2) (Fin (m + 1))),
      (∀ i, 0 < M.prior i) ∧
      Nonempty (OptimalFamily d r M) ∧
      ∀ best : OptimalFamily d r M,
        let π := thompson d ε r M best
        ¬ WeaklyAsymptoticallyOptimal d r M π ∧
        ¬ AsymptoticallyOptimalInMean d r M π := by
  refine ⟨2, rew, cls g hg hg', fun i ↦ by simp [cls], ?_, fun best ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · choose π hπ using fun i ↦ exists_isOptimal (g := g) (hg := hg) (hg' := hg') (r := rew)
      (env g hg hg' i)
    exact ⟨fun i ↦ ⟨π i, hπ i⟩⟩
  · exact not_tendsto_average_gap (hg := hg) (hg' := hg') best (tendsto_average_integral _ _ (h 0))
  · refine not_tendsto_average_gap (hg := hg) (hg' := hg') best
      ((((h 0).cesaro).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_)
    simp only [Function.comp]
    push_cast
    rw [inv_mul_eq_div]
    rfl

end ThompsonSampling
