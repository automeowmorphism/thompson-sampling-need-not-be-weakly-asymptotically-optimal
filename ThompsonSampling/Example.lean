module

public import ThompsonSampling.Optimal

/-!
# The two environments

In a late round that starts at time `s`, the first action is `0` (wait) or `1` (try).
Trying gives reward `1` with a small probability in environment `0`, and nothing in environment `1`.
After waiting, the second half of the round pays: action `0` gives `1 / 2`, and action `1` gives
`1` in environment `0` and nothing in environment `1`. All other rewards are zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ThompsonSampling

variable (g : ℝ) (hg : 0 < g) (hg' : g < 1)

/-- The rounds that start before this time pay nothing. -/
noncomputable def firstLate : ℕ := ⌈4 / (1 - g) + 1 / g⌉₊

/-- The probability that trying pays in a round that starts at time `s`. -/
noncomputable def bonus (s : ℕ) : ℝ≥0 := min 1 (2 / ((1 - g) * ((s : ℝ) + 1) ^ 2)).toNNReal

/-- Percept `2` with the bonus probability, and percept `0` otherwise. -/
noncomputable def bonusLaw (s : ℕ) : PMF (Fin (2 + 1)) :=
  PMF.ofFintype ![1 - (bonus g s : ℝ≥0∞), 0, bonus g s] (by
    have h : (bonus g s : ℝ≥0∞) ≤ 1 := by exact_mod_cast min_le_left _ _
    simp [Fin.sum_univ_three, tsub_add_cancel_of_le h])

/-- The three percepts have rewards `0`, `1 / 2` and `1`. -/
noncomputable def rew : Reward (Fin (2 + 1)) :=
  ![⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ⟨1, by norm_num⟩]

/-- The first action of the current round was to wait. -/
def Waited (h : History (Fin 2) (Fin (2 + 1))) : Prop :=
  (h[start g hg hg' h.length - 1]?).map Prod.fst = some 0

/-- The current round is in its second half, where waiting pays. -/
def Pays (n : ℕ) : Prop :=
  len g hg hg' (start g hg hg' n) ≤ 2 * (n + 1 - start g hg hg' n)

open Classical in
/-- The two environments. -/
noncomputable def env (i : Fin 2) : Environment (Fin 2) (Fin (2 + 1)) := fun h a ↦
  if start g hg hg' h.length < firstLate g then PMF.pure 0
  else if start g hg hg' h.length = h.length + 1 then
    if i = 0 ∧ a = 1 then bonusLaw g (h.length + 1) else PMF.pure 0
  else if Waited g hg hg' h ∧ Pays g hg hg' h.length then
    if a = 0 then PMF.pure 1 else if i = 0 then PMF.pure 2 else PMF.pure 0
  else PMF.pure 0

variable {g hg hg'}

theorem start_eq {n m : ℕ} (hnm : n ≤ m) (h : start g hg hg' m ≤ n + 1) :
    start g hg hg' m = start g hg hg' n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [start_succ] at h ⊢
    split_ifs at h ⊢
    · omega
    · exact ih h

theorem waited_append {h : History (Fin 2) (Fin (2 + 1))} (l : History (Fin 2) (Fin (2 + 1)))
    (hs : start g hg hg' (h ++ l).length ≤ h.length) :
    Waited g hg hg' (h ++ l) ↔ Waited g hg hg' h := by
  have h₁ := start_eq (by simp) (hs.trans (Nat.le_succ _))
  have h₂ := (start_bounds (hg := hg) (hg' := hg') h.length).1
  rw [Waited, Waited, h₁, List.getElem?_append_left (by omega)]

theorem env_append {h h' : History (Fin 2) (Fin (2 + 1))} (hl : h.length = h'.length)
    (hw : start g hg hg' h.length ≤ h.length → (Waited g hg hg' h ↔ Waited g hg hg' h'))
    (i : Fin 2) (l : History (Fin 2) (Fin (2 + 1))) :
    env g hg hg' i (h ++ l) = env g hg hg' i (h' ++ l) := by
  have hl' : (h ++ l).length = (h' ++ l).length := by simp [hl]
  have key : start g hg hg' (h ++ l).length ≠ (h ++ l).length + 1 →
      (Waited g hg hg' (h ++ l) ↔ Waited g hg hg' (h' ++ l)) := by
    intro hs
    by_cases h₁ : start g hg hg' (h ++ l).length ≤ h.length
    · rw [waited_append l h₁, waited_append l (by rwa [← hl', ← hl])]
      exact hw (start_eq (by simp) (h₁.trans (Nat.le_succ _)) ▸ h₁)
    · rw [Waited, Waited, ← hl', List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), hl]
  funext a
  simp only [env, ← hl']
  by_cases hs : start g hg hg' (h ++ l).length = (h ++ l).length + 1
  · simp only [hs, ite_true]
  · have hp : (Waited g hg hg' (h ++ l) ∧ Pays g hg hg' (h ++ l).length) ↔
        (Waited g hg hg' (h' ++ l) ∧ Pays g hg hg' (h' ++ l).length) := by
      rw [key hs, hl']
    simp only [ite_eq_right hs]
    by_cases h₁ : Waited g hg hg' (h ++ l) ∧ Pays g hg hg' (h ++ l).length
    · rw [ite_eq_left h₁, ite_eq_left (hp.1 h₁)]
    · rw [ite_eq_right h₁, ite_eq_right fun h₂ ↦ h₁ (hp.2 h₂)]

theorem late_bounds {s : ℕ} (hs : firstLate g ≤ s) (hg : 0 < g) (hg' : g < 1) :
    4 / (1 - g) ≤ s ∧ 1 / g ≤ s := by
  have h₁ : 4 / (1 - g) + 1 / g ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast hs)
  have h₂ : 0 < 4 / (1 - g) := div_pos (by norm_num) (by linarith)
  have h₃ : 0 < 1 / g := by positivity
  constructor <;> linarith

theorem two_le_len {s : ℕ} (hs : firstLate g ≤ s) : 2 ≤ len g hg hg' s := by
  by_contra h
  have h₁ : len g hg hg' s = 1 := by have := one_le_len (hg := hg) (hg' := hg') s; omega
  have h₂ := pow_len_le (hg := hg) (hg' := hg') s
  have h₃ := (late_bounds hs hg hg').2
  rw [h₁, pow_one, eps, le_div_iff₀ (by positivity)] at h₂
  rw [div_le_iff₀ hg] at h₃
  have h₄ : (s : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 4 :=
    le_self_pow₀ (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]) (by norm_num)
  nlinarith

theorem coe_bonus {s : ℕ} (hs : firstLate g ≤ s) (hg : 0 < g) (hg' : g < 1) :
    (bonus g s : ℝ) = 2 / ((1 - g) * ((s : ℝ) + 1) ^ 2) := by
  have h₀ : 0 < 1 - g := by linarith
  have h₁ := (late_bounds hs hg hg').1
  rw [div_le_iff₀ h₀] at h₁
  have h₂ : 2 / ((1 - g) * ((s : ℝ) + 1) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith [mul_nonneg h₀.le (sq_nonneg (s : ℝ)), mul_nonneg h₀.le this]
  rw [bonus, NNReal.coe_min, Real.coe_toNNReal _ (by positivity), NNReal.coe_one, min_eq_right h₂]

/-- In the second half of a round the remaining rewards are small. -/
theorem pow_le_of_pays {n : ℕ} (h : Pays g hg hg' n) :
    g ^ (n + 1 - start g hg hg' n) ≤ 1 / ((start g hg hg' n : ℝ) + 1) ^ 2 := by
  have h₁ := (pow_le_pow_of_le_one hg.le hg'.le h).trans (pow_len_le _)
  rw [eps, mul_comm, pow_mul] at h₁
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := h₁
    _ = _ := by rw [div_pow, ← pow_mul, one_pow]

section values

local notation "V" => fun i h ↦ optimalValue (geo g hg hg') rew (env g hg hg' i) h
local notation "Q" => fun i h a ↦ actionValue g hg hg' rew (env g hg hg' i) h a

theorem opt_congr {h h' : History (Fin 2) (Fin (2 + 1))} (hl : h.length = h'.length)
    (hw : start g hg hg' h.length ≤ h.length → (Waited g hg hg' h ↔ Waited g hg hg' h'))
    (i : Fin 2) : V i h = V i h' :=
  optimalValue_congr (env_append hl hw i)

theorem action_of_pure {i a : Fin 2} {h : History (Fin 2) (Fin (2 + 1))} {e : Fin (2 + 1)}
    (he : env g hg hg' i h a = PMF.pure e) :
    Q i h a = (1 - g) * (rew e).val + g * V i (h ++ [(a, e)]) := by
  dsimp only
  rw [actionValue, he, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · simp

theorem env_idle {h : History (Fin 2) (Fin (2 + 1))}
    (hs : start g hg hg' h.length ≤ h.length)
    (hw : ¬ (Waited g hg hg' h ∧ Pays g hg hg' h.length)) (i a : Fin 2) :
    env g hg hg' i h a = PMF.pure 0 := by
  rw [env]
  split_ifs <;> first | rfl | omega

theorem env_pays {h : History (Fin 2) (Fin (2 + 1))}
    (hl : firstLate g ≤ start g hg hg' h.length) (hs : start g hg hg' h.length ≤ h.length)
    (hw : Waited g hg hg' h) (hp : Pays g hg hg' h.length) (i a : Fin 2) :
    env g hg hg' i h a =
      if a = 0 then PMF.pure 1 else if i = 0 then PMF.pure 2 else PMF.pure 0 := by
  rw [env, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hw, hp⟩]

/-- Once the round is over, or if both have waited or not, only the length of a history counts. -/
theorem opt_append {h h' : History (Fin 2) (Fin (2 + 1))} (hl : h.length = h'.length)
    (hw : start g hg hg' (h.length + 1) ≤ h.length → (Waited g hg hg' h ↔ Waited g hg hg' h'))
    (hs : start g hg hg' h.length ≤ h.length)
    (i : Fin 2) (x y : Fin 2 × Fin (2 + 1)) : V i (h ++ [x]) = V i (h' ++ [y]) := by
  refine opt_congr (by simp [hl]) (fun h₁ ↦ ?_) i
  rw [List.length_append, List.length_singleton] at h₁
  have h₂ : start g hg hg' (h.length + 1) ≤ h.length := by
    rw [start_succ] at h₁ ⊢
    split_ifs at h₁ ⊢ <;> omega
  rw [waited_append _ (by simpa using h₂), waited_append _ (by simpa [← hl] using h₂)]
  exact hw h₂

theorem rew_zero : (rew 0).val = 0 := rfl
theorem rew_one : (rew 1).val = 1 / 2 := rfl
theorem rew_two : (rew 2).val = 1 := rfl

/-- In environment `1` it is better to have waited. -/
theorem opt_lt {h h' : History (Fin 2) (Fin (2 + 1))} (hl : h.length = h'.length)
    (hlate : firstLate g ≤ start g hg hg' h.length) (hs : start g hg hg' h.length ≤ h.length)
    (hw : Waited g hg hg' h) (hw' : ¬ Waited g hg hg' h') : V 1 h' < V 1 h := by
  obtain ⟨k, hk⟩ : ∃ k, start g hg hg' h.length + len g hg hg' (start g hg hg' h.length) =
      h.length + 2 + k :=
    ⟨_, (Nat.add_sub_cancel' (by have := start_bounds (hg := hg) (hg' := hg') h.length; omega)).symm⟩
  induction k generalizing h h' with
  | zero =>
    have hss := start_succ (hg := hg) (hg' := hg') h.length
    rw [ite_eq_left (by omega)] at hss
    have h2 := two_le_len (hg := hg) (hg' := hg') hlate
    obtain ⟨a, ha⟩ := exists_le_actionValue (g := g) (hg := hg) (hg' := hg') (r := rew)
      (env g hg hg' 1) h'
    have h₁ := action_of_pure (env_idle (by rwa [← hl]) (fun h ↦ hw' h.1) 1 a)
    have h₂ := action_of_pure (env_pays hlate hs hw (show _ ≤ _ by omega) 1 0)
    have h₃ := actionValue_le (g := g) (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 1) h 0
    have h₄ := opt_append hl (fun h ↦ by omega) hs 1 (0, 1) (a, 0)
    rw [rew_zero] at h₁
    rw [rew_one] at h₂
    dsimp only at *
    rw [h₁, ← h₄] at ha
    rw [h₂] at h₃
    linarith
  | succ k ih =>
    have hss := start_succ (hg := hg) (hg' := hg') h.length
    rw [ite_eq_right (by omega)] at hss
    obtain ⟨a, ha⟩ := exists_le_actionValue (g := g) (hg := hg) (hg' := hg') (r := rew)
      (env g hg hg' 1) h'
    have h₁ := action_of_pure (env_idle (by rwa [← hl]) (fun h ↦ hw' h.1) 1 a)
    obtain ⟨e, he⟩ : ∃ e, env g hg hg' 1 h 0 = PMF.pure e := by
      by_cases hp : Pays g hg hg' h.length
      · exact ⟨_, env_pays hlate hs hw hp 1 0⟩
      · exact ⟨_, env_idle hs (fun h ↦ hp h.2) 1 0⟩
    have h₂ := action_of_pure he
    have h₃ := actionValue_le (g := g) (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 1) h 0
    have h₄ := ih (h := h ++ [(0, e)]) (h' := h' ++ [(a, 0)]) (by simp [hl])
      (by simpa [hss] using hlate) (by simp only [List.length_append, List.length_singleton]; omega)
      ((waited_append _ (by simp only [List.length_append, List.length_singleton]; omega)).2 hw)
      (fun h₅ ↦ hw' ((waited_append _
        (by simp only [List.length_append, List.length_singleton]; rw [← hl]; omega)).1 h₅))
      (by simp only [List.length_append, List.length_singleton]; rw [hss]; omega)
    have h₅ := (rew e).2.1
    rw [rew_zero] at h₁
    dsimp only at *
    rw [h₁] at ha
    rw [h₂] at h₃
    have h₆ : 0 < g * (optimalValue (geo g hg hg') rew (env g hg hg' 1) (h ++ [(0, e)]) -
      optimalValue (geo g hg hg') rew (env g hg hg' 1) (h' ++ [(a, 0)])) :=
        mul_pos hg (by linarith)
    have h₇ : 0 ≤ (1 - g) * (rew e).val := mul_nonneg (by linarith) h₅
    linarith

/-- In environment `0`, having waited is worth less than the bonus. -/
theorem opt_sub_le {h h' : History (Fin 2) (Fin (2 + 1))} (hl : h.length = h'.length)
    (hlate : firstLate g ≤ start g hg hg' h.length) (hs : start g hg hg' h.length ≤ h.length)
    (hw' : ¬ Waited g hg hg' h') :
    (V 0 h - V 0 h') * g ^ (h.length + 1 - start g hg hg' h.length) ≤
      1 / ((start g hg hg' h.length : ℝ) + 1) ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, start g hg hg' h.length + len g hg hg' (start g hg hg' h.length) =
      h.length + 2 + k :=
    ⟨_, (Nat.add_sub_cancel' (by have := start_bounds (hg := hg) (hg' := hg') h.length; omega)).symm⟩
  by_cases hp : Pays g hg hg' h.length
  · refine le_trans (mul_le_of_le_one_left (by positivity) ?_) (pow_le_of_pays hp)
    have h₁ := (optimalValue_mem (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 0) h).2
    have h₂ := (optimalValue_mem (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 0) h').1
    dsimp only
    linarith
  induction k generalizing h h' with
  | zero =>
    have h2 := two_le_len (hg := hg) (hg' := hg') hlate
    exact absurd (show _ ≤ _ by omega) hp
  | succ k ih =>
    have hss := start_succ (hg := hg) (hg' := hg') h.length
    rw [ite_eq_right (by omega)] at hss
    obtain ⟨a, ha⟩ := exists_le_actionValue (g := g) (hg := hg) (hg' := hg') (r := rew)
      (env g hg hg' 0) h
    have h₁ := action_of_pure (env_idle hs (fun h ↦ hp h.2) 0 a)
    have h₂ := action_of_pure (env_idle (by rwa [← hl]) (fun h ↦ hw' h.1) 0 0)
    have h₃ := actionValue_le (g := g) (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 0) h' 0
    have hlen : (h ++ [(a, (0 : Fin (2 + 1)))]).length = h.length + 1 := by simp
    have hw₂ : ¬ Waited g hg hg' (h' ++ [(0, 0)]) := fun h₅ ↦ hw' ((waited_append _
      (by simp only [List.length_append, List.length_singleton]; rw [← hl]; omega)).1 h₅)
    have h₄ : (V 0 (h ++ [(a, 0)]) - V 0 (h' ++ [(0, 0)])) *
        g ^ (h.length + 1 + 1 - start g hg hg' h.length) ≤
          1 / ((start g hg hg' h.length : ℝ) + 1) ^ 2 := by
      rw [← hss, ← hlen]
      by_cases hp₂ : Pays g hg hg' (h ++ [(a, (0 : Fin (2 + 1)))]).length
      · refine le_trans (mul_le_of_le_one_left (by positivity) ?_) (pow_le_of_pays hp₂)
        have h₁ := (optimalValue_mem (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 0)
          (h ++ [(a, 0)])).2
        have h₂ := (optimalValue_mem (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 0)
          (h' ++ [(0, 0)])).1
        dsimp only
        linarith
      · exact ih (by simp [hl]) (by rw [hlen, hss]; exact hlate) (by rw [hlen, hss]; omega) hw₂
          (by rw [hlen, hss]; omega) hp₂
    rw [rew_zero] at h₁ h₂
    dsimp only at *
    rw [h₁] at ha
    rw [h₂] at h₃
    refine le_trans ?_ h₄
    rw [show h.length + 1 + 1 - start g hg hg' h.length =
      h.length + 1 - start g hg hg' h.length + 1 by omega, pow_succ', ← mul_assoc]
    gcongr
    linarith

end values

end ThompsonSampling
