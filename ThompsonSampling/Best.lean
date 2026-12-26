module

public import ThompsonSampling.Example

/-!
# What optimal policies do in the two environments

At the start of a late round an optimal policy for environment `0` tries and one for environment
`1` waits. After waiting, an optimal policy for environment `1` takes action `0`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace ThompsonSampling

variable {g : ℝ} {hg : 0 < g} {hg' : g < 1}

theorem start_next {n : ℕ} (hs : start g hg hg' n = n + 1) (hlate : firstLate g ≤ n + 1) :
    start g hg hg' (n + 1) = n + 1 := by
  have h₁ := two_le_len (hg := hg) (hg' := hg') hlate
  rw [start_succ, hs, ite_eq_right (by omega)]

theorem waited_start {h : History (Fin 2) (Fin (2 + 1))}
    (hs : start g hg hg' (h.length + 1) = h.length + 1) (x : Fin 2 × Fin (2 + 1)) :
    Waited g hg hg' (h ++ [x]) ↔ x.1 = 0 := by
  rw [Waited, List.length_append, List.length_singleton, hs]
  simp

theorem env_start {h : History (Fin 2) (Fin (2 + 1))}
    (hs : start g hg hg' h.length = h.length + 1) (hlate : firstLate g ≤ h.length + 1)
    (i a : Fin 2) : env g hg hg' i h a =
      if i = 0 ∧ a = 1 then bonusLaw g (h.length + 1) else PMF.pure 0 := by
  rw [env, ite_eq_right (by omega), ite_eq_left hs]

theorem bonusLaw_zero (s : ℕ) : bonusLaw g s 0 = 1 - (bonus g s : ℝ≥0∞) := rfl
theorem bonusLaw_one (s : ℕ) : bonusLaw g s 1 = 0 := rfl
theorem bonusLaw_two (s : ℕ) : bonusLaw g s 2 = bonus g s := rfl

variable {π : Policy (Fin 2) (Fin (2 + 1))}

/-- An optimal policy for environment `1` does not try. -/
theorem best_one_start (hπ : IsOptimal (geo g hg hg') rew (env g hg hg' 1) π)
    {h : History (Fin 2) (Fin (2 + 1))} (hs : start g hg hg' h.length = h.length + 1)
    (hlate : firstLate g ≤ h.length + 1) : π h 1 = 0 := by
  have hn := start_next hs hlate
  refine hπ.eq_zero (b := 0) ?_
  have h₁ := action_of_pure (e := 0) (by rw [env_start hs hlate]; rfl : env g hg hg' 1 h 1 = _)
  have h₂ := action_of_pure (e := 0) (by rw [env_start hs hlate]; rfl : env g hg hg' 1 h 0 = _)
  have h₃ := opt_lt (g := g) (hg := hg) (hg' := hg') (h := h ++ [(0, 0)]) (h' := h ++ [(1, 0)])
    (by simp) (by simpa [hn] using hlate) (by simp [hn]) ((waited_start hn _).2 rfl)
    (fun h ↦ by simpa using (waited_start hn _).1 h)
  dsimp only at *
  rw [h₁, h₂]
  gcongr

/-- An optimal policy for environment `0` does not wait. -/
theorem best_zero_start (hπ : IsOptimal (geo g hg hg') rew (env g hg hg' 0) π)
    {h : History (Fin 2) (Fin (2 + 1))} (hs : start g hg hg' h.length = h.length + 1)
    (hlate : firstLate g ≤ h.length + 1) : π h 0 = 0 := by
  have hn := start_next hs hlate
  refine hπ.eq_zero (b := 1) ?_
  have h₁ := action_of_pure (e := 0) (by rw [env_start hs hlate]; rfl : env g hg hg' 0 h 0 = _)
  have hw : ¬ Waited g hg hg' (h ++ [(1, 0)]) := fun h ↦ by simpa using (waited_start hn _).1 h
  have hw' : ¬ Waited g hg hg' (h ++ [(1, 2)]) := fun h ↦ by simpa using (waited_start hn _).1 h
  have h₃ := opt_sub_le (g := g) (hg := hg) (hg' := hg') (h := h ++ [(0, 0)])
    (h' := h ++ [(1, 0)]) (by simp) (by simpa [hn] using hlate) (by simp [hn]) hw
  have h₄ := opt_congr (g := g) (hg := hg) (hg' := hg') (h := h ++ [(1, 2)])
    (h' := h ++ [(1, 0)]) (by simp) (fun _ ↦ iff_of_false hw' hw) 0
  have hb := coe_bonus hlate hg hg'
  have hb1 : (bonus g (h.length + 1) : ℝ≥0∞) ≤ 1 := by exact_mod_cast min_le_left _ _
  have h0 : 0 < 1 - g := by linarith
  have hg1 : (1 - g) * (bonus g (h.length + 1) : ℝ) =
      2 * (1 / (((h.length + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    rw [hb]; field_simp
  have hpos : (0 : ℝ) < 1 / (((h.length + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
  simp only [List.length_append, List.length_singleton, hn] at h₃
  rw [show h.length + 1 + 1 - (h.length + 1) = 1 by omega, pow_one] at h₃
  dsimp only at *
  rw [h₁, actionValue, env_start hs hlate, ite_eq_left ⟨rfl, rfl⟩]
  erw [Fin.sum_univ_three]
  rw [bonusLaw_one, bonusLaw_zero, bonusLaw_two]
  rw [ENNReal.toReal_sub_of_le hb1 ENNReal.one_ne_top, h₄]
  simp only [ENNReal.toReal_one, ENNReal.coe_toReal, ENNReal.toReal_zero, rew_zero, rew_two]
  nlinarith

/-- After waiting, an optimal policy for environment `1` does not take action `1`. -/
theorem best_one_pays (hπ : IsOptimal (geo g hg hg') rew (env g hg hg' 1) π)
    {h : History (Fin 2) (Fin (2 + 1))} (hlate : firstLate g ≤ start g hg hg' h.length)
    (hs : start g hg hg' h.length ≤ h.length) (hw : Waited g hg hg' h)
    (hp : Pays g hg hg' h.length) : π h 1 = 0 := by
  refine hπ.eq_zero (b := 0) ?_
  have h₁ := action_of_pure (e := 0) (by rw [env_pays hlate hs hw hp]; rfl :
    env g hg hg' 1 h 1 = _)
  have h₂ := action_of_pure (e := 1) (by rw [env_pays hlate hs hw hp]; rfl :
    env g hg hg' 1 h 0 = _)
  have h₃ := opt_append (g := g) (hg := hg) (hg' := hg') (h := h) (h' := h) rfl (fun _ ↦ Iff.rfl)
    hs 1 (1, 0) (0, 1)
  dsimp only at *
  rw [h₁, h₂, h₃, rew_zero, rew_one]
  linarith

theorem eq_pure {p : PMF (Fin 2)} (h : p 1 = 0) : p = PMF.pure 0 := by
  have h₁ := p.tsum_coe
  rw [tsum_fintype, Fin.sum_univ_two, h, add_zero] at h₁
  ext i
  fin_cases i <;> simp [h, h₁]

/-- After waiting, a policy that takes action `0` in environment `0` loses at least half a
reward. -/
theorem gap_pays {h : History (Fin 2) (Fin (2 + 1))}
    (hlate : firstLate g ≤ start g hg hg' h.length)
    (hs : start g hg hg' h.length ≤ h.length) (hw : Waited g hg hg' h)
    (hp : Pays g hg hg' h.length) (hπ : π h = PMF.pure 0) :
    (1 - g) / 2 ≤ optimalValue (geo g hg hg') rew (env g hg hg' 0) h -
      value (geo g hg hg') rew (env g hg hg' 0) π h := by
  have h₁ := action_of_pure (e := 2) (by rw [env_pays hlate hs hw hp]; rfl :
    env g hg hg' 0 h 1 = _)
  have h₂ := actionValue_le (g := g) (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 0) h 1
  have h₃ := opt_append (g := g) (hg := hg) (hg' := hg') (h := h) (h' := h) rfl (fun _ ↦ Iff.rfl)
    hs 0 (1, 2) (0, 1)
  have h₄ : value (geo g hg hg') rew (env g hg hg' 0) π h = (1 - g) * (1 / 2) +
      g * value (geo g hg hg') rew (env g hg hg' 0) π (h ++ [(0, 1)]) := by
    rw [value_of_pure hπ, env_pays hlate hs hw hp, ite_eq_left rfl, Finset.sum_eq_single 1]
    · simp [rew_one]
    · intro b _ hb
      simp [PMF.pure_apply, hb]
    · simp
  have h₅ := value_le (hg := hg) (hg' := hg') (r := rew) (env g hg hg' 0) π (h ++ [(0, 1)])
  dsimp only at *
  rw [h₁, h₃, rew_two] at h₂
  rw [h₄]
  nlinarith

end ThompsonSampling
