module

public import ThompsonSampling.Value

/-!
# Optimal values and optimal policies

The optimal value and the optimal policies are described by the values of the single actions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ThompsonSampling

variable {A E : Type} [Fintype A] [Fintype E]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable [MeasurableSpace E] [MeasurableSingletonClass E]
variable {g : ℝ} {hg : 0 < g} {hg' : g < 1} {r : Reward E}

theorem bddAbove_value (ν : Environment A E) (h : History A E) :
    BddAbove (Set.range fun π : Policy A E ↦ value (geo g hg hg') r ν π h) :=
  ⟨1, by rintro _ ⟨π, rfl⟩; exact (value_mem ν π h).2⟩

theorem value_le (ν : Environment A E) (π : Policy A E) (h : History A E) :
    value (geo g hg hg') r ν π h ≤ optimalValue (geo g hg hg') r ν h :=
  le_ciSup (bddAbove_value ν h) π

theorem optimalValue_mem [Nonempty A] (ν : Environment A E) (h : History A E) :
    optimalValue (geo g hg hg') r ν h ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let π : Policy A E := fun _ ↦ PMF.pure a
  have : Nonempty (Policy A E) := ⟨π⟩
  exact ⟨(value_mem ν π h).1.trans (value_le ν π h), ciSup_le fun π ↦ (value_mem ν π h).2⟩

theorem optimalValue_le [Nonempty A] {ν : Environment A E} {h h' : History A E}
    (hν : ∀ l, ν (h ++ l) = ν (h' ++ l)) :
    optimalValue (geo g hg hg') r ν h ≤ optimalValue (geo g hg hg') r ν h' := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have : Nonempty (Policy A E) := ⟨fun _ ↦ PMF.pure a⟩
  refine ciSup_le fun π ↦ ?_
  rw [value_congr (π' := fun l ↦ π (h ++ l.drop h'.length)) hν fun l ↦ by simp]
  exact value_le ν _ h'

/-- The optimal value depends only on what the environment does from now on. -/
theorem optimalValue_congr [Nonempty A] {ν : Environment A E} {h h' : History A E}
    (hν : ∀ l, ν (h ++ l) = ν (h' ++ l)) :
    optimalValue (geo g hg hg') r ν h = optimalValue (geo g hg hg') r ν h' :=
  (optimalValue_le hν).antisymm (optimalValue_le fun l ↦ (hν l).symm)

/-- The value of taking `a` now and acting optimally afterwards. -/
noncomputable def actionValue (g : ℝ) (hg : 0 < g) (hg' : g < 1) (r : Reward E)
    (ν : Environment A E) (h : History A E) (a : A) : ℝ :=
  ∑ e, (ν h a e).toReal *
    ((1 - g) * (r e).val + g * optimalValue (geo g hg hg') r ν (h ++ [(a, e)]))

theorem value_le_sum (ν : Environment A E) (π : Policy A E) (h : History A E) :
    value (geo g hg hg') r ν π h ≤ ∑ a, (π h a).toReal * actionValue g hg hg' r ν h a := by
  rw [value_eq, Fintype.sum_prod_type]
  simp only [prob, step_apply, ENNReal.toReal_mul, actionValue, Finset.mul_sum, mul_assoc]
  gcongr
  exact value_le _ _ _

theorem value_of_pure {ν : Environment A E} {π : Policy A E} {h : History A E} {a : A}
    (ha : π h = PMF.pure a) :
    value (geo g hg hg') r ν π h = ∑ e, (ν h a e).toReal *
      ((1 - g) * (r e).val + g * value (geo g hg hg') r ν π (h ++ [(a, e)])) := by
  classical
  rw [value_eq, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [prob, step_apply, ha]
  · intro b _ hb
    simp [prob, step_apply, ha, PMF.pure_apply, hb]
  · simp

theorem exists_value_ge [Nonempty A] (ν : Environment A E) (h : History A E) (a : A) {δ : ℝ}
    (hδ : 0 < δ) : ∃ σ : Policy A E, σ h = PMF.pure a ∧
      actionValue g hg hg' r ν h a - δ ≤ value (geo g hg hg') r ν σ h := by
  classical
  have : Nonempty (Policy A E) := ⟨fun _ ↦ PMF.pure a⟩
  have h₁ (x : A × E) : ∃ τ : Policy A E, optimalValue (geo g hg hg') r ν (h ++ [x]) - δ <
      value (geo g hg hg') r ν τ (h ++ [x]) := exists_lt_of_lt_ciSup (sub_lt_self _ hδ)
  choose τ hτ using h₁
  let σ : Policy A E := fun l ↦
    match l[h.length]? with
    | some x => τ x l
    | none => PMF.pure a
  have hσ : σ h = PMF.pure a := by simp [σ]
  refine ⟨σ, hσ, ?_⟩
  rw [value_of_pure hσ]
  have h₂ (e : E) : optimalValue (geo g hg hg') r ν (h ++ [(a, e)]) - δ ≤
      value (geo g hg hg') r ν σ (h ++ [(a, e)]) := by
    rw [value_congr (π' := τ (a, e)) (fun l ↦ rfl) fun l ↦ by simp [σ]]
    exact (hτ (a, e)).le
  calc actionValue g hg hg' r ν h a - δ
      = ∑ e, (ν h a e).toReal *
          ((1 - g) * (r e).val + g * optimalValue (geo g hg hg') r ν (h ++ [(a, e)]) - δ) := by
        simp only [actionValue, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal,
          one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        nlinarith [h₂ e]

theorem actionValue_le [Nonempty A] (ν : Environment A E) (h : History A E) (a : A) :
    actionValue g hg hg' r ν h a ≤ optimalValue (geo g hg hg') r ν h :=
  le_of_forall_pos_sub_le fun _ hδ ↦
    let ⟨σ, _, hσ⟩ := exists_value_ge ν h a hδ
    hσ.trans (value_le ν σ h)

theorem exists_le_actionValue [Nonempty A] (ν : Environment A E) (h : History A E) :
    ∃ a, optimalValue (geo g hg hg') r ν h ≤ actionValue g hg hg' r ν h a := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun a ↦ actionValue g hg hg' r ν h a
  have : Nonempty (Policy A E) := ⟨fun _ ↦ PMF.pure a⟩
  refine ⟨a, ciSup_le fun π ↦ (value_le_sum ν π h).trans ?_⟩
  calc _ ≤ ∑ b, (π h b).toReal * actionValue g hg hg' r ν h a := by gcongr with b; exact ha b
    _ = _ := by rw [← Finset.sum_mul, sum_toReal, one_mul]

theorem iSup_eq_actionValue [Nonempty A] (ν : Environment A E) (h : History A E) (a : A) :
    (⨆ σ : {σ : Policy A E // σ h = PMF.pure a}, value (geo g hg hg') r ν σ.val h) =
      actionValue g hg hg' r ν h a := by
  have : Nonempty {σ : Policy A E // σ h = PMF.pure a} := ⟨⟨fun _ ↦ PMF.pure a, rfl⟩⟩
  refine le_antisymm (ciSup_le fun σ ↦ ?_) (le_of_forall_pos_sub_le fun δ hδ ↦ ?_)
  · rw [value_of_pure σ.2, actionValue]
    gcongr
    exact value_le _ _ _
  · obtain ⟨σ, h₁, h₂⟩ := exists_value_ge (r := r) (hg := hg) (hg' := hg') ν h a hδ
    exact h₂.trans (le_ciSup (f := fun σ : {σ : Policy A E // σ h = PMF.pure a} ↦
      value (geo g hg hg') r ν σ.val h)
      ⟨1, by rintro _ ⟨π, rfl⟩; exact (value_mem ν _ h).2⟩ ⟨σ, h₁⟩)

/-- An optimal policy never takes an action whose value is below that of another action. -/
theorem IsOptimal.eq_zero [Nonempty A] {ν : Environment A E} {π : Policy A E}
    (hπ : IsOptimal (geo g hg hg') r ν π) {h : History A E} {a b : A}
    (hab : actionValue g hg hg' r ν h a < actionValue g hg hg' r ν h b) : π h a = 0 := by
  by_contra h₀
  have h₁ := hπ h a (pos_iff_ne_zero.2 h₀)
  rw [iSup_eq_actionValue] at h₁
  exact (h₁ ▸ hab).not_ge (actionValue_le ν h b)

theorem exists_isOptimal [Nonempty A] (ν : Environment A E) :
    ∃ π : Policy A E, IsOptimal (geo g hg hg') r ν π := by
  classical
  choose b hb using exists_le_actionValue (r := r) (hg := hg) (hg' := hg') ν
  refine ⟨fun h ↦ PMF.pure (b h), fun h a ha ↦ ?_⟩
  have : a = b h := by
    by_contra hne
    simp [PMF.pure_apply, hne] at ha
  rw [iSup_eq_actionValue, this]
  exact (actionValue_le ν h _).antisymm (hb h)

end ThompsonSampling
