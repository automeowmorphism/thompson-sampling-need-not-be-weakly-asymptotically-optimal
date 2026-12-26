module

public import ThompsonSampling.Defs

/-!
# Expectations under the law of an interaction

The expectation of a function of the next `n` interactions is a finite recursion.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ThompsonSampling

variable {A E : Type} [Fintype A] [Fintype E]

/-- The probability of the next interaction, as a real number. -/
@[expose] noncomputable def prob (ν : Environment A E) (π : Policy A E) (h : History A E)
    (x : A × E) : ℝ :=
  (step ν π h x).toReal

/-- The expectation of a function of the next `n` interactions after `h`. -/
@[expose] noncomputable def expect (ν : Environment A E) (π : Policy A E) :
    ℕ → History A E → (History A E → ℝ) → ℝ
  | 0, _, F => F []
  | n + 1, h, F => ∑ x, prob ν π h x * expect ν π n (h ++ [x]) fun l ↦ F (x :: l)

omit [Fintype A] [Fintype E] in
theorem step_apply (ν : Environment A E) (π : Policy A E) (h : History A E) (a : A) (e : E) :
    step ν π h (a, e) = π h a * ν h a e := by
  classical
  rw [step, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single e]
    · simp
    · intro e' he
      rw [ite_eq_right (by simpa using he.symm)]
  · intro a' ha
    simp [PMF.map_apply, ha.symm]

omit [Fintype A] [Fintype E] in
theorem prob_nonneg (ν : Environment A E) (π : Policy A E) (h : History A E) (x : A × E) :
    0 ≤ prob ν π h x := ENNReal.toReal_nonneg

theorem sum_prob (ν : Environment A E) (π : Policy A E) (h : History A E) :
    ∑ x, prob ν π h x = 1 := by
  simp only [prob]
  rw [← ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top _ _, ← tsum_fintype (L := .unconditional _),
    PMF.tsum_coe, ENNReal.toReal_one]

theorem expect_tail (ν : Environment A E) (π : Policy A E) (n : ℕ) (h : History A E)
    (F : History A E → ℝ) :
    expect ν π (n + 1) h F =
      expect ν π n h fun l ↦ ∑ x, prob ν π (h ++ l) x * F (l ++ [x]) := by
  induction n generalizing h F with
  | zero => simp [expect]
  | succ n ih =>
    rw [expect, expect]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable [MeasurableSpace E] [MeasurableSingletonClass E]

instance (ν : Environment A E) (π : Policy A E) (h : History A E) :
    IsProbabilityMeasure (law ν π h) := by
  unfold law
  infer_instance

theorem integral_step (ν : Environment A E) (π : Policy A E) (h : History A E)
    (f : A × E → ℝ) :
    ∫ x, f x ∂(step ν π h).toMeasure = ∑ x, prob ν π h x * f x := by
  rw [PMF.integral_eq_sum]
  rfl

theorem integral_first (ν : Environment A E) (π : Policy A E) (h : History A E)
    (f : A × E → ℝ) :
    ∫ ω, f (ω 0) ∂law ν π h = ∑ x, prob ν π h x * f x := by
  rw [← integral_step]
  have h₀ : (law ν π h).map (fun ω ↦ ω 0) = (step ν π h).toMeasure := by
    unfold law
    rw [Kernel.trajMeasure]
    have h₁ : (fun ω : ℕ → A × E ↦ ω 0) =
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ A × E)) ∘
          Preorder.frestrictLe (π := fun _ ↦ A × E) 0 := by
      ext ω <;> rfl
    rw [h₁, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_comp _ _ (by fun_prop),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact (Measure.map_congr (.of_forall fun x ↦ rfl)).trans Measure.map_id
  rw [← h₀, integral_map (measurable_pi_apply 0).aemeasurable (measurable_of_finite _).aestronglyMeasurable]

theorem integral_succ (ν : Environment A E) (π : Policy A E) (h : History A E) (n : ℕ)
    (F : History A E → ℝ) :
    ∫ ω, F (List.ofFn fun j : Fin (n + 1) ↦ ω j) ∂law ν π h =
      ∫ ω, ∑ x, prob ν π (h ++ List.ofFn fun j : Fin n ↦ ω j) x *
        F ((List.ofFn fun j : Fin n ↦ ω j) ++ [x]) ∂law ν π h := by
  cases n with
  | zero =>
    simp only [List.ofFn_zero, List.append_nil, List.nil_append, integral_const, probReal_univ,
      one_smul]
    exact integral_first ν π h fun x ↦ F [x]
  | succ a =>
    let q (y : Finset.Iic a → A × E) : History A E :=
      List.ofFn fun j : Fin (a + 1) ↦ y ⟨j, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt)⟩
    have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ A × E) (μ₀ := (step ν π h).toMeasure) (a := a)
      (κ := fun n ↦ pmfKernel (fun x : ↥(Finset.Iic n) → A × E ↦
        step ν π (h ++ List.ofFn (fun j : Fin (n + 1) ↦
          x ⟨j.val, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt)⟩))))
    change (law ν π h).map _ ⊗ₘ _ = (law ν π h).map _ at key
    have h₁ : ∫ ω, F (List.ofFn fun j : Fin (a + 1 + 1) ↦ ω j) ∂law ν π h =
        ∫ z, F (q z.1 ++ [z.2]) ∂(law ν π h).map
          (fun x ↦ (Preorder.frestrictLe a x, x (a + 1))) := by
      rw [integral_map (by fun_prop) (measurable_of_finite _).aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [q]
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [h₁, ← key, Measure.integral_compProd (.of_finite),
      integral_map (by fun_prop) (measurable_of_finite _).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact integral_step ν π _ fun x ↦ F (q (Preorder.frestrictLe a ω) ++ [x])

theorem integral_law (ν : Environment A E) (π : Policy A E) (h : History A E) (n : ℕ)
    (F : History A E → ℝ) :
    ∫ ω, F (List.ofFn fun j : Fin n ↦ ω j) ∂law ν π h = expect ν π n h F := by
  induction n generalizing F with
  | zero => simp [expect]
  | succ n ih =>
    rw [integral_succ, expect_tail]
    exact ih fun l ↦ ∑ x, prob ν π (h ++ l) x * F (l ++ [x])

/-- A property of histories that every possible interaction preserves holds almost surely. -/
theorem ae_of_step (ν : Environment A E) (π : Policy A E) (p : History A E → Prop) (h₀ : p [])
    (hs : ∀ h a e, p h → π h a ≠ 0 → ν h a e ≠ 0 → p (h ++ [(a, e)])) (n : ℕ) :
    ∀ᵐ ω ∂law ν π [], p (List.ofFn fun j : Fin n ↦ ω j) := by
  classical
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    let F (l : History A E) : ℝ := if p l then 0 else 1
    have h₁ : ∫ ω, F (List.ofFn fun j : Fin (n + 1) ↦ ω j) ∂law ν π [] = 0 := by
      rw [integral_succ]
      refine integral_eq_zero_of_ae (ih.mono fun ω hω ↦ Finset.sum_eq_zero fun x _ ↦ ?_)
      obtain ⟨a, e⟩ := x
      simp only [prob, step_apply, List.nil_append, F]
      by_cases ha : π (List.ofFn fun j : Fin n ↦ ω j) a = 0
      · simp [ha]
      by_cases he : ν (List.ofFn fun j : Fin n ↦ ω j) a e = 0
      · simp [he]
      rw [ite_eq_left (hs _ a e hω ha he), mul_zero]
    have hm : Measurable fun ω : ℕ → A × E ↦ F (List.ofFn fun j : Fin (n + 1) ↦ ω j) :=
      (measurable_of_finite fun y : Fin (n + 1) → A × E ↦ F (List.ofFn y)).comp (by fun_prop)
    rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ by simp only [F]; positivity)
      (.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
        simp only [F]; split_ifs <;> simp))] at h₁
    filter_upwards [h₁] with ω hω
    by_contra hp
    simp only [F, ite_eq_right hp] at hω
    exact one_ne_zero hω

end ThompsonSampling
