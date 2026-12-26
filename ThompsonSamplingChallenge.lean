module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Classical

namespace ThompsonSampling

abbrev History (A E : Type) := List (A × E)

abbrev Policy (A E : Type) := History A E → PMF A

abbrev Environment (A E : Type) := History A E → A → PMF E

abbrev Reward (E : Type) := E → Set.Icc (0 : ℝ) 1

/-- Time starts at one. The entry at zero is unused. -/
structure Discount where
  γ : ℕ → ℝ
  nonneg : ∀ t, 0 ≤ γ t
  summable : Summable γ

/-- The discount mass remaining at time t. -/
def Γ (d : Discount) (t : ℕ) : ℝ :=
  ∑' k : ℕ, d.γ (t + k)

/-- The least number of steps leaving at most ε of the remaining mass. -/
def horizon (d : Discount) (t : ℕ) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | Γ d (t + k) / Γ d t ≤ ε}

/-- The last sampling time after n completed interactions.
A zero horizon is treated as one step. -/
def lastSample (d : Discount) (ε : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let s := lastSample d ε n
    if n + 2 = s + max 1 (horizon d s (ε s)) then n + 2 else s

/-- A countable class indexed without repetitions, with its prior. -/
structure ModelClass (I A E : Type) [Countable I] where
  env : I ↪ Environment A E
  prior : PMF I

section Process

variable {X Y : Type}
variable [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
variable [MeasurableSpace Y]

/-- A family of discrete distributions as a probability kernel. -/
def pmfKernel (p : X → PMF Y) : Kernel X Y where
  toFun := fun x ↦ (p x).toMeasure
  measurable' := measurable_of_countable _

instance (p : X → PMF Y) : IsMarkovKernel (pmfKernel p) where
  isProbabilityMeasure := fun x ↦ PMF.toMeasure.isProbabilityMeasure (p x)

end Process

variable {A E I : Type}

/-- Draw an action and then its percept. -/
def step (ν : Environment A E) (π : Policy A E)
    (h : History A E) : PMF (A × E) :=
  PMF.bind (π h) (fun a ↦
    PMF.map (fun e ↦ (a, e)) (ν h a))

variable [Fintype A] [Fintype E]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Law of the future after h. Coordinate zero is the next interaction.
The empty history gives the law of the whole infinite interaction. -/
def law (ν : Environment A E) (π : Policy A E)
    (h : History A E) : Measure (ℕ → A × E) :=
  Kernel.trajMeasure (X := fun _ ↦ A × E)
    (step ν π h).toMeasure
    (fun n ↦
      pmfKernel (fun x : ↥(Finset.Iic n) → A × E ↦
        step ν π (h ++ List.ofFn (fun j : Fin (n + 1) ↦
          x ⟨j.val, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt)⟩))))

/-- Normalized expected discounted reward from h, including null histories.
The value is zero when no discount mass remains. -/
def value (d : Discount) (r : Reward E)
    (ν : Environment A E) (π : Policy A E)
    (h : History A E) : ℝ :=
  let t := h.length + 1
  if Γ d t = 0 then 0
  else
    (∫ ω, (∑' k : ℕ, d.γ (t + k) * (r (ω k).2).val)
      ∂(law ν π h)) / Γ d t

/-- The supremum over all policies. -/
def optimalValue (d : Discount) (r : Reward E)
    (ν : Environment A E) (h : History A E) : ℝ :=
  ⨆ π : Policy A E, value d r ν π h

/-- Every supported action attains the optimal value at every history. -/
def IsOptimal (d : Discount) (r : Reward E)
    (ν : Environment A E) (π : Policy A E) : Prop :=
  ∀ (h : History A E) (a : A), 0 < π h a →
    (⨆ σ : {σ : Policy A E // σ h = PMF.pure a},
      value d r ν σ.val h) = optimalValue d r ν h

variable [Countable I]

/-- One optimal policy for each environment. -/
abbrev OptimalFamily (d : Discount) (r : Reward E)
    (M : ModelClass I A E) :=
  (i : I) → {π : Policy A E // IsOptimal d r (M.env i) π}

/-- Probability of the percept sequence given the recorded actions. -/
def likelihood (ν : Environment A E) (h : History A E) : ℝ≥0∞ :=
  ∏ j : Fin h.length,
    ν (h.take j.val) (h.get j).1 (h.get j).2

/-- Normalize weights, using p when normalization is undefined. -/
def normalizeOr (p : PMF I) (f : I → ℝ≥0∞) : PMF I :=
  if hf : tsum f ≠ 0 ∧ tsum f ≠ ⊤ then
    PMF.normalize f hf.1 hf.2
  else p

/-- The Bayesian posterior, with the prior as default on null histories. -/
def posterior (M : ModelClass I A E) (h : History A E) : PMF I :=
  normalizeOr M.prior
    (fun i ↦ M.prior i * likelihood (M.env i) h)

/-- Thompson sampling as a behavioral policy.
Within a sampling period, update the sampled model's weights by
the probabilities of the actions already taken in that period. -/
def thompson (d : Discount) (ε : ℕ → ℝ) (r : Reward E)
    (M : ModelClass I A E) (best : OptimalFamily d r M) :
    Policy A E :=
  fun h ↦
    let s := lastSample d ε h.length
    let p := posterior M (h.take (s - 1))
    let q := normalizeOr p (fun i ↦
      p i * ∏ j : Fin h.length,
        if s ≤ j.val + 1 then
          (best i).val (h.take j.val) (h.get j).1
        else 1)
    PMF.bind q (fun i ↦ (best i).val h)

/-- The value gap at time n + 1 on an infinite history. -/
def gap (d : Discount) (r : Reward E)
    (ν : Environment A E) (π : Policy A E)
    (ω : ℕ → A × E) (n : ℕ) : ℝ :=
  let h := List.ofFn (fun j : Fin n ↦ ω j.val)
  optimalValue d r ν h - value d r ν π h

/-- Almost sure convergence of the Cesàro averages in every environment. -/
def WeaklyAsymptoticallyOptimal (d : Discount) (r : Reward E)
    (M : ModelClass I A E) (π : Policy A E) : Prop :=
  ∀ i : I, ∀ᵐ ω ∂(law (M.env i) π []),
    Tendsto
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), gap d r (M.env i) π ω k) /
          ((n : ℝ) + 1))
      atTop (𝓝 0)

/-- Convergence of the expected value gap in every environment. -/
def AsymptoticallyOptimalInMean (d : Discount) (r : Reward E)
    (M : ModelClass I A E) (π : Policy A E) : Prop :=
  ∀ i : I,
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, gap d r (M.env i) π ω n ∂(law (M.env i) π []))
      atTop (𝓝 0)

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
  sorry

end ThompsonSampling
