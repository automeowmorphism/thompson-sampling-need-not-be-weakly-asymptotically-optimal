module

public import ThompsonSampling.Best
public import ThompsonSampling.Weights

/-!
# Thompson sampling in the two environments

Whoever has waited in a late round has sampled environment `1`. As long as trying has never paid,
environment `1` keeps at least half of the posterior.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ThompsonSampling

variable {g : ℝ} {hg : 0 < g} {hg' : g < 1}

theorem env_injective : Function.Injective (env g hg hg') := by
  have key : env g hg hg' 0 ≠ env g hg hg' 1 := by
    intro h
    obtain ⟨n, hn, hs⟩ := exists_start (hg := hg) (hg' := hg') (firstLate g)
    have h₁ := congrFun (congrFun h (List.replicate n (0, 0))) 1
    rw [env_start (by simpa using hs) (by simp; omega),
      env_start (by simpa using hs) (by simp; omega), ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_right (by simp)] at h₁
    have h₂ := congrArg (fun p : PMF (Fin (2 + 1)) ↦ p 2) h₁
    simp only [bonusLaw_two, PMF.pure_apply] at h₂
    have h₃ := coe_bonus (g := g) (s := n + 1) (by omega) hg hg'
    have h₄ : bonus g (n + 1) = 0 := by simpa using h₂
    rw [h₄] at h₃
    have h₅ : 0 < 1 - g := by linarith
    have h₆ : (0 : ℝ) < 2 / ((1 - g) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by positivity
    rw [← h₃] at h₆
    simp at h₆
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij key | exact absurd hij.symm key

variable (g hg hg') in
/-- The class of the two environments, with equal prior weights. -/
noncomputable def cls : ModelClass (Fin 2) (Fin 2) (Fin (2 + 1)) :=
  ⟨⟨env g hg hg', env_injective⟩,
    PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])⟩

variable (best : OptimalFamily (geo g hg hg') rew (cls g hg hg'))

local notation "T" => thompson (geo g hg hg') eps rew (cls g hg hg') best
local notation "W" => weight (geo g hg hg') eps (cls g hg hg') (fun i ↦ Subtype.val (best i))

/-- Waiting in a late round is only possible after sampling environment `1`. -/
def Committed (h : History (Fin 2) (Fin (2 + 1))) : Prop :=
  firstLate g ≤ start g hg hg' h.length → start g hg hg' h.length ≤ h.length →
    Waited g hg hg' h → W h 0 = 0 ∧ W h 1 ≠ 0

theorem weight_ne_top (h : History (Fin 2) (Fin (2 + 1))) (i : Fin 2) : W h i ≠ ⊤ :=
  ne_top_of_le_ne_top (tsum_weight_ne_top h) (le_tsum _ i)

theorem thompson_eq_best {h : History (Fin 2) (Fin (2 + 1))} (h₀ : W h 0 = 0) (h₁ : W h 1 ≠ 0) :
    T h = (best 1).val h := by
  ext a
  rw [thompson_apply best h (by rw [tsum_fintype, Fin.sum_univ_two, h₀, zero_add]; exact h₁),
    tsum_fintype, tsum_fintype, Fin.sum_univ_two, Fin.sum_univ_two, h₀, zero_add, zero_mul,
    zero_add, ← mul_assoc, ENNReal.inv_mul_cancel h₁ (weight_ne_top best h 1), one_mul]

theorem thompson_start {h : History (Fin 2) (Fin (2 + 1))}
    (hs : start g hg hg' h.length = h.length + 1) (a : Fin 2) :
    T h a = posterior (cls g hg hg') h 0 * (best 0).val h a +
      posterior (cls g hg hg') h 1 * (best 1).val h a := by
  have h₁ : ∑' i, W h i = 1 := by
    simp only [weight_start hs]
    exact PMF.tsum_coe _
  rw [thompson_apply best h (by rw [h₁]; exact one_ne_zero), h₁, inv_one, one_mul, tsum_fintype,
    Fin.sum_univ_two, weight_start hs, weight_start hs]

theorem committed_append {h : History (Fin 2) (Fin (2 + 1))} (hh : Committed best h) {a : Fin 2}
    (e : Fin (2 + 1)) (ha : T h a ≠ 0) : Committed best (h ++ [(a, e)]) := by
  intro hlate hs hw
  rw [List.length_append, List.length_singleton] at hlate hs
  have hss : start g hg hg' (h.length + 1) = start g hg hg' h.length := start_eq (Nat.le_succ _) hs
  have hb := (start_bounds (hg := hg) (hg' := hg') h.length).2.1
  rw [weight_append a e 0 hss hb, weight_append a e 1 hss hb]
  by_cases h₁ : start g hg hg' h.length = h.length + 1
  · obtain rfl : a = 0 := (waited_start (hss.trans h₁) _).1 hw
    have h₂ := best_zero_start (best 0).2 h₁ (by omega)
    rw [thompson_start best h₁, h₂, mul_zero, zero_add] at ha
    exact ⟨by rw [h₂, mul_zero], by rwa [weight_start h₁]⟩
  · obtain ⟨h₂, h₃⟩ := hh (hss ▸ hlate) (by omega)
      ((waited_append _ (by simp only [List.length_append, List.length_singleton]; omega)).1 hw)
    rw [thompson_eq_best best h₂ h₃] at ha
    exact ⟨by rw [h₂, zero_mul], mul_ne_zero h₃ ha⟩

variable (g hg hg') in
/-- Trying has paid in some late round. -/
def Lucky (h : History (Fin 2) (Fin (2 + 1))) : Prop :=
  ∃ j, firstLate g ≤ j + 1 ∧ start g hg hg' j = j + 1 ∧ (h[j]?).map Prod.snd = some 2

theorem lucky_append (h : History (Fin 2) (Fin (2 + 1))) (x : Fin 2 × Fin (2 + 1)) :
    Lucky g hg hg' (h ++ [x]) ↔ Lucky g hg hg' h ∨
      (firstLate g ≤ h.length + 1 ∧ start g hg hg' h.length = h.length + 1 ∧ x.2 = 2) := by
  constructor
  · rintro ⟨j, h₁, h₂, h₃⟩
    rcases lt_trichotomy j h.length with hj | rfl | hj
    · rw [List.getElem?_append_left hj] at h₃
      exact .inl ⟨j, h₁, h₂, h₃⟩
    · exact .inr ⟨h₁, h₂, by simpa using h₃⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at h₃
      simp at h₃
  · rintro (⟨j, h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · have hj : j < h.length := by
        by_contra hj
        rw [List.getElem?_eq_none (by omega)] at h₃
        simp at h₃
      exact ⟨j, h₁, h₂, by rwa [List.getElem?_append_left hj]⟩
    · exact ⟨h.length, h₁, h₂, by simp [h₃]⟩

/-- What holds for every history that Thompson sampling can produce in environment `0`. -/
def Inv (h : History (Fin 2) (Fin (2 + 1))) : Prop :=
  Committed best h ∧ (¬ Lucky g hg hg' h → likelihood (env g hg hg' 0) h ≠ 0 ∧
    likelihood (env g hg hg' 0) h ≤ likelihood (env g hg hg' 1) h)

theorem env_le {h : History (Fin 2) (Fin (2 + 1))} (hh : Committed best h) {a : Fin 2}
    {e : Fin (2 + 1)} (ha : T h a ≠ 0) (hx : ¬ Lucky g hg hg' (h ++ [(a, e)])) :
    env g hg hg' 0 h a e ≤ env g hg hg' 1 h a e := by
  rw [lucky_append, not_or] at hx
  have hb := (start_bounds (hg := hg) (hg' := hg') h.length).2.1
  by_cases hlate : firstLate g ≤ start g hg hg' h.length
  swap
  · rw [env, env, ite_eq_left (by omega), ite_eq_left (by omega)]
  by_cases h₁ : start g hg hg' h.length = h.length + 1
  · rw [env_start h₁ (by omega), env_start h₁ (by omega), ite_eq_right (c := (1 : Fin 2) = 0 ∧ _)
      (by simp)]
    split_ifs with h₂
    · have he : e ≠ 2 := fun he ↦ hx.2 ⟨by omega, h₁, he⟩
      fin_cases e
      · exact (PMF.coe_le_one _ _).trans (by simp)
      · exact zero_le
      · exact absurd rfl he
    · exact le_rfl
  · by_cases h₂ : Waited g hg hg' h ∧ Pays g hg hg' h.length
    · obtain ⟨h₃, h₄⟩ := hh hlate (by omega) h₂.1
      rw [thompson_eq_best best h₃ h₄] at ha
      have h₅ := best_one_pays (best 1).2 hlate (by omega) h₂.1 h₂.2
      have h₆ : a = 0 := by
        fin_cases a
        · rfl
        · exact absurd h₅ ha
      rw [env_pays hlate (by omega) h₂.1 h₂.2, env_pays hlate (by omega) h₂.1 h₂.2,
        ite_eq_left h₆, ite_eq_left h₆]
    · rw [env_idle (by omega) h₂, env_idle (by omega) h₂]

theorem inv_append (h : History (Fin 2) (Fin (2 + 1))) (a : Fin 2) (e : Fin (2 + 1))
    (hh : Inv best h) (ha : T h a ≠ 0) (he : env g hg hg' 0 h a e ≠ 0) :
    Inv best (h ++ [(a, e)]) := by
  refine ⟨committed_append best hh.1 e ha, fun hx ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hh.2 fun h₁ ↦ hx ((lucky_append h _).2 (.inl h₁))
  rw [likelihood_append, likelihood_append]
  exact ⟨mul_ne_zero h₁ he, mul_le_mul' h₂ (env_le best hh.1 ha hx)⟩

theorem inv_nil : Inv best [] := by
  refine ⟨fun _ hs ↦ ?_, fun _ ↦ by simp [likelihood]⟩
  have := (start_bounds (hg := hg) (hg' := hg') 0).1
  exact absurd hs (by simp only [List.length_nil]; omega)

theorem ae_inv (n : ℕ) :
    ∀ᵐ ω ∂law (env g hg hg' 0) T [], Inv best (List.ofFn fun j : Fin n ↦ ω j) :=
  ae_of_step _ _ _ (inv_nil best) (inv_append best) n

/-- As long as trying has never paid, Thompson sampling waits with probability at least `1 / 2`. -/
theorem half_le_thompson {h : History (Fin 2) (Fin (2 + 1))} (hh : Inv best h)
    (hx : ¬ Lucky g hg hg' h) (hs : start g hg hg' h.length = h.length + 1)
    (hlate : firstLate g ≤ h.length + 1) : 1 / 2 ≤ T h 0 := by
  obtain ⟨h₁, h₂⟩ := hh.2 hx
  rw [thompson_start best hs, eq_pure (best_one_start (best 1).2 hs hlate), PMF.pure_apply,
    ite_eq_left rfl, mul_one]
  exact (half_le_posterior (M := cls g hg hg') (by simp [cls]) h₁ h₂).trans le_add_self

end ThompsonSampling
