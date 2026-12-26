module

public import ThompsonSampling.Schedule

/-!
# The weights of Thompson sampling

How the likelihood, the posterior and the weights inside a round change with one interaction.
-/

@[expose] public section

open scoped ENNReal

namespace ThompsonSampling

variable {A E I : Type}

theorem prod_append (F : ℕ → History A E → A × E → ℝ≥0∞) (h : History A E) (x : A × E) :
    ∏ j : Fin (h ++ [x]).length, F j ((h ++ [x]).take j) ((h ++ [x]).get j) =
      (∏ j : Fin h.length, F j (h.take j) (h.get j)) * F h.length h x := by
  have hl : h.length + 1 = (h ++ [x]).length := by simp
  rw [← Fintype.prod_equiv (finCongr hl)
    (fun j ↦ F j ((h ++ [x]).take j) ((h ++ [x])[j.val]'(by rw [← hl]; exact j.isLt)))
    _ (fun j ↦ rfl), Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_castSucc, List.get_eq_getElem]
    rw [List.take_append_of_le_length j.isLt.le, List.getElem_append_left j.isLt]
  · simp

theorem likelihood_append (ν : Environment A E) (h : History A E) (a : A) (e : E) :
    likelihood ν (h ++ [(a, e)]) = likelihood ν h * ν h a e :=
  prod_append (fun _ l x ↦ ν l x.1 x.2) h (a, e)

theorem likelihood_le_one (ν : Environment A E) (h : History A E) : likelihood ν h ≤ 1 :=
  Finset.prod_le_one fun _ _ ↦ PMF.coe_le_one _ _

theorem normalizeOr_apply (p : PMF I) {f : I → ℝ≥0∞} (h₀ : tsum f ≠ 0) (h₁ : tsum f ≠ ⊤)
    (i : I) : normalizeOr p f i = f i * (tsum f)⁻¹ := by
  rw [normalizeOr, dite_eq_left ⟨h₀, h₁⟩, PMF.normalize_apply]

/-- With two environments and equal prior weights, the likelier one has at least half of the
posterior. -/
theorem half_le_posterior {M : ModelClass (Fin 2) A E} (hM : M.prior 0 = M.prior 1)
    {h : History A E} (h₀ : likelihood (M.env 0) h ≠ 0)
    (h₁ : likelihood (M.env 0) h ≤ likelihood (M.env 1) h) : 1 / 2 ≤ posterior M h 1 := by
  have hp : M.prior 1 ≠ 0 := by
    intro h
    have := M.prior.tsum_coe
    rw [tsum_fintype, Fin.sum_univ_two, hM, h] at this
    simp at this
  have hs : ∑' i, M.prior i * likelihood (M.env i) h =
      M.prior 1 * likelihood (M.env 0) h + M.prior 1 * likelihood (M.env 1) h := by
    rw [tsum_fintype, Fin.sum_univ_two, hM]
  have ht (i : Fin 2) : M.prior 1 * likelihood (M.env i) h ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (likelihood_le_one _ _))
  have h₂ : M.prior 1 * likelihood (M.env 0) h ≠ 0 := mul_ne_zero hp h₀
  rw [posterior, normalizeOr_apply _ (by rw [hs]; simp [h₂])
    (by rw [hs]; exact ENNReal.add_ne_top.2 ⟨ht 0, ht 1⟩), hs, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp [h₂])) (.inl (ENNReal.add_ne_top.2 ⟨ht 0, ht 1⟩))]
  calc 1 / 2 * (M.prior 1 * likelihood (M.env 0) h + M.prior 1 * likelihood (M.env 1) h)
      ≤ 1 / 2 * (M.prior 1 * likelihood (M.env 1) h + M.prior 1 * likelihood (M.env 1) h) := by
        gcongr
    _ = _ := by rw [← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by simp) (by simp),
        one_mul]

/-- The unnormalized weight of environment `i` in the current round. -/
noncomputable def weight [Countable I] (d : Discount) (ε : ℕ → ℝ) (M : ModelClass I A E)
    (b : I → Policy A E) (h : History A E) (i : I) : ℝ≥0∞ :=
  posterior M (h.take (lastSample d ε h.length - 1)) i * ∏ j : Fin h.length,
    if lastSample d ε h.length ≤ j.val + 1 then b i (h.take j.val) (h.get j).1 else 1

variable [Countable I] {d : Discount} {ε : ℕ → ℝ} {M : ModelClass I A E} {b : I → Policy A E}

theorem weight_append {h : History A E} (a : A) (e : E) (i : I)
    (hs : lastSample d ε (h.length + 1) = lastSample d ε h.length)
    (hs' : lastSample d ε h.length ≤ h.length + 1) :
    weight d ε M b (h ++ [(a, e)]) i = weight d ε M b h i * b i h a := by
  have hl : (h ++ [(a, e)]).length = h.length + 1 := by simp
  unfold weight
  rw [prod_append (fun j l x ↦ if lastSample d ε (h ++ [(a, e)]).length ≤ j + 1
    then b i l x.1 else 1), hl, hs, List.take_append_of_le_length (by omega),
    ite_eq_left hs', mul_assoc]

theorem weight_start {h : History A E} (hs : lastSample d ε h.length = h.length + 1) (i : I) :
    weight d ε M b h i = posterior M h i := by
  unfold weight
  rw [hs, Nat.add_sub_cancel, List.take_length, Finset.prod_eq_one, mul_one]
  intro j _
  rw [ite_eq_right (by have := j.isLt; omega)]

theorem tsum_weight_ne_top (h : History A E) : ∑' i, weight d ε M b h i ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [← (posterior M (h.take (lastSample d ε h.length - 1))).tsum_coe]
  refine tsum_le_tsum fun i ↦ mul_le_of_le_one_right' (Finset.prod_le_one fun j _ ↦ ?_)
  split_ifs
  · exact PMF.coe_le_one _ _
  · exact le_rfl

variable [Fintype A] [Fintype E] [MeasurableSpace A] [MeasurableSingletonClass A]
variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem thompson_apply {r : Reward E} (best : OptimalFamily d r M) (h : History A E)
    (h₀ : ∑' i, weight d ε M (fun i ↦ (best i).val) h i ≠ 0) (a : A) :
    thompson d ε r M best h a = (∑' i, weight d ε M (fun i ↦ (best i).val) h i)⁻¹ *
      ∑' i, weight d ε M (fun i ↦ (best i).val) h i * (best i).val h a := by
  change PMF.bind (normalizeOr _ (weight d ε M (fun i ↦ (best i).val) h)) _ a = _
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [normalizeOr_apply _ h₀ (tsum_weight_ne_top h)]
  ring

end ThompsonSampling
