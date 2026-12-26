module

public import ThompsonSampling.Defs

/-!
# The resampling times for geometric discounting

A round that starts at time `s` has length `len g s`, with `g ^ len g s ≤ (s + 1) ^ (-4)`.
-/

public section

open Filter
open scoped Topology

namespace ThompsonSampling

/-- The geometric discount. -/
@[expose] def geo (g : ℝ) (hg : 0 < g) (hg' : g < 1) : Discount :=
  ⟨fun t ↦ g ^ t, fun t ↦ pow_nonneg hg.le t, summable_geometric_of_lt_one hg.le hg'⟩

/-- The sequence of the theorem. -/
@[expose] noncomputable def eps (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1) ^ 4

variable {g : ℝ} {hg : 0 < g} {hg' : g < 1}

theorem Γ_geo (t : ℕ) : Γ (geo g hg hg') t = g ^ t * (1 - g)⁻¹ := by
  simp only [Γ, geo, pow_add]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hg.le hg']

/-- The length of a round that starts at time `s`. -/
@[expose] noncomputable def len (g : ℝ) (hg : 0 < g) (hg' : g < 1) (s : ℕ) : ℕ :=
  max 1 (horizon (geo g hg hg') s (eps s))

/-- The last resampling time after `n` interactions. -/
@[expose] noncomputable def start (g : ℝ) (hg : 0 < g) (hg' : g < 1) (n : ℕ) : ℕ :=
  lastSample (geo g hg hg') eps n

theorem pow_len_le (s : ℕ) : g ^ len g hg hg' s ≤ eps s := by
  have hpos : 0 < eps s := by unfold eps; positivity
  have hset : {k : ℕ | Γ (geo g hg hg') (s + k) / Γ (geo g hg hg') s ≤ eps s} =
      {k : ℕ | g ^ k ≤ eps s} := by
    ext k
    have : (1 - g)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    have : g ^ s ≠ 0 := by positivity
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Γ_geo, Γ_geo, pow_add]
    rw [show g ^ s * g ^ k * (1 - g)⁻¹ / (g ^ s * (1 - g)⁻¹) = g ^ k by field_simp]
  have hmem : g ^ horizon (geo g hg hg') s (eps s) ≤ eps s := by
    have := Nat.sInf_mem (s := {k : ℕ | g ^ k ≤ eps s})
      ((exists_pow_lt_of_lt_one hpos hg').imp fun _ h ↦ h.le)
    rw [horizon, hset]
    exact this
  exact (pow_le_pow_of_le_one hg.le hg'.le (le_max_right _ _)).trans hmem

theorem one_le_len (s : ℕ) : 1 ≤ len g hg hg' s := le_max_left _ _

theorem start_zero : start g hg hg' 0 = 1 := rfl

theorem start_succ (n : ℕ) : start g hg hg' (n + 1) =
    if n + 2 = start g hg hg' n + len g hg hg' (start g hg hg' n) then n + 2
    else start g hg hg' n := rfl

theorem start_bounds (n : ℕ) : 1 ≤ start g hg hg' n ∧ start g hg hg' n ≤ n + 1 ∧
    n + 1 < start g hg hg' n + len g hg hg' (start g hg hg' n) := by
  induction n with
  | zero =>
    have := one_le_len (hg := hg) (hg' := hg') 1
    rw [start_zero]; omega
  | succ n ih =>
    rw [start_succ]
    split_ifs with h
    · have := one_le_len (hg := hg) (hg' := hg') (n + 2)
      omega
    · omega

/-- From any time on there is another resampling time. -/
theorem exists_start (n : ℕ) : ∃ m ≥ n, start g hg hg' m = m + 1 := by
  have key (k : ℕ) : ∀ n, start g hg hg' n + len g hg hg' (start g hg hg' n) = n + 1 + k →
      ∃ m ≥ n, start g hg hg' m = m + 1 := by
    induction k with
    | zero => intro n h; have := start_bounds (hg := hg) (hg' := hg') n; omega
    | succ k ih =>
      intro n h
      by_cases h' : n + 2 = start g hg hg' n + len g hg hg' (start g hg hg' n)
      · exact ⟨n + 1, by omega, by rw [start_succ, ite_eq_left h']⟩
      · have := start_succ (hg := hg) (hg' := hg') n
        rw [ite_eq_right h'] at this
        obtain ⟨m, hm, h⟩ := ih (n + 1) (by rw [this]; omega)
        exact ⟨m, by omega, h⟩
  have := start_bounds (hg := hg) (hg' := hg') n
  exact key (start g hg hg' n + len g hg hg' (start g hg hg' n) - (n + 1)) n (by omega)

/-- A sequence that is at least `c` in the second half of every late round does not have
averages that tend to zero. -/
theorem not_tendsto_average {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hx : ∀ n, 0 ≤ x n) {s₀ : ℕ}
    (hlen : ∀ s ≥ s₀, 2 ≤ len g hg hg' s)
    (h : ∀ n, s₀ ≤ start g hg hg' n →
      len g hg hg' (start g hg hg' n) ≤ 2 * (n + 1 - start g hg hg' n) → c ≤ x n) :
    ¬ Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), x k) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  classical
  set S := start g hg hg' with hS
  set L := len g hg hg' with hL
  let late (n : ℕ) : Prop := s₀ ≤ S n ∧ L (S n) ≤ 2 * (n + 1 - S n)
  let cnt (n : ℕ) : ℕ := ((Finset.range n).filter late).card
  have hcnt (n : ℕ) : cnt (n + 1) = cnt n + if late n then 1 else 0 := by
    simp only [cnt, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  obtain ⟨n₀, hn₀, hsn₀⟩ := exists_start (hg := hg) (hg' := hg') s₀
  have hinv (n : ℕ) (hn : n₀ ≤ n) :
      s₀ ≤ S n ∧ S n + 3 * (n + 1 - S n - (L (S n) + 1) / 2) ≤ 3 * cnt n + (n₀ + 1) := by
    induction n, hn using Nat.le_induction with
    | base => rw [hS, hsn₀]; omega
    | succ n hn ih =>
      obtain ⟨h₁, h₂⟩ := ih
      have hb := start_bounds (hg := hg) (hg' := hg') n
      have hl := hlen _ h₁
      have hss := start_succ (hg := hg) (hg' := hg') n
      rw [← hS, ← hL] at hss hb
      rw [hcnt]
      have hlate : late n ↔ L (S n) ≤ 2 * (n + 1 - S n) := ⟨fun h ↦ h.2, fun h ↦ ⟨h₁, h⟩⟩
      simp only [hlate]
      split_ifs at hss with h' <;> rw [hss] <;> split_ifs <;> omega
  have hsum (n : ℕ) : c * cnt n ≤ ∑ k ∈ Finset.range n, x k := by
    calc c * cnt n = ∑ k ∈ (Finset.range n).filter late, c := by simp [cnt, mul_comm]
      _ ≤ ∑ k ∈ (Finset.range n).filter late, x k :=
        Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_filter.1 hk).2.1 (Finset.mem_filter.1 hk).2.2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ hx k
  intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (show (0 : ℝ) < c / 6 by positivity))
  obtain ⟨m, hm, hsm⟩ := exists_start (hg := hg) (hg' := hg') (N + 2 * n₀ + 2)
  have h₁ := (hinv m (by omega)).2
  rw [hS, hsm] at h₁
  have h₂ := hN m (by omega)
  rw [div_lt_iff₀ (by positivity)] at h₂
  have h₃ := hsum (m + 1)
  have h₄ : ((m : ℝ) + 1) ≤ 6 * cnt (m + 1) := by
    have : cnt m ≤ cnt (m + 1) := by rw [hcnt]; omega
    have : m + 1 ≤ 6 * cnt (m + 1) := by omega
    exact_mod_cast this
  nlinarith

end ThompsonSampling
