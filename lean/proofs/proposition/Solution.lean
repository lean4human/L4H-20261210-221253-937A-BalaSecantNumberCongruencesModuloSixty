import Target

open scoped BigOperators

private def SecantMod.step (f : ZMod 4 → ZMod 60) (k : ZMod 4) : ZMod 60 :=
  f k + f (k + 1)

private def SecantMod.shift : ℕ → (ZMod 4 → ZMod 60) → (ZMod 4 → ZMod 60)
  | 0, f => f
  | t + 1, f => shift t (step f)

private def SecantMod.weighted (n : ℕ) (f : ZMod 4 → ZMod 60) : ZMod 60 :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod 60) * f (k : ZMod 4)

private theorem SecantMod.weighted_succ (n : ℕ) (f : ZMod 4 → ZMod 60) :
    weighted (n + 1) f = weighted n (step f) := by
  have htop : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
  unfold weighted
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, one_mul,
    Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have htail :
      (∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ZMod 60) * f (↑k + 1))
        + f 0 = ∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod 60) * f ↑k := by
    calc
      _ = ∑ k ∈ Finset.range (n + 2), (n.choose k : ZMod 60) * f ↑k := by
        symm
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_succ, Nat.choose_zero_right, Nat.cast_zero,
          zero_add, one_mul]
      _ = _ := by rw [Finset.sum_range_succ, htop, Nat.cast_zero, zero_mul, add_zero]
  rw [add_assoc, htail]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp [step, mul_add, add_comm]

private theorem SecantMod.weighted_shift (n t : ℕ) (f : ZMod 4 → ZMod 60) :
    weighted (n + t) f = weighted n (shift t f) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, weighted_succ, ih, shift]

private def SecantMod.oddWeight (k : ZMod 4) : ZMod 60 :=
  if k = 0 then 1 else if k = 2 then -5 else 0

private def SecantMod.evenWeight (k : ZMod 4) : ZMod 60 :=
  if k = 0 then 5 else if k = 2 then -1 else 0

private theorem SecantMod.weight_period (n : ℕ) (f : ZMod 4 → ZMod 60)
    (h : shift 8 f = shift 4 f) :
    weighted (n + 8) f = weighted (n + 4) f := by
  rw [weighted_shift, weighted_shift, h]

private theorem SecantMod.weight_odd (q : ℕ) : weighted (4 * q + 2) oddWeight = -4 := by
  have h : shift 8 oddWeight = shift 4 oddWeight := by
    funext k
    fin_cases k <;> decide
  cases q with
  | zero => rw [show 4 * 0 + 2 = 0 + 2 by decide, weighted_shift]; decide
  | succ q =>
    induction q with
    | zero => rw [show 4 * (0 + 1) + 2 = 0 + 6 by decide, weighted_shift]; decide
    | succ q ih =>
      rw [show 4 * (q + 1 + 1) + 2 = (4 * q + 2) + 8 by omega,
        weight_period _ _ h]
      exact ih

private theorem SecantMod.weight_even (q : ℕ) : weighted (4 * q + 4) evenWeight = 4 := by
  have h : shift 8 evenWeight = shift 4 evenWeight := by
    funext k
    fin_cases k <;> decide
  induction q with
  | zero => rw [show 4 * 0 + 4 = 0 + 4 by decide, weighted_shift]; decide
  | succ q ih =>
    rw [show 4 * (q + 1) + 4 = 4 * q + 8 by omega, weight_period _ _ h]
    exact ih

private def SecantMod.residue (n : ℕ) : ZMod 60 :=
  if n % 2 = 0 then 5 else 1

private def SecantMod.candidate (n : ℕ) : ZMod 60 :=
  if n = 0 then 1 else residue n

private def SecantMod.weight (m : ℕ) : ZMod 4 → ZMod 60 :=
  if m % 2 = 0 then evenWeight else oddWeight

private theorem SecantMod.sign (j : ℕ) :
    (-1 : ZMod 60) ^ j = if j % 2 = 0 then 1 else -1 := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]

private theorem SecantMod.weight_value (m j : ℕ) (hj : j ≤ m) :
    weight m (↑(2 * j : ℕ) : ZMod 4) = (-1 : ZMod 60) ^ j * residue (m - j) := by
  have castEven (h : j % 2 = 0) : (↑(2 * j : ℕ) : ZMod 4) = 0 := by
    exact (ZMod.natCast_eq_natCast_iff' (2 * j) 0 4).2 (by omega)
  have castOdd (h : j % 2 ≠ 0) : (↑(2 * j : ℕ) : ZMod 4) = 2 := by
    exact (ZMod.natCast_eq_natCast_iff' (2 * j) 2 4).2 (by omega)
  have two_ne_zero : (2 : ZMod 4) ≠ 0 := by decide
  rw [sign]
  by_cases hm : m % 2 = 0 <;> by_cases hj' : j % 2 = 0
  · rw [castEven hj']
    have h : (m - j) % 2 = 0 := by omega
    simp [weight, residue, evenWeight, hm, hj', h]
  · rw [castOdd hj']
    have h : (m - j) % 2 ≠ 0 := by omega
    simp [weight, residue, evenWeight, hm, hj', h, two_ne_zero]
  · rw [castEven hj']
    have h : (m - j) % 2 ≠ 0 := by omega
    simp [weight, residue, oddWeight, hm, hj', h]
  · rw [castOdd hj']
    have h : (m - j) % 2 = 0 := by omega
    simp [weight, residue, oddWeight, hm, hj', h, two_ne_zero]

private theorem SecantMod.weight_zero_on_odd (m j : ℕ) :
    weight m (↑(2 * j + 1 : ℕ) : ZMod 4) = 0 := by
  have hnz : (↑(2 * j + 1 : ℕ) : ZMod 4) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' (2 * j + 1) 0 4).1 h
    omega
  have hnt : (↑(2 * j + 1 : ℕ) : ZMod 4) ≠ 2 := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' (2 * j + 1) 2 4).1 h
    omega
  by_cases hm : m % 2 = 0 <;>
    simp only [weight, hm, evenWeight, oddWeight, hnz, hnt, ite_true, ite_false]

private theorem SecantMod.sum_even (g : ℕ → ZMod 60) (hg : ∀ j, g (2 * j + 1) = 0)
    (m : ℕ) : (∑ k ∈ Finset.range (2 * m + 1), g k) =
      ∑ j ∈ Finset.range (m + 1), g (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega,
      Finset.sum_range_succ (n := 2 * m + 1 + 1),
      Finset.sum_range_succ (n := 2 * m + 1), hg, add_zero, ih,
      Finset.sum_range_succ (n := m + 1)]
    rfl

private theorem SecantMod.weight_total (m : ℕ) (hm : 0 < m) :
    weighted (2 * m) (weight m) = (-1 : ZMod 60) ^ m * 4 := by
  rw [sign]
  by_cases h : m % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * (q + 1) := ⟨m / 2 - 1, by omega⟩
    rw [weight, ite_eq_left h, ite_eq_left h, one_mul,
      show 2 * (2 * (q + 1)) = 4 * q + 4 by omega, weight_even]
  · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
    rw [weight, ite_eq_right h, ite_eq_right h, neg_one_mul,
      show 2 * (2 * q + 1) = 4 * q + 2 by omega, weight_odd]

private theorem SecantMod.convolution (m : ℕ) (hm : 0 < m) :
    (∑ j ∈ Finset.range (m + 1),
      (-1 : ZMod 60) ^ j * ((2 * m).choose (2 * j) : ZMod 60) * candidate (m - j)) = 0 := by
  have htotal := weight_total m hm
  unfold weighted at htotal
  rw [sum_even (fun k => ((2 * m).choose k : ZMod 60) * weight m (k : ZMod 4))
    (fun j => by rw [weight_zero_on_odd, mul_zero]) m] at htotal
  rw [Finset.sum_range_succ] at htotal ⊢
  rw [Nat.choose_self, Nat.cast_one, one_mul, weight_value m m le_rfl,
    Nat.sub_self, show residue 0 = 5 by decide] at htotal
  rw [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
    show candidate 0 = 1 by decide, mul_one]
  have heq :
      (∑ j ∈ Finset.range m, (-1 : ZMod 60) ^ j *
        ((2 * m).choose (2 * j) : ZMod 60) * candidate (m - j)) =
      ∑ j ∈ Finset.range m, ((2 * m).choose (2 * j) : ZMod 60) * weight m ↑(2 * j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    rw [weight_value m j hlt.le, candidate, ite_eq_right (by omega)]
    ring
  rw [heq]
  linear_combination htotal

private theorem SecantMod.candidate_succ (n : ℕ) :
    candidate (n + 1) = ∑ j : Fin (n + 1),
      (-1 : ZMod 60) ^ (j.val + 2) *
        ((2 * (n + 1)).choose (2 * (j.val + 1)) : ZMod 60) * candidate (n - j.val) := by
  rw [Finset.sum_fin_eq_sum_range]
  have h := convolution (n + 1) (Nat.succ_pos n)
  rw [Finset.sum_range_succ'] at h
  simp only [pow_zero, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at h
  calc
    candidate (n + 1) = -(∑ j ∈ Finset.range (n + 1), (-1 : ZMod 60) ^ (j + 1) *
        ((2 * (n + 1)).choose (2 * (j + 1)) : ZMod 60) * candidate (n - j)) := by
      exact eq_neg_of_add_eq_zero_right h
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [dite_eq_left (Finset.mem_range.mp hj)]
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
      ring

theorem wishpool_solution : wishpool_target_prop := by
  intro a ha hrec
  have hcast (n : ℕ) : (a n : ZMod 60) = SecantMod.candidate n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [ha]; rfl
      | succ n =>
        rw [hrec, SecantMod.candidate_succ]
        push_cast
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih (n - j.val) (by omega)]
  constructor
  · intro n hn
    have heq : (a (2 * n) : ZMod 60) = ((5 : ℤ) : ZMod 60) := by
      rw [hcast, SecantMod.candidate, ite_eq_right (by omega), SecantMod.residue,
        ite_eq_left (by omega)]
      rfl
    simpa using (ZMod.intCast_eq_intCast_iff' (a (2 * n)) 5 60).1 heq
  · intro n
    have heq : (a (2 * n + 1) : ZMod 60) = ((1 : ℤ) : ZMod 60) := by
      rw [hcast, SecantMod.candidate, ite_eq_right (by omega), SecantMod.residue,
        ite_eq_right (by omega)]
      rfl
    simpa using (ZMod.intCast_eq_intCast_iff' (a (2 * n + 1)) 1 60).1 heq
