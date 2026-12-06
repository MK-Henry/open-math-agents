import OMAReductions.R_oeis_a179536_R1_H1_R1
import Mathlib

-- Step oeis-a179536.R1.H1.R1.H1 of reduction oeis-a179536.R1.H1.R1 (part 1 of Sun's A179536 conjecture).
-- Credit: @MK-Henry
-- Block A: with p = 2m + 1, h(X) = sum_k C(m,2k) C(2k,k) (X/4)^k and 4X(1-X) = 1/w,
-- S_p(w) = sum_(k<p) a_k(w) is congruent mod p^2 to ((X + X^p) h(X)^2 + ((1-X) + (1-X)^p) h(1-X)^2) / (2 (X(1-X))^m).
-- Ingredients: Bailey's product formula with a parameter, a connection formula, Euler's transformation,
-- a first-order Pochhammer comparison and a parity lemma mod p; applied at w = -324, X = (1 - 5s/18)/2, s^2 = 13.
-- Congruences mod p^k are norm bounds in Q_p.

namespace OMA.A179536P1H1A
open OMA.S_oeis_a179536 Finset


/-! ===== group g1 ===== -/


/-! Helpers of group g1 (copied from R1 with prefix t4g1_) -/

lemma t4g1_chooseAcross (n m : ℕ) :
    ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) = ((n : ℤ) - m) * (n.choose m : ℤ) := by
  by_cases h : m ≤ n
  · have e : ((n.choose (m + 1) : ℤ) * ((m : ℤ) + 1)) = (n.choose m : ℤ) * ((n : ℤ) - m) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq n m)
      push_cast [h] at this; exact this
    linear_combination e
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m),
      Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]

lemma t4g1_colRel (n m : ℕ) :
    ((m : ℤ) + 1) * ∑ k ∈ range n, (k.choose m : ℤ) ^ 2 -
        2 * (2 * (m : ℤ) + 3) * ∑ k ∈ range n, (k.choose (m + 1) : ℤ) ^ 2 =
      -(n.choose (m + 1) : ℤ) ^ 2 * (2 * (n : ℤ) - 3 * m - 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, Nat.choose_succ_succ']
    have h := t4g1_chooseAcross n m
    push_cast
    linear_combination ih + (-4 * (n.choose (m + 1) : ℤ) - 2 * (n.choose m : ℤ)) * h

lemma t4g1_col_zero (n m : ℕ) (h : n ≤ m) : ∑ k ∈ range n, (k.choose m : ℤ) ^ 2 = 0 := by
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma t4g1_a_eq (n k : ℕ) (hk : k < n) :
    a k = ∑ j ∈ range n, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by
  unfold a
  rw [← sum_range_add_sum_Ico _ (show k + 1 ≤ n by omega)]
  have hz : ∑ j ∈ Ico (k + 1) n,
      (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [mem_Ico] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]
    simp
  rw [hz, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have key : (k.choose j) * ((k - j).choose j) = k.choose (2 * j) * Nat.centralBinom j := by
    by_cases h2 : 2 * j ≤ k
    · rw [Nat.centralBinom_eq_two_mul_choose]
      have := Nat.choose_mul (n := k) (k := 2 * j) (s := j) (by omega)
      rw [show 2 * j - j = j by omega] at this
      exact this.symm
    · rw [Nat.choose_eq_zero_of_lt (by omega : k - j < j),
        Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]
      simp
  have key' : (k.choose j : ℤ) * ((k - j).choose j : ℤ) =
      (k.choose (2 * j) : ℤ) * (Nat.centralBinom j : ℤ) := by exact_mod_cast key
  calc (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-324) ^ j
      = ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 * (-324) ^ j := by ring
    _ = _ := by rw [key']; ring

lemma t4g1_cb (p : ℕ) (hp : p.Prime) : (p : ℤ) ^ 2 ∣ ((2 * p).choose p : ℤ) - 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hv := Nat.add_choose_eq (n + 1) (n + 1) (n + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ'] at hv
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, mul_one] at hv
  have key : (((n + 1 + (n + 1)).choose (n + 1) : ℕ) : ℤ) - 2 =
      ∑ i ∈ range n, (((n + 1).choose (i + 1) : ℕ) : ℤ) * (((n + 1).choose (n + 1 - (i + 1)) : ℕ) : ℤ) := by
    rw [hv]; push_cast; ring
  rw [show 2 * (n + 1) = n + 1 + (n + 1) by ring, key]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  rw [pow_two]
  apply mul_dvd_mul
  · exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
  · exact_mod_cast hp.dvd_choose_self (by omega) (by omega)

theorem t4g1_col (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (r : ℕ) (hr : r ≤ 2 * m) :
    ((p : ℤ) ^ 2 ∣ (2 * r + 1) * ((2 * r).choose r : ℤ) * ∑ k ∈ Finset.range p, (k.choose r : ℤ) ^ 2 - p) ∧
    (m ≤ r → (p : ℤ) ^ 3 ∣ (2 * r + 1) * ((2 * r).choose r : ℤ) * ∑ k ∈ Finset.range p, (k.choose r : ℤ) ^ 2 - p) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℤ, ∀ r, E r =
      (2 * r + 1) * ((2 * r).choose r : ℤ) * ∑ k ∈ Finset.range p, (k.choose r : ℤ) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  rw [← hE]
  have hpZ : (p : ℤ) = 2 * m + 1 := by rw [hm]; push_cast; ring
  have hdiff : ∀ r : ℕ, ((r : ℤ) + 1) * (E (r + 1) - E r) =
      (2 * r + 1) * ((2 * r).choose r : ℤ) * (p.choose (r + 1) : ℤ) ^ 2 * (2 * p - 3 * r - 3) := by
    intro r
    have h1 : ((r : ℤ) + 1) * ((2 * (r + 1)).choose (r + 1) : ℤ) =
        2 * (2 * r + 1) * ((2 * r).choose r : ℤ) := by
      have := Nat.succ_mul_centralBinom_succ r
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
      exact_mod_cast this
    have h2 := t4g1_colRel p r
    rw [hE, hE]
    push_cast
    linear_combination (2 * (r : ℤ) + 3) * (∑ k ∈ Finset.range p, (k.choose (r + 1) : ℤ) ^ 2) * h1 -
      (2 * (r : ℤ) + 1) * ((2 * r).choose r : ℤ) * h2
  have hpdvdC : ∀ r, m ≤ r → r < p → (p : ℤ) ∣ (2 * r + 1) * ((2 * r).choose r : ℤ) := by
    intro r hr1 hr2
    have hfac : (2 * r + 1).factorial = ((2 * r + 1) * (2 * r).choose r) * (r.factorial * r.factorial) := by
      rw [Nat.factorial_succ]
      have := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      rw [show 2 * r - r = r by omega] at this
      rw [← this]; ring
    have h1 : p ∣ (2 * r + 1).factorial := (hp.dvd_factorial).mpr (by omega)
    rw [hfac] at h1
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
    · exact_mod_cast h
    · exfalso
      rcases (Nat.Prime.dvd_mul hp).mp h with h' | h' <;>
      · have := (hp.dvd_factorial).mp h'; omega
  have hcop : ∀ r, r + 1 < p → ∀ n : ℕ, IsCoprime ((p : ℤ) ^ n) ((r : ℤ) + 1) := by
    intro r hr n
    have h1 : Nat.Coprime p (r + 1) := Nat.coprime_of_lt_prime (by omega) hr hp
    have h2 : Nat.Coprime (p ^ n) (r + 1) := Nat.Coprime.pow_left n h1
    have h3 := Nat.isCoprime_iff_coprime.mpr h2
    exact_mod_cast h3
  have hstep : ∀ r, r + 1 ≤ 2 * m →
      ((p : ℤ) ^ 2 ∣ E (r + 1) - E r) ∧ (m ≤ r → (p : ℤ) ^ 3 ∣ E (r + 1) - E r) := by
    intro r hr
    have hK : (p : ℤ) ∣ (p.choose (r + 1) : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
    have hK2 : (p : ℤ) ^ 2 ∣ (p.choose (r + 1) : ℤ) ^ 2 := pow_dvd_pow_of_dvd hK 2
    constructor
    · apply (hcop r (by omega) 2).dvd_of_dvd_mul_left
      rw [hdiff]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hK2 _) _
    · intro hmr
      apply (hcop r (by omega) 3).dvd_of_dvd_mul_left
      rw [hdiff]
      have h3 := mul_dvd_mul (hpdvdC r hmr (by omega)) hK2
      rw [show (p : ℤ) * (p : ℤ) ^ 2 = (p : ℤ) ^ 3 by ring] at h3
      exact Dvd.dvd.mul_right h3 _
  have hbase : (p : ℤ) ^ 3 ∣ E (2 * m) - p := by
    have hcol : ∑ k ∈ Finset.range p, (k.choose (2 * m) : ℤ) ^ 2 = 1 := by
      rw [hm, Finset.sum_range_succ, t4g1_col_zero (2 * m) (2 * m) le_rfl, Nat.choose_self] <;> simp
    have hrel : ((2 * m + 1 : ℕ) : ℤ) * ((2 * (2 * m + 1)).choose (2 * m + 1) : ℤ) =
        2 * (2 * ((2 * m : ℕ) : ℤ) + 1) * ((2 * (2 * m)).choose (2 * m) : ℤ) := by
      have := Nat.succ_mul_centralBinom_succ (2 * m)
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
      exact_mod_cast this
    obtain ⟨t, ht⟩ := t4g1_cb p hp
    rw [hm] at ht
    push_cast at ht
    rw [hE, hcol, mul_one]
    have h2 : 2 * ((2 * ((2 * m : ℕ) : ℤ) + 1) * ((2 * (2 * m)).choose (2 * m) : ℤ) - p) =
        (p : ℤ) ^ 3 * t := by
      rw [hpZ]
      push_cast at hrel ⊢
      linear_combination -hrel + (2 * (m : ℤ) + 1) * ht
    have hc2 : IsCoprime ((p : ℤ) ^ 3) 2 := by
      have h1 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      have h3 := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left 3 h1)
      exact_mod_cast h3
    exact hc2.dvd_of_dvd_mul_left ⟨t, h2⟩
  have main : ∀ d, d ≤ 2 * m →
      ((p : ℤ) ^ 2 ∣ E (2 * m - d) - p) ∧ (m ≤ 2 * m - d → (p : ℤ) ^ 3 ∣ E (2 * m - d) - p) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hb := hbase
      simp only [Nat.sub_zero]
      exact ⟨Dvd.dvd.trans (pow_dvd_pow _ (by norm_num)) hb, fun _ => hb⟩
    | succ d ih =>
      intro hd
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hs := hstep (2 * m - (d + 1)) (by omega)
      rw [show 2 * m - (d + 1) + 1 = 2 * m - d by omega] at hs
      have e : E (2 * m - (d + 1)) - p = (E (2 * m - d) - p) - (E (2 * m - d) - E (2 * m - (d + 1))) := by
        ring
      rw [e]
      refine ⟨dvd_sub ih1 hs.1, fun hmd => dvd_sub (ih2 (by omega)) (hs.2 hmd)⟩
  have := main (2 * m - r) (by omega)
  rw [show 2 * m - (2 * m - r) = r by omega] at this
  exact this
lemma t4g1_q (p : ℕ) [Fact p.Prime] :
    0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 ∧ (p : ℝ)⁻¹ * p = 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  exact ⟨inv_pos.mpr hp0, inv_lt_one_of_one_lt₀ hp, inv_mul_cancel₀ hp0.ne'⟩

lemma t4g1_unitN (p : ℕ) [Fact p.Prime] (n c : ℕ) (h1 : c * p < n) (h2 : n < c * p + p) :
    ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
  rintro ⟨k, rfl⟩
  have h3 : c < k := Nat.lt_of_mul_lt_mul_right (a := p) (by rw [mul_comm k p]; exact h1)
  have h4 : k < c + 1 :=
    Nat.lt_of_mul_lt_mul_right (a := p) (by rw [add_mul, one_mul, mul_comm k p]; exact h2)
  omega

lemma t4g1_zdvd (p : ℕ) [Fact p.Prime] (z : ℤ) (n : ℕ) (h : (p : ℤ) ^ n ∣ z) :
    ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have h1 := (Padic.norm_int_le_pow_iff_dvd z n).mpr h
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at h1

lemma t4g1_divq (p : ℕ) [Fact p.Prime] {x y B : ℝ} (h : x * (p : ℝ)⁻¹ = y)
    (hy : y ≤ B * (p : ℝ)⁻¹) : x ≤ B := by
  obtain ⟨hq0, -, -⟩ := t4g1_q p
  exact le_of_mul_le_mul_right (by rw [h]; exact hy) hq0

lemma t4g1_Ubd (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) =
      U j * (2 * (2 * j + 1) ^ 3)) :
    (∀ j, 2 * j < m → ‖U j‖ ≤ 1) ∧ (∀ j, j ≤ m → ‖U j‖ ≤ p) := by
  obtain ⟨hq0, hq1, hqp⟩ := t4g1_q p
  have hU' : ∀ j : ℕ, U (j + 1) * (((j + 1 : ℕ) : ℚ_[p]) * ((4 * j + 3 : ℕ) : ℚ_[p]) *
      ((4 * j + 5 : ℕ) : ℚ_[p])) = U j * (((2 : ℕ) : ℚ_[p]) * ((2 * j + 1 : ℕ) : ℚ_[p]) ^ 3) := by
    intro j
    push_cast
    linear_combination hU j
  have hn : ∀ j : ℕ, ‖U (j + 1)‖ * (‖((j + 1 : ℕ) : ℚ_[p])‖ * ‖((4 * j + 3 : ℕ) : ℚ_[p])‖ *
      ‖((4 * j + 5 : ℕ) : ℚ_[p])‖) = ‖U j‖ * (‖((2 : ℕ) : ℚ_[p])‖ * ‖((2 * j + 1 : ℕ) : ℚ_[p])‖ ^ 3) := by
    intro j
    have h := congrArg norm (hU' j)
    simp only [norm_mul, norm_pow] at h
    exact h
  have h2 : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := t4g1_unitN p 2 0 (by omega) (by omega)
  have U1 : ∀ j, 2 * j < m → ‖U j‖ ≤ 1 := by
    intro j
    induction j with
    | zero => intro _; simp [hU0]
    | succ j ih =>
      intro hj
      have h := hn j
      rw [t4g1_unitN p (j + 1) 0 (by omega) (by omega), t4g1_unitN p (4 * j + 3) 0 (by omega) (by omega),
        t4g1_unitN p (4 * j + 5) 0 (by omega) (by omega), h2,
        t4g1_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [h]
      exact ih (by omega)
  have U2 : ∀ j, j ≤ m → ‖U j‖ ≤ p := by
    intro j
    induction j with
    | zero => intro _; rw [hU0, norm_one]; exact_mod_cast (Fact.out : p.Prime).one_lt.le
    | succ j ih =>
      intro hj
      by_cases hA : 2 * (j + 1) < m
      · exact le_trans (U1 _ hA) (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h := hn j
      by_cases hB : 2 * j < m
      · have hy := U1 j hB
        rw [t4g1_unitN p (j + 1) 0 (by omega) (by omega), h2,
          t4g1_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
        rcases (show m = 2 * j + 1 ∨ m = 2 * j + 2 by omega) with hmj | hmj
        · rw [show 4 * j + 3 = p by omega, Padic.norm_p,
            t4g1_unitN p (4 * j + 5) 1 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          apply t4g1_divq p h
          rw [mul_comm, hqp]; exact hy
        · rw [show 4 * j + 5 = p by omega, Padic.norm_p,
            t4g1_unitN p (4 * j + 3) 0 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          apply t4g1_divq p h
          rw [mul_comm, hqp]; exact hy
      · rw [t4g1_unitN p (j + 1) 0 (by omega) (by omega), t4g1_unitN p (4 * j + 3) 1 (by omega) (by omega),
          t4g1_unitN p (4 * j + 5) 1 (by omega) (by omega), h2,
          t4g1_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h]
        exact ih (by omega)
  exact ⟨U1, U2⟩

lemma t4g1_ind {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n N : ℕ) (h : n < N) :
    ∑ j ∈ range (n + 1), f j = ∑ j ∈ range N, if j ≤ n then f j else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [mem_filter, mem_range]
  omega

lemma t4g1_shift {R : Type*} [AddCommMonoid R] (g : ℕ → R) (k N : ℕ) (hk : k ≤ N) :
    ∑ n ∈ range N, (if k ≤ n then g n else 0) = ∑ i ∈ range (N - k), g (k + i) := by
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have h1 : ∑ n ∈ range k, (if k ≤ n then g n else 0) = 0 :=
    Finset.sum_eq_zero (fun n hn => by rw [mem_range] at hn; rw [if_neg (by omega)])
  rw [h1, zero_add, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos (by omega)]

lemma t4g1_trunc {R : Type*} [AddCommMonoid R] (g : ℕ → R) (L M : ℕ) (hLM : L ≤ M)
    (hg : ∀ i, L ≤ i → i < M → g i = 0) :
    ∑ i ∈ range M, g i = ∑ i ∈ range L, g i := by
  rw [← Finset.sum_range_add_sum_Ico _ hLM]
  have h0 : ∑ i ∈ Ico L M, g i = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [mem_Ico] at hi; exact hg i hi.1 hi.2)
  rw [h0, add_zero]

/-! Assigned theorems of group g1 -/

/-- A1 for general w (blockA 12.1; generalizes `t3nm_step1`). -/
theorem t4a_A1 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (w : ℚ_[p]) (hw : ‖w‖ ≤ 1) :
    ‖(∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * w ^ j) -
      ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U j * w ^ j‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨hq0, hq1, hqp⟩ := t4g1_q p
  obtain ⟨U1, U2⟩ := t4g1_Ubd p hp7 m hm U hU0 hU
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → ℤ, ∀ r, col r = ∑ k ∈ Finset.range p, (k.choose r : ℤ) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hS : (∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * w ^ j) =
      ∑ j ∈ range (m + 1), w ^ j * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * ((col (2 * j) : ℤ) : ℚ_[p]) := by
    have h1 : ∀ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * w ^ j =
        ∑ j ∈ range p, ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * w ^ j := by
      intro n hn
      rw [mem_range] at hn
      refine (t4g1_trunc _ (n + 1) p (by omega) (fun j hj1 _ => ?_)).symm
      rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * j)]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [t4g1_trunc _ (m + 1) p (by omega)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [hcol]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    · intro j hj _
      apply Finset.sum_eq_zero
      intro n hn
      rw [mem_range] at hn
      rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * j)]
      simp
  have hD : ∀ j : ℕ, U j * (((2 * (2 * j) + 1) * Nat.centralBinom (2 * j) : ℕ) : ℚ_[p]) =
      ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 := by
    intro j
    induction j with
    | zero => simp [hU0]
    | succ j ih =>
      have hc1 : ((j : ℚ_[p]) + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) =
          2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p]) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ j
      have e1 : (2 * (j : ℚ_[p]) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) =
          2 * (2 * (2 * (j : ℚ_[p])) + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * j)
      have e2 : (2 * ((j : ℚ_[p]) + 1)) * (Nat.centralBinom (2 * (j + 1)) : ℚ_[p]) =
          2 * (2 * (2 * (j : ℚ_[p]) + 1) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) := by
        have := Nat.succ_mul_centralBinom_succ (2 * j + 1)
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at this
        exact_mod_cast this
      push_cast at ih ⊢
      have hK : ((j : ℚ_[p]) + 1) ^ 2 * (2 * j + 1) * (4 * j + 3) * (4 * j + 5) ≠ 0 := by
        have h : ((((j + 1) ^ 2 * (2 * j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ)) : ℚ_[p]) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by positivity)
        push_cast at h
        exact h
      refine mul_right_cancel₀ hK ?_
      have hd1 : ((j : ℚ_[p]) + 1) * (2 * j + 1) * ((2 * (2 * ((j : ℚ_[p]) + 1)) + 1) *
          (Nat.centralBinom (2 * (j + 1)) : ℚ_[p])) =
          2 * (4 * j + 3) * (4 * j + 5) * ((2 * (2 * (j : ℚ_[p])) + 1) *
          (Nat.centralBinom (2 * j) : ℚ_[p])) := by
        linear_combination ((2 * (j : ℚ_[p]) + 1) * (4 * j + 5) / 2) * e2 +
          ((4 * (j : ℚ_[p]) + 5) * (4 * j + 3)) * e1
      linear_combination ((j : ℚ_[p]) + 1) * (2 * j + 1) * ((2 * (2 * ((j : ℚ_[p]) + 1)) + 1) *
          (Nat.centralBinom (2 * (j + 1)) : ℚ_[p])) * hU j +
        U j * 2 * (2 * (j : ℚ_[p]) + 1) ^ 3 * hd1 +
        4 * (2 * (j : ℚ_[p]) + 1) ^ 3 * (4 * j + 3) * (4 * j + 5) * ih -
        (2 * (j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5) *
          (((j : ℚ_[p]) + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) +
            2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p])) * hc1
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ‖w ^ j * U j * (((2 * ((2 * j : ℕ) : ℤ) + 1) * (Nat.centralBinom (2 * j) : ℤ) *
        col (2 * j) - p : ℤ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨h2, h3⟩ := t4g1_col p hpp (by omega) m hm (2 * j) (by omega)
    rw [← hcol (2 * j), ← Nat.centralBinom_eq_two_mul_choose] at h2 h3
    have hwj : ‖w ^ j‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hw
    rw [norm_mul, norm_mul]
    by_cases hjm : 2 * j < m
    · calc ‖w ^ j‖ * ‖U j‖ * ‖(((2 * ((2 * j : ℕ) : ℤ) + 1) * (Nat.centralBinom (2 * j) : ℤ) *
            col (2 * j) - p : ℤ) : ℚ_[p])‖ ≤ 1 * 1 * (p : ℝ)⁻¹ ^ 2 := by
            gcongr
            · exact U1 j hjm
            · exact t4g1_zdvd p _ 2 h2
        _ = (p : ℝ)⁻¹ ^ 2 := by ring
    · calc ‖w ^ j‖ * ‖U j‖ * ‖(((2 * ((2 * j : ℕ) : ℤ) + 1) * (Nat.centralBinom (2 * j) : ℤ) *
            col (2 * j) - p : ℤ) : ℚ_[p])‖ ≤ 1 * p * (p : ℝ)⁻¹ ^ 3 := by
            gcongr
            · exact U2 j (by omega)
            · exact t4g1_zdvd p _ 3 (h3 (by omega))
        _ = (p : ℝ)⁻¹ ^ 2 := by
            rw [show (1 : ℝ) * p * (p : ℝ)⁻¹ ^ 3 = ((p : ℝ)⁻¹ * p) * (p : ℝ)⁻¹ ^ 2 by ring, hqp, one_mul]
  have heq : (∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * w ^ j) -
      ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U j * w ^ j =
      ∑ j ∈ Finset.range (m + 1), w ^ j * U j *
        (((2 * ((2 * j : ℕ) : ℤ) + 1) * (Nat.centralBinom (2 * j) : ℤ) * col (2 * j) - p : ℤ) : ℚ_[p]) := by
    rw [hS, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := hD j
    push_cast at h ⊢
    linear_combination (-(w ^ j) * (col (2 * j) : ℚ_[p])) * h
  rw [heq]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hterm

/-- The statement's sum `S p` is the sum of A1 at w = -324. -/
theorem t4a_S_eq (p : ℕ) [Fact p.Prime] :
    ((S p : ℤ) : ℚ_[p]) = ∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * (-324 : ℚ_[p]) ^ j := by
  unfold S
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [t4g1_a_eq (k + 1) k (by omega)]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Coefficient extraction: sum_(j ≤ m) T_j (4x(1-x))^j = [g^2]_(<p)(x). -/
theorem t4a_PS {R : Type*} [CommRing R] (m : ℕ) (T G : ℕ → R) (x : R)
    (hB : ∀ n, n ≤ 2 * m → ∑ j ∈ range (n + 1), T j * 4 ^ j * ((j.choose (n - j) : ℕ) : R) * (-1) ^ (n - j) =
      ∑ k ∈ range (n + 1), G k * G (n - k))
    (hT : ∀ j, m < j → j ≤ 2 * m → T j = 0) :
    ∑ j ∈ range (m + 1), T j * (4 * x * (1 - x)) ^ j =
      ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), G k * G (n - k)) * x ^ n := by
  have hL : ∀ j ∈ range (m + 1), T j * (4 * x * (1 - x)) ^ j =
      ∑ i ∈ range (j + 1), T j * 4 ^ j * ((j.choose i : ℕ) : R) * (-1) ^ i * x ^ (j + i) := by
    intro j _
    rw [show 4 * x * (1 - x) = 4 * x * (-x + 1) by ring, mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow, mul_one, neg_pow, pow_add, mul_pow]
    ring
  have hR : ∀ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), G k * G (n - k)) * x ^ n =
      ∑ j ∈ range (2 * m + 1), if j ≤ n then
        T j * 4 ^ j * ((j.choose (n - j) : ℕ) : R) * (-1) ^ (n - j) * x ^ n else 0 := by
    intro n hn
    rw [mem_range] at hn
    rw [← hB n (by omega), Finset.sum_mul, t4g1_ind _ n (2 * m + 1) hn]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  conv_rhs => rw [Finset.sum_comm]
  symm
  rw [t4g1_trunc _ (m + 1) (2 * m + 1) (by omega)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [t4g1_shift _ j (2 * m + 1) (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [t4g1_trunc _ (j + 1) (2 * m + 1 - j) (by omega)]
    intro i hi _
    rw [Nat.choose_eq_zero_of_lt (by omega : j < i)]
    simp
  · intro j hj1 hj2
    apply Finset.sum_eq_zero
    intro n _
    rw [hT j (by omega) (by omega)]
    simp

/-- Cauchy product of two polynomials of degree ≤ m (pure algebra). -/
theorem t4a_cauchy {R : Type*} [CommRing R] (m : ℕ) (a b : ℕ → R) (ha : ∀ k, m < k → a k = 0)
    (hb : ∀ k, m < k → b k = 0) (y : R) :
    (∑ k ∈ range (m + 1), a k * y ^ k) * (∑ k ∈ range (m + 1), b k * y ^ k) =
      ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), a k * b (n - k)) * y ^ n := by
  have hR : ∀ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), a k * b (n - k)) * y ^ n =
      ∑ k ∈ range (2 * m + 1), if k ≤ n then a k * b (n - k) * y ^ n else 0 := by
    intro n hn
    rw [mem_range] at hn
    rw [Finset.sum_mul, t4g1_ind _ n (2 * m + 1) hn]
  rw [Finset.sum_congr rfl hR, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  symm
  rw [t4g1_trunc _ (m + 1) (2 * m + 1) (by omega)]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [t4g1_shift _ k (2 * m + 1) (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [t4g1_trunc _ (m + 1) (2 * m + 1 - k) (by omega)]
    · apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    · intro i hi _
      rw [hb i (by omega)]
      simp
  · intro k hk1 _
    apply Finset.sum_eq_zero
    intro n _
    rw [ha k (by omega)]
    simp


/-! ===== group g2 ===== -/

-- C(j,i+1) (i+1) = C(j,i) (j-i), read in a field (copy of t3ba_choose_succ)
lemma t4g2_choose_succ {K : Type*} [Field K] (j i : ℕ) :
    ((j.choose (i + 1) : ℕ) : K) * ((i : K) + 1) = ((j.choose i : ℕ) : K) * ((j : K) - i) := by
  rcases le_or_gt i j with h | h
  · have h2 : ((j.choose (i + 1) * (i + 1) : ℕ) : K) = ((j.choose i * (j - i) : ℕ) : K) := by
      rw [Nat.choose_succ_right_eq]
    push_cast [Nat.cast_sub h] at h2
    exact h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

-- one telescoping step on the T side
lemma t4g2_T_step {K : Type*} [Field K] [CharZero K] (ε : K) (T : ℕ → K) (j : ℕ)
    (hTj : T (j + 1) * (32 * ((j : K) + 1) * ((j : K) + 1 + ε) * ((j : K) + 1 + 2 * ε)) =
      T j * ((4 * (j : K) + 1 + 4 * ε) * (4 * (j : K) + 3 + 4 * ε) * (2 * (j : K) + 1 + 2 * ε)))
    (F : ℕ → ℕ → K) (hF : ∀ m j, F m j = T j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j))
    (H : ℕ → ℕ → K) (hH : ∀ m j, H m j = T j * 4 ^ j * ((j.choose (m + 2 - j) : ℕ) : K)
      * (-1) ^ (m + j) * (-8 * ((m : K) + 2) * ((j : K) + ε) * ((j : K) + 2 * ε)))
    (n : ℕ) (hj : j ≤ n) :
    2 * ((n : K) + 1 + 2 * ε) * (2 * (n : K) + 1 + 4 * ε) * (2 * (n : K) + 3 + 4 * ε) * F n j
      + -((4 * ε + 2 * (n : K) + 3) * (8 * ε ^ 2 + 20 * ε * (n : K) + 30 * ε + 8 * (n : K) ^ 2
        + 24 * (n : K) + 19)) * F (n + 1) j
      + 8 * ((n : K) + 2) * ((n : K) + 2 + ε) * ((n : K) + 2 + 2 * ε) * F (n + 1 + 1) j
      = H n (j + 1) - H n j := by
  obtain ⟨i, rfl⟩ : ∃ i, n = j + i := ⟨n - j, by omega⟩
  rw [hF, hF, hF, hH, hH]
  have e0 : j + i - j = i := by omega
  have e1 : j + i + 1 - j = i + 1 := by omega
  have e2 : j + i + 1 + 1 - j = i + 1 + 1 := by omega
  have e3 : j + i + 2 - (j + 1) = i + 1 := by omega
  simp only [e0, e1, e2, e3]
  rw [Nat.choose_succ_succ']
  have s1 : (-1 : K) ^ (j + i + j) = (-1) ^ i := by
    rw [show j + i + j = i + 2 * j by ring, pow_add, pow_mul]; simp
  have s2 : (-1 : K) ^ (j + i + (j + 1)) = -(-1) ^ i := by
    rw [show j + i + (j + 1) = i + 2 * j + 1 by ring, pow_succ, pow_add, pow_mul]; simp
  rw [s1, s2]
  have hy := t4g2_choose_succ (K := K) j i
  have hz := t4g2_choose_succ (K := K) j (i + 1)
  have hT' := hTj
  push_cast at hy hz hT' ⊢
  have hD : ((i : K) + 1) * ((i : K) + 1 + 1) ≠ 0 := by
    have : ((i + 1) * (i + 1 + 1) : ℕ) ≠ 0 := by positivity
    exact_mod_cast this
  apply mul_left_cancel₀ hD
  linear_combination (8*(4:K)^j*(-1:K)^i*T j*((i:K) + 1)*((i:K) + 2)*((i:K) + (j:K) + 2)*(3*ε + (i:K) + 2*(j:K) + 2)) * hz + ((4:K)^j*(-1:K)^i*((i:K) + 2)*(32*ε^3*T j - 64*ε^2*(i:K)*T (j + 1) + 96*ε^2*(i:K)*T j - 64*ε^2*(j:K)*T (j + 1) + 96*ε^2*(j:K)*T j - 128*ε^2*T (j + 1) + 144*ε^2*T j + 48*ε*(i:K)^2*T j - 96*ε*(i:K)*(j:K)*T (j + 1) + 144*ε*(i:K)*(j:K)*T j - 96*ε*(i:K)*T (j + 1) + 144*ε*(i:K)*T j - 96*ε*(j:K)^2*T (j + 1) + 96*ε*(j:K)^2*T j - 288*ε*(j:K)*T (j + 1) + 240*ε*(j:K)*T j - 192*ε*T (j + 1) + 118*ε*T j + 8*(i:K)^3*T j + 32*(i:K)^2*(j:K)*T j + 32*(i:K)^2*T j - 32*(i:K)*(j:K)^2*T (j + 1) + 56*(i:K)*(j:K)^2*T j - 64*(i:K)*(j:K)*T (j + 1) + 104*(i:K)*(j:K)*T j - 32*(i:K)*T (j + 1) + 46*(i:K)*T j - 32*(j:K)^3*T (j + 1) + 32*(j:K)^3*T j - 128*(j:K)^2*T (j + 1) + 104*(j:K)^2*T j - 160*(j:K)*T (j + 1) + 94*(j:K)*T j - 64*T (j + 1) + 25*T j)) * hy + (-(4:K)^j*(-1:K)^i*((j.choose i : ℕ) : K)*((i:K) + 2)*((i:K) + (j:K) + 2)) * hT'

-- recurrence for the T side
lemma t4g2_L_rec {K : Type*} [Field K] [CharZero K] (ε : K) (T : ℕ → K) (n : ℕ)
    (hT : ∀ j : ℕ, j ≤ n + 1 → T (j + 1) * (32 * ((j : K) + 1) * ((j : K) + 1 + ε) * ((j : K) + 1 + 2 * ε)) =
      T j * ((4 * (j : K) + 1 + 4 * ε) * (4 * (j : K) + 3 + 4 * ε) * (2 * (j : K) + 1 + 2 * ε)))
    (F : ℕ → ℕ → K) (hF : ∀ m j, F m j = T j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j)) :
    2 * ((n : K) + 1 + 2 * ε) * (2 * (n : K) + 1 + 4 * ε) * (2 * (n : K) + 3 + 4 * ε)
        * (∑ j ∈ range (n + 1), F n j)
      + -((4 * ε + 2 * (n : K) + 3) * (8 * ε ^ 2 + 20 * ε * (n : K) + 30 * ε + 8 * (n : K) ^ 2
        + 24 * (n : K) + 19)) * (∑ j ∈ range (n + 1 + 1), F (n + 1) j)
      + 8 * ((n : K) + 2) * ((n : K) + 2 + ε) * ((n : K) + 2 + 2 * ε)
        * (∑ j ∈ range (n + 1 + 1 + 1), F (n + 1 + 1) j) = 0 := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℕ → K, ∀ m j, H m j = T j * 4 ^ j * ((j.choose (m + 2 - j) : ℕ) : K)
      * (-1) ^ (m + j) * (-8 * ((m : K) + 2) * ((j : K) + ε) * ((j : K) + 2 * ε)) :=
    ⟨_, fun _ _ => rfl⟩
  have key : ∑ j ∈ range (n + 1),
      (2 * ((n : K) + 1 + 2 * ε) * (2 * (n : K) + 1 + 4 * ε) * (2 * (n : K) + 3 + 4 * ε) * F n j
      + -((4 * ε + 2 * (n : K) + 3) * (8 * ε ^ 2 + 20 * ε * (n : K) + 30 * ε + 8 * (n : K) ^ 2
        + 24 * (n : K) + 19)) * F (n + 1) j
      + 8 * ((n : K) + 2) * ((n : K) + 2 + ε) * ((n : K) + 2 + 2 * ε) * F (n + 1 + 1) j)
      = H n (n + 1) - H n 0 := by
    rw [← Finset.sum_range_sub (H n)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_range] at hj
    exact t4g2_T_step ε T j (hT j (by omega)) F hF H hH n (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at key
  have e1 : ∑ j ∈ range (n + 1 + 1), F (n + 1) j
      = ∑ j ∈ range (n + 1), F (n + 1) j + F (n + 1) (n + 1) := Finset.sum_range_succ _ _
  have e2 : ∑ j ∈ range (n + 1 + 1 + 1), F (n + 1 + 1) j
      = ∑ j ∈ range (n + 1), F (n + 1 + 1) j + F (n + 1 + 1) (n + 1) + F (n + 1 + 1) (n + 1 + 1) := by
    rw [Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ _ (n + 1)]
  have b1 : F (n + 1) (n + 1) = T (n + 1) * 4 ^ (n + 1) := by rw [hF]; simp
  have b2 : F (n + 1 + 1) (n + 1) = -(((n : K) + 1) * (T (n + 1) * 4 ^ (n + 1))) := by
    rw [hF, show n + 1 + 1 - (n + 1) = 1 by omega, Nat.choose_one_right]; push_cast; ring
  have b3 : F (n + 1 + 1) (n + 1 + 1) = T (n + 1 + 1) * 4 ^ (n + 1 + 1) := by rw [hF]; simp
  have h0 : H n 0 = 0 := by rw [hH, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h1 : H n (n + 1) = T (n + 1) * 4 ^ (n + 1)
      * (8 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 1 + ε) * ((n : K) + 1 + 2 * ε)) := by
    have s : (-1 : K) ^ (n + (n + 1)) = -1 := by
      rw [show n + (n + 1) = 2 * n + 1 by ring, pow_succ, pow_mul]; simp
    rw [hH, show n + 2 - (n + 1) = 1 by omega, Nat.choose_one_right, s]
    push_cast
    ring
  have hT' := hT (n + 1) le_rfl
  push_cast at hT'
  rw [e1, e2, b1, b2, b3]
  rw [h0, h1] at key
  linear_combination key + 4 ^ (n + 1) * hT'

-- one telescoping step on the G side; C l = G l / ((l+1)(l+1+ε))
lemma t4g2_G_step {K : Type*} [Field K] [CharZero K] (ε : K) (G C : ℕ → K) (n : ℕ)
    (hG : ∀ k : ℕ, k ≤ n + 1 → G (k + 1) * (16 * ((k : K) + 1) * ((k : K) + 1 + ε)) =
      G k * ((4 * (k : K) + 1 + 4 * ε) * (4 * (k : K) + 3 + 4 * ε)))
    (hC : ∀ l : ℕ, l ≤ n + 1 → C l * (((l : K) + 1) * ((l : K) + 1 + ε)) = G l)
    (hne : ∀ l : ℕ, l ≤ n + 1 → (l : K) + 1 + ε ≠ 0)
    (W : ℕ → ℕ → K) (hW : ∀ m k, W m k = G k * C (m + 1 - k) * ((k : K) * ((k : K) + ε)
      * (-(32 * ε ^ 3 + 48 * ε ^ 2 * (m : K) + 64 * ε ^ 2 + 16 * ε * (m : K) ^ 2 + 16 * ε * (m : K)
        - 26 * ε - 16 * (m : K) ^ 2 - 55 * (m : K) - 46) / 2
        + (16 * ε ^ 2 + 8 * ε * (m : K) - 8 * (m : K) - 13) * (k : K))))
    (k : ℕ) (hk : k ≤ n) :
    2 * ((n : K) + 1 + 2 * ε) * (2 * (n : K) + 1 + 4 * ε) * (2 * (n : K) + 3 + 4 * ε) * (G k * G (n - k))
      + -((4 * ε + 2 * (n : K) + 3) * (8 * ε ^ 2 + 20 * ε * (n : K) + 30 * ε + 8 * (n : K) ^ 2
        + 24 * (n : K) + 19)) * (G k * G (n + 1 - k))
      + 8 * ((n : K) + 2) * ((n : K) + 2 + ε) * ((n : K) + 2 + 2 * ε) * (G k * G (n + 1 + 1 - k))
      = W n (k + 1) - W n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
  have h1 := hG k (by omega)
  have h2 := hC t (by omega)
  have h3' := hG t (by omega)
  have h4 := hC (t + 1) (by omega)
  have h5 := hG (t + 1) (by omega)
  have ht := hne t (by omega)
  have ht1 := hne (t + 1) (by omega)
  rw [hW, hW]
  have e0 : k + t - k = t := by omega
  have e1 : k + t + 1 - k = t + 1 := by omega
  have e2 : k + t + 1 + 1 - k = t + 1 + 1 := by omega
  have e3 : k + t + 1 - (k + 1) = t := by omega
  simp only [e0, e1, e2, e3]
  push_cast at h4 h5 ht1 ⊢
  have hb0 : ((t : K) + 1) * ((t : K) + 1 + ε) ≠ 0 := by
    refine mul_ne_zero ?_ ht
    exact_mod_cast (show t + 1 ≠ 0 by omega)
  have hb1 : ((t : K) + 1 + 1) * ((t : K) + 1 + 1 + ε) ≠ 0 := by
    refine mul_ne_zero ?_ ht1
    exact_mod_cast (show t + 1 + 1 ≠ 0 by omega)
  have hD3 : 16 * G (t + 1) = (4 * (t : K) + 1 + 4 * ε) * (4 * (t : K) + 3 + 4 * ε) * C t := by
    apply mul_left_cancel₀ hb0
    linear_combination h3' - (4 * (t : K) + 1 + 4 * ε) * (4 * (t : K) + 3 + 4 * ε) * h2
  apply mul_left_cancel₀ hb1
  linear_combination (G k*((k:K) + (t:K) + 2)*(ε + (k:K) + (t:K) + 2)*(2*ε + (k:K) + (t:K) + 2)/2) * h5 + (-G k*(k:K)*(ε + (k:K))*(32*ε^3 + 16*ε^2*(k:K) + 48*ε^2*(t:K) + 64*ε^2 + 16*ε*(k:K)*(t:K) + 16*ε*(k:K) + 16*ε*(t:K)^2 + 16*ε*(t:K) - 26*ε - 16*(k:K)*(t:K) - 29*(k:K) - 16*(t:K)^2 - 55*(t:K) - 46)/2) * h4 + (-G k*((t:K) + 2)*(ε + (t:K) + 2)*(32*ε^3 + 80*ε^2*(k:K) + 112*ε^2*(t:K) + 160*ε^2 + 64*ε*(k:K)^2 + 144*ε*(k:K)*(t:K) + 224*ε*(k:K) + 80*ε*(t:K)^2 + 224*ε*(t:K) + 166*ε + 16*(k:K)^3 + 48*(k:K)^2*(t:K) + 80*(k:K)^2 + 48*(k:K)*(t:K)^2 + 144*(k:K)*(t:K) + 115*(k:K) + 16*(t:K)^3 + 64*(t:K)^2 + 89*(t:K) + 44)/32) * hD3 + (-2*G k*((t:K) + 2)*(ε + (t:K) + 2)*(2*ε + (k:K) + (t:K) + 1)*(4*ε + 2*(k:K) + 2*(t:K) + 1)*(4*ε + 2*(k:K) + 2*(t:K) + 3)) * h2 + (C t*((t:K) + 2)*(ε + (t:K) + 2)*(32*ε^3 + 16*ε^2*(k:K) + 48*ε^2*(t:K) + 32*ε^2 + 16*ε*(k:K)*(t:K) + 16*ε*(t:K)^2 - 26*ε - 16*(k:K)*(t:K) - 13*(k:K) - 16*(t:K)^2 - 39*(t:K) - 20)/32) * h1

-- recurrence for the G side
lemma t4g2_R_rec {K : Type*} [Field K] [CharZero K] (ε : K) (G C : ℕ → K) (n : ℕ)
    (hG0 : G 0 = 1)
    (hG : ∀ k : ℕ, k ≤ n + 1 → G (k + 1) * (16 * ((k : K) + 1) * ((k : K) + 1 + ε)) =
      G k * ((4 * (k : K) + 1 + 4 * ε) * (4 * (k : K) + 3 + 4 * ε)))
    (hC : ∀ l : ℕ, l ≤ n + 1 → C l * (((l : K) + 1) * ((l : K) + 1 + ε)) = G l)
    (hne : ∀ l : ℕ, l ≤ n + 1 → (l : K) + 1 + ε ≠ 0)
    (P : ℕ → ℕ → K) (hP : ∀ m k, P m k = G k * G (m - k)) :
    2 * ((n : K) + 1 + 2 * ε) * (2 * (n : K) + 1 + 4 * ε) * (2 * (n : K) + 3 + 4 * ε)
        * (∑ k ∈ range (n + 1), P n k)
      + -((4 * ε + 2 * (n : K) + 3) * (8 * ε ^ 2 + 20 * ε * (n : K) + 30 * ε + 8 * (n : K) ^ 2
        + 24 * (n : K) + 19)) * (∑ k ∈ range (n + 1 + 1), P (n + 1) k)
      + 8 * ((n : K) + 2) * ((n : K) + 2 + ε) * ((n : K) + 2 + 2 * ε)
        * (∑ k ∈ range (n + 1 + 1 + 1), P (n + 1 + 1) k) = 0 := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → K, ∀ m k, W m k = G k * C (m + 1 - k) * ((k : K) * ((k : K) + ε)
      * (-(32 * ε ^ 3 + 48 * ε ^ 2 * (m : K) + 64 * ε ^ 2 + 16 * ε * (m : K) ^ 2 + 16 * ε * (m : K)
        - 26 * ε - 16 * (m : K) ^ 2 - 55 * (m : K) - 46) / 2
        + (16 * ε ^ 2 + 8 * ε * (m : K) - 8 * (m : K) - 13) * (k : K))) := ⟨_, fun _ _ => rfl⟩
  have key : ∑ k ∈ range (n + 1),
      (2 * ((n : K) + 1 + 2 * ε) * (2 * (n : K) + 1 + 4 * ε) * (2 * (n : K) + 3 + 4 * ε) * P n k
      + -((4 * ε + 2 * (n : K) + 3) * (8 * ε ^ 2 + 20 * ε * (n : K) + 30 * ε + 8 * (n : K) ^ 2
        + 24 * (n : K) + 19)) * P (n + 1) k
      + 8 * ((n : K) + 2) * ((n : K) + 2 + ε) * ((n : K) + 2 + 2 * ε) * P (n + 1 + 1) k)
      = W n (n + 1) - W n 0 := by
    rw [← Finset.sum_range_sub (W n)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_range] at hk
    rw [hP, hP, hP]
    exact t4g2_G_step ε G C n hG hC hne W hW k (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at key
  have e1 : ∑ k ∈ range (n + 1 + 1), P (n + 1) k
      = ∑ k ∈ range (n + 1), P (n + 1) k + P (n + 1) (n + 1) := Finset.sum_range_succ _ _
  have e2 : ∑ k ∈ range (n + 1 + 1 + 1), P (n + 1 + 1) k
      = ∑ k ∈ range (n + 1), P (n + 1 + 1) k + P (n + 1 + 1) (n + 1) + P (n + 1 + 1) (n + 1 + 1) := by
    rw [Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ _ (n + 1)]
  have b1 : P (n + 1) (n + 1) = G (n + 1) := by rw [hP]; simp [hG0]
  have b2 : P (n + 1 + 1) (n + 1) = G (n + 1) * G 1 := by
    rw [hP, show n + 1 + 1 - (n + 1) = 1 by omega]
  have b3 : P (n + 1 + 1) (n + 1 + 1) = G (n + 1 + 1) := by rw [hP]; simp [hG0]
  have h0 : W n 0 = 0 := by rw [hW]; simp
  have h1 : W n (n + 1) = G (n + 1) * C 0 * (((n : K) + 1) * ((n : K) + 1 + ε)
      * (-(32 * ε ^ 3 + 48 * ε ^ 2 * (n : K) + 64 * ε ^ 2 + 16 * ε * (n : K) ^ 2 + 16 * ε * (n : K)
        - 26 * ε - 16 * (n : K) ^ 2 - 55 * (n : K) - 46) / 2
        + (16 * ε ^ 2 + 8 * ε * (n : K) - 8 * (n : K) - 13) * ((n : K) + 1))) := by
    rw [hW, show n + 1 - (n + 1) = 0 by omega]
    push_cast
    ring
  have g1 : G 1 * (16 * (1 + ε)) = (1 + 4 * ε) * (3 + 4 * ε) := by
    have h := hG 0 (by omega)
    simp only [Nat.cast_zero, hG0] at h
    linear_combination h
  have g2 : C 0 * (1 + ε) = 1 := by
    have h := hC 0 (by omega)
    simp only [Nat.cast_zero, hG0] at h
    linear_combination h
  have g3 := hG (n + 1) le_rfl
  push_cast at g3
  have h1e : (1 : K) + ε ≠ 0 := by
    have h := hne 0 (by omega)
    simpa using h
  rw [e1, e2, b1, b2, b3]
  rw [h0, h1] at key
  apply mul_left_cancel₀ h1e
  linear_combination (1 + ε) * key + ((ε + 1)*(2*ε + (n:K) + 2)/2) * g3 + (G (n + 1)*((n:K) + 2)*(ε + (n:K) + 2)*(2*ε + (n:K) + 2)/2) * g1 + (-G (n + 1)*((n:K) + 1)*(ε + (n:K) + 1)*(32*ε^3 + 16*ε^2*(n:K) + 32*ε^2 - 26*ε - 13*(n:K) - 20)/2) * g2

theorem t4a_bailey {K : Type*} [Field K] [CharZero K] (ε : K) (G T : ℕ → K) (n : ℕ)
    (hden : ∀ k : ℕ, k < n → (k : K) + 1 + ε ≠ 0 ∧ (k : K) + 1 + 2 * ε ≠ 0)
    (hG0 : G 0 = 1)
    (hG : ∀ k : ℕ, k < n → G (k + 1) * (16 * ((k : K) + 1) * ((k : K) + 1 + ε)) =
      G k * ((4 * (k : K) + 1 + 4 * ε) * (4 * (k : K) + 3 + 4 * ε)))
    (hT0 : T 0 = 1)
    (hT : ∀ j : ℕ, j < n → T (j + 1) * (32 * ((j : K) + 1) * ((j : K) + 1 + ε) * ((j : K) + 1 + 2 * ε)) =
      T j * ((4 * (j : K) + 1 + 4 * ε) * (4 * (j : K) + 3 + 4 * ε) * (2 * (j : K) + 1 + 2 * ε))) :
    ∑ j ∈ range (n + 1), T j * 4 ^ j * ((j.choose (n - j) : ℕ) : K) * (-1) ^ (n - j) =
      ∑ k ∈ range (n + 1), G k * G (n - k) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → K, ∀ m j,
      F m j = T j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → K, ∀ m k, P m k = G k * G (m - k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C : ℕ → K, ∀ l, C l = G l / (((l : K) + 1) * ((l : K) + 1 + ε)) :=
    ⟨_, fun _ => rfl⟩
  have hC : ∀ l : ℕ, l < n → C l * (((l : K) + 1) * ((l : K) + 1 + ε)) = G l := by
    intro l hl
    rw [hCd]
    refine div_mul_cancel₀ _ (mul_ne_zero ?_ (hden l hl).1)
    exact_mod_cast (show l + 1 ≠ 0 by omega)
  have hL : ∑ j ∈ range (n + 1), T j * 4 ^ j * ((j.choose (n - j) : ℕ) : K) * (-1) ^ (n - j)
      = ∑ j ∈ range (n + 1), F n j := by simp only [hF]
  have hR : ∑ k ∈ range (n + 1), G k * G (n - k) = ∑ k ∈ range (n + 1), P n k := by
    simp only [hP]
  rw [hL, hR]
  have main : ∀ m, m ≤ n → ∑ j ∈ range (m + 1), F m j = ∑ k ∈ range (m + 1), P m k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    rcases m with _ | _ | m
    · simp [hF, hP, hT0, hG0]
    · have hT' := hT 0 (by omega)
      have hG' := hG 0 (by omega)
      have hd := hden 0 (by omega)
      simp only [Nat.cast_zero, hT0, hG0] at hT' hG' hd
      rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
        hF, hF, hP, hP]
      simp only [hT0, hG0, Nat.choose_zero_succ, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
        Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_zero, zero_mul, zero_add, mul_one, one_mul]
      have hne : (1 + ε) * (1 + 2 * ε) ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · simpa using hd.1
        · simpa using hd.2
      apply mul_left_cancel₀ hne
      linear_combination (1 / 8 : K) * hT' - ((1 + 2 * ε) / 8) * hG'
    · have h1 := t4g2_L_rec ε T m (fun j hj => hT j (by omega)) F hF
      have h2 := t4g2_R_rec ε G C m hG0 (fun k hk => hG k (by omega)) (fun l hl => hC l (by omega))
        (fun l hl => (hden l (by omega)).1) P hP
      rw [ih m (by omega) (by omega), ih (m + 1) (by omega) (by omega)] at h1
      have hd := hden (m + 1) (by omega)
      push_cast at hd
      have ha : 8 * ((m : K) + 2) * ((m : K) + 2 + ε) * ((m : K) + 2 + 2 * ε) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_
        · exact_mod_cast (show m + 2 ≠ 0 by omega)
        · intro h; apply hd.1; linear_combination h
        · intro h; apply hd.2; linear_combination h
      apply mul_left_cancel₀ ha
      linear_combination h1 - h2
  exact main n le_rfl


/-! ===== group g3 ===== -/

open Polynomial in
lemma t4g3_tri (m : ℕ) :
    ∑ k ∈ range (m + 1), m.choose (2 * k) * (2 * k).choose k * 2 ^ (m - 2 * k) = (2 * m).choose m := by
  have h1 : ((X + 1 : ℕ[X]) ^ (2 * m)).coeff m = (2 * m).choose m := coeff_X_add_one_pow ℕ _ _
  have hsq : (X + 1 : ℕ[X]) ^ 2 = expand ℕ 2 (X + 1) + C 2 * X := by
    simp only [map_add, expand_X, map_one, C_ofNat]; ring
  have h2 : (X + 1 : ℕ[X]) ^ (2 * m) = ∑ i ∈ range (m + 1),
      C (m.choose i * 2 ^ (m - i)) * (expand ℕ 2 ((X + 1) ^ i) * X ^ (m - i)) := by
    rw [pow_mul, hsq, add_pow]
    apply sum_congr rfl
    intro i _
    rw [map_pow, mul_pow, ← C_pow, map_mul,
      show ((m.choose i : ℕ) : ℕ[X]) = C (m.choose i) by rw [← map_natCast C, Nat.cast_id]]
    ring
  rw [h2, finsetSum_coeff] at h1
  have h3 : ∀ i ∈ range (m + 1), (C (m.choose i * 2 ^ (m - i)) *
      (expand ℕ 2 ((X + 1 : ℕ[X]) ^ i) * X ^ (m - i))).coeff m =
      m.choose i * 2 ^ (m - i) * (if 2 ∣ i then i.choose (i / 2) else 0) := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by omega⟩
    rw [Nat.add_sub_cancel_left, coeff_C_mul, coeff_mul_X_pow, coeff_expand (by norm_num),
      coeff_X_add_one_pow, Nat.cast_id]
  rw [sum_congr rfl h3] at h1
  rw [← h1]
  -- reindex: even terms
  have hz : ∀ i, m < i → m.choose i * 2 ^ (m - i) * (if 2 ∣ i then i.choose (i / 2) else 0) = 0 := by
    intro i hi; rw [Nat.choose_eq_zero_of_lt hi]; simp
  have hext : ∑ i ∈ range (m + 1), m.choose i * 2 ^ (m - i) * (if 2 ∣ i then i.choose (i / 2) else 0) =
      ∑ i ∈ range (2 * (m + 1)), m.choose i * 2 ^ (m - i) * (if 2 ∣ i then i.choose (i / 2) else 0) := by
    rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ 2 * (m + 1) by omega)]
    rw [Finset.sum_eq_zero (s := Ico (m + 1) (2 * (m + 1)))
      (fun i hi => hz i (by rw [mem_Ico] at hi; omega)), add_zero]
  have hpair : ∀ (g : ℕ → ℕ) (n : ℕ), ∑ i ∈ range (2 * n), g i = ∑ k ∈ range n, (g (2 * k) + g (2 * k + 1)) := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
  rw [hext, hpair]
  apply sum_congr rfl
  intro k _
  have hodd : ¬ 2 ∣ 2 * k + 1 := by omega
  rw [if_neg hodd, if_pos (dvd_mul_right 2 k), show 2 * k / 2 = k by omega]
  ring

theorem t4a_h_one {F : Type*} [Field F] [CharZero F] (m : ℕ) :
    ∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : F) * (((2 * k).choose k : ℕ) : F) / 4 ^ k =
      (((2 * m).choose m : ℕ) : F) / 2 ^ m := by
  have h := congrArg (fun t : ℕ => (t : F)) (t4g3_tri m)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← h, eq_div_iff (pow_ne_zero _ (two_ne_zero)), sum_mul]
  apply sum_congr rfl
  intro k _
  by_cases hk : 2 * k ≤ m
  · have h4 : (4 : F) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [h4, show m = 2 * k + (m - 2 * k) by omega, pow_add]
    rw [show 2 * k + (m - 2 * k) - 2 * k = m - 2 * k by omega]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma t4g3_chs {F : Type*} [Field F] [CharZero F] (m j : ℕ) :
    ((m.choose (j + 1) : ℕ) : F) * ((j : F) + 1) = ((m.choose j : ℕ) : F) * ((m : F) - j) := by
  rcases lt_or_ge j m with h | h
  · have := congrArg (fun t : ℕ => (t : F)) (Nat.choose_succ_right_eq m j)
    push_cast [h.le] at this
    exact this
  · rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt h']; simp

theorem t4a_hrec {F : Type*} [Field F] [CharZero F] (p m : ℕ) (hm : p = 2 * m + 1) (k : ℕ) :
    ((m.choose (2 * (k + 1)) : ℕ) : F) * (((2 * (k + 1)).choose (k + 1) : ℕ) : F) / 4 ^ (k + 1) *
        (16 * ((k : F) + 1) ^ 2) =
      ((m.choose (2 * k) : ℕ) : F) * (((2 * k).choose k : ℕ) : F) / 4 ^ k *
        ((4 * (k : F) + 1 - (p : F)) * (4 * (k : F) + 3 - (p : F))) := by
  have hA := t4g3_chs (F := F) m (2 * k)
  have hB := t4g3_chs (F := F) m (2 * k + 1)
  have hC : ((k : F) + 1) * (((2 * (k + 1)).choose (k + 1) : ℕ) : F) =
      2 * (2 * k + 1) * (((2 * k).choose k : ℕ) : F) := by
    have := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have hp : (p : F) = 2 * (m : F) + 1 := by rw [hm]; push_cast; ring
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at hC ⊢
  rw [hp]
  push_cast at hA hB hC ⊢
  have E : ((m.choose (2 * k + 1 + 1) : ℕ) : F) * (((2 * k + 1 + 1).choose (k + 1) : ℕ) : F) *
      (4 * ((k : F) + 1) ^ 2) = ((m.choose (2 * k) : ℕ) : F) * (((2 * k).choose k : ℕ) : F) *
      ((4 * (k : F) + 1 - (2 * (m : F) + 1)) * (4 * (k : F) + 3 - (2 * (m : F) + 1))) := by
    linear_combination (4 * ((m.choose (2 * k + 1 + 1) : ℕ) : F) * ((k : F) + 1)) * hC +
      (4 * (((2 * k).choose k : ℕ) : F) * (2 * (k : F) + 1)) * hB +
      (4 * (((2 * k).choose k : ℕ) : F) * ((m : F) - (2 * k + 1))) * hA
  have h4 : (4 : F) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  calc ((m.choose (2 * k + 1 + 1) : ℕ) : F) * (((2 * k + 1 + 1).choose (k + 1) : ℕ) : F) / 4 ^ (k + 1) *
        (16 * ((k : F) + 1) ^ 2) = ((m.choose (2 * k + 1 + 1) : ℕ) : F) *
        (((2 * k + 1 + 1).choose (k + 1) : ℕ) : F) * (4 * ((k : F) + 1) ^ 2) / 4 ^ k := by
          rw [pow_succ]; field_simp; ring
    _ = _ := by rw [E]; ring
lemma t4g3_add2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a + b‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma t4g3_sub2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a - b‖ ≤ B := by
  rw [sub_eq_add_neg]; exact t4g3_add2 ha (by rwa [norm_neg])

lemma t4g3_mul1' {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ B := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

lemma t4g3_q (p : ℕ) [Fact p.Prime] :
    0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 ∧ (p : ℝ)⁻¹ * p = 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  exact ⟨inv_pos.mpr hp0, inv_lt_one_of_one_lt₀ hp, inv_mul_cancel₀ hp0.ne'⟩

lemma t4g3_unitN (p : ℕ) [Fact p.Prime] (n c : ℕ) (h1 : c * p < n) (h2 : n < c * p + p) :
    ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
  rintro ⟨k, rfl⟩
  have h3 : c < k := Nat.lt_of_mul_lt_mul_right (a := p) (by rw [mul_comm k p]; exact h1)
  have h4 : k < c + 1 :=
    Nat.lt_of_mul_lt_mul_right (a := p) (by rw [add_mul, one_mul, mul_comm k p]; exact h2)
  omega

lemma t4g3_zdvd (p : ℕ) [Fact p.Prime] (z : ℤ) (n : ℕ) (h : (p : ℤ) ^ n ∣ z) :
    ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have h1 := (Padic.norm_int_le_pow_iff_dvd z n).mpr h
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at h1

lemma t4g3_divq (p : ℕ) [Fact p.Prime] {x y B : ℝ} (h : x * (p : ℝ)⁻¹ = y)
    (hy : y ≤ B * (p : ℝ)⁻¹) : x ≤ B := by
  obtain ⟨hq0, -, -⟩ := t4g3_q p
  exact le_of_mul_le_mul_right (by rw [h]; exact hy) hq0

lemma t4g3_unit {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖(1 : ℚ_[p])‖ ≠ ‖x - 1‖ := by rw [norm_one]; exact h.ne'
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
  rw [show (1 : ℚ_[p]) + (x - 1) = x by ring, norm_one] at h2
  rw [h2]; exact max_eq_left h.le

lemma t4g3_cb (p : ℕ) (hp : p.Prime) : (p : ℤ) ^ 2 ∣ ((2 * p).choose p : ℤ) - 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hv := Nat.add_choose_eq (n + 1) (n + 1) (n + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ'] at hv
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, mul_one] at hv
  have key : (((n + 1 + (n + 1)).choose (n + 1) : ℕ) : ℤ) - 2 =
      ∑ i ∈ range n, (((n + 1).choose (i + 1) : ℕ) : ℤ) * (((n + 1).choose (n + 1 - (i + 1)) : ℕ) : ℤ) := by
    rw [hv]; push_cast; ring
  rw [show 2 * (n + 1) = n + 1 + (n + 1) by ring, key]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  rw [pow_two]
  apply mul_dvd_mul
  · exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
  · exact_mod_cast hp.dvd_choose_self (by omega) (by omega)

lemma t4g3_choose_pred_mod (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (j : ℕ) (hj : j ≤ 2 * m) :
    ((2 * m).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.choose_succ_succ (2 * m) j
    have hdvd : p ∣ (2 * m + 1).choose (j + 1) := by
      rw [← hp]
      exact (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
    have h0 : (((2 * m + 1).choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    rw [h1] at h0
    push_cast at h0
    rw [ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

lemma t4g3_closed (p : ℕ) [Fact p.Prime] (U : ℕ → ℚ_[p]) (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) =
      U j * (2 * (2 * j + 1) ^ 3))
    (j : ℕ) : U j * (4 * j + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) =
      (Nat.centralBinom j : ℚ_[p]) ^ 2 := by
  induction j with
  | zero => simp [hU0]
  | succ j ih =>
    have R1 := hU j
    have R3 : ((j : ℚ_[p]) + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) =
        2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p]) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have R4 : (2 * (j : ℚ_[p]) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) =
        2 * (2 * (2 * j) + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * j)
    have R5 : (2 * (j : ℚ_[p]) + 1 + 1) * (Nat.centralBinom (2 * j + 1 + 1) : ℚ_[p]) =
        2 * (2 * (2 * j + 1) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * j + 1)
    have hM : (2 * (j : ℚ_[p]) + 1) * (2 * j + 2) * (j + 1) * (4 * j + 3) ≠ 0 := by
      have h : (((2 * j + 1) * (2 * j + 2) * (j + 1) * (4 * j + 3) : ℕ) : ℚ_[p]) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * j + 1) * (2 * j + 2) * (j + 1) * (4 * j + 3) ≠ 0)
      push_cast at h
      exact h
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    push_cast
    apply mul_left_cancel₀ hM
    linear_combination
      U (j + 1) * (4 * (j : ℚ_[p]) + 5) * (2 * j + 1) * (j + 1) * (4 * j + 3) * R5 +
      2 * U (j + 1) * (4 * (j : ℚ_[p]) + 5) * (j + 1) * (4 * j + 3) ^ 2 * R4 +
      4 * (4 * (j : ℚ_[p]) + 3) * (4 * j + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) * R1 +
      8 * (4 * (j : ℚ_[p]) + 3) * (2 * j + 1) ^ 3 * ih -
      2 * (2 * (j : ℚ_[p]) + 1) * (4 * j + 3) * ((j + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) +
        2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p])) * R3

theorem t4a_const (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3)) :
    ‖(p : ℚ_[p]) * U m * (2 ^ m / (((2 * m).choose m : ℕ) : ℚ_[p])) ^ 2 - 2 ^ (p - 1)‖ ≤ (p : ℝ)⁻¹ ^ 2 ∧
      ‖(p : ℚ_[p]) * U m - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hpp : p.Prime := Fact.out
  obtain ⟨hq0, hq1, hqp⟩ := t4g3_q p
  obtain ⟨r, hr⟩ := t4g3_cb p hpp
  have hcI : (((2 * p).choose p : ℕ) : ℚ_[p]) = 2 + (p : ℚ_[p]) ^ 2 * (r : ℚ_[p]) := by
    have := congrArg (fun z : ℤ => (z : ℚ_[p])) hr
    push_cast at this
    linear_combination this
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := by
    have := t4g3_unitN p 2 0 (by omega) (by omega); exact_mod_cast this
  have hr1 : ‖(r : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one r
  have hPr : ‖(p : ℚ_[p]) ^ 2 * (r : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    rw [norm_mul, norm_pow, Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) hr1
  have hq2 : (p : ℝ)⁻¹ ^ 2 < 1 := by
    rw [pow_two]; exact mul_lt_one_of_nonneg_of_lt_one_left hq0.le hq1 hq1.le
  have hcn : ‖(2 : ℚ_[p]) + (p : ℚ_[p]) ^ 2 * (r : ℚ_[p])‖ = 1 := by
    have h1 : ‖(2 : ℚ_[p])‖ ≠ ‖(p : ℚ_[p]) ^ 2 * (r : ℚ_[p])‖ := by
      rw [h2]; exact (lt_of_le_of_lt hPr hq2).ne'
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1, h2]
    exact max_eq_left (hPr.trans hq2.le)
  have hc0 : (2 : ℚ_[p]) + (p : ℚ_[p]) ^ 2 * (r : ℚ_[p]) ≠ 0 := by
    intro h; rw [h, norm_zero] at hcn; exact zero_ne_one hcn
  -- p * cb(p) = 2 (4m+1) cb(2m)
  have F2 : (p : ℚ_[p]) * (((2 * p).choose p : ℕ) : ℚ_[p]) =
      2 * (4 * (m : ℚ_[p]) + 1) * (Nat.centralBinom (2 * m) : ℚ_[p]) := by
    have := Nat.succ_mul_centralBinom_succ (2 * m)
    rw [show 2 * m + 1 = p by omega, Nat.centralBinom_eq_two_mul_choose p] at this
    have h' := congrArg (fun t : ℕ => (t : ℚ_[p])) this
    push_cast at h'
    linear_combination h'
  have F1 := t4g3_closed p U hU0 hU m
  rw [Nat.centralBinom_eq_two_mul_choose m] at F1
  have hC0 : (((2 * m).choose m : ℕ) : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hcI] at F2
  have hP0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have key : (p : ℚ_[p]) * U m = 2 * (((2 * m).choose m : ℕ) : ℚ_[p]) ^ 2 *
      (2 + (p : ℚ_[p]) ^ 2 * (r : ℚ_[p]))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hc0]
    apply mul_left_cancel₀ hP0
    linear_combination (p : ℚ_[p]) * U m * F2 + 2 * (p : ℚ_[p]) * F1
  constructor
  · have E : (p : ℚ_[p]) * U m * (2 ^ m / (((2 * m).choose m : ℕ) : ℚ_[p])) ^ 2 - 2 ^ (p - 1) =
        -((2 : ℚ_[p]) ^ m) ^ 2 * ((p : ℚ_[p]) ^ 2 * (r : ℚ_[p])) *
          (2 + (p : ℚ_[p]) ^ 2 * (r : ℚ_[p]))⁻¹ := by
      rw [key, show p - 1 = 2 * m by omega, pow_mul']
      field_simp
      ring
    rw [E, norm_mul, norm_mul, norm_inv, hcn, norm_neg, norm_pow, norm_pow, h2]
    simp only [one_pow, one_mul, inv_one, mul_one]
    exact hPr
  · have hdz : (p : ℤ) ^ 1 ∣ (((2 * m).choose m : ℕ) : ℤ) ^ 2 - 1 := by
      rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [t4g3_choose_pred_mod p m hm m (by omega)]
      rw [← pow_mul, mul_comm, pow_mul]; simp
    have hn := t4g3_zdvd p _ 1 hdz
    push_cast at hn
    have E : (p : ℚ_[p]) * U m - 1 =
        (2 * ((((2 * m).choose m : ℕ) : ℚ_[p]) ^ 2 - 1) - (p : ℚ_[p]) ^ 2 * (r : ℚ_[p])) *
          (2 + (p : ℚ_[p]) ^ 2 * (r : ℚ_[p]))⁻¹ := by
      rw [key]; field_simp; ring
    rw [E, norm_mul, norm_inv, hcn, inv_one, mul_one]
    apply t4g3_sub2
    · rw [norm_mul, h2, one_mul]; simpa using hn
    · exact hPr.trans (by rw [pow_two]; exact mul_le_of_le_one_left hq0.le hq1.le)
lemma t4g3_Ubd (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) =
      U j * (2 * (2 * j + 1) ^ 3)) :
    ∀ j, j ≤ m → ‖U j‖ ≤ p := by
  obtain ⟨hq0, hq1, hqp⟩ := t4g3_q p
  have hU' : ∀ j : ℕ, U (j + 1) * (((j + 1 : ℕ) : ℚ_[p]) * ((4 * j + 3 : ℕ) : ℚ_[p]) *
      ((4 * j + 5 : ℕ) : ℚ_[p])) = U j * (((2 : ℕ) : ℚ_[p]) * ((2 * j + 1 : ℕ) : ℚ_[p]) ^ 3) := by
    intro j
    push_cast
    linear_combination hU j
  have hn : ∀ j : ℕ, ‖U (j + 1)‖ * (‖((j + 1 : ℕ) : ℚ_[p])‖ * ‖((4 * j + 3 : ℕ) : ℚ_[p])‖ *
      ‖((4 * j + 5 : ℕ) : ℚ_[p])‖) = ‖U j‖ * (‖((2 : ℕ) : ℚ_[p])‖ * ‖((2 * j + 1 : ℕ) : ℚ_[p])‖ ^ 3) := by
    intro j
    have h := congrArg norm (hU' j)
    simp only [norm_mul, norm_pow] at h
    exact h
  have h2 : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := t4g3_unitN p 2 0 (by omega) (by omega)
  have U1 : ∀ j, 2 * j < m → ‖U j‖ ≤ 1 := by
    intro j
    induction j with
    | zero => intro _; simp [hU0]
    | succ j ih =>
      intro hj
      have h := hn j
      rw [t4g3_unitN p (j + 1) 0 (by omega) (by omega), t4g3_unitN p (4 * j + 3) 0 (by omega) (by omega),
        t4g3_unitN p (4 * j + 5) 0 (by omega) (by omega), h2,
        t4g3_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [h]
      exact ih (by omega)
  intro j
  induction j with
  | zero => intro _; rw [hU0, norm_one]; exact_mod_cast (Fact.out : p.Prime).one_lt.le
  | succ j ih =>
    intro hj
    by_cases hA : 2 * (j + 1) < m
    · exact le_trans (U1 _ hA) (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have h := hn j
    by_cases hB : 2 * j < m
    · have hy := U1 j hB
      rw [t4g3_unitN p (j + 1) 0 (by omega) (by omega), h2,
        t4g3_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
      rcases (show m = 2 * j + 1 ∨ m = 2 * j + 2 by omega) with hmj | hmj
      · rw [show 4 * j + 3 = p by omega, Padic.norm_p,
          t4g3_unitN p (4 * j + 5) 1 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        apply t4g3_divq p h
        rw [mul_comm, hqp]; exact hy
      · rw [show 4 * j + 5 = p by omega, Padic.norm_p,
          t4g3_unitN p (4 * j + 3) 0 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        apply t4g3_divq p h
        rw [mul_comm, hqp]; exact hy
    · rw [t4g3_unitN p (j + 1) 0 (by omega) (by omega), t4g3_unitN p (4 * j + 3) 1 (by omega) (by omega),
        t4g3_unitN p (4 * j + 5) 1 (by omega) (by omega), h2,
        t4g3_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [h]
      exact ih (by omega)

theorem t4a_refl (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (T : ℕ → ℚ_[p]) (hT0 : T 0 = 1)
    (hT : ∀ j : ℕ, j + 1 < p → T (j + 1) * (16 * ((j : ℚ_[p]) + 1) * (2 * (j : ℚ_[p]) + 2 - p) *
        ((j : ℚ_[p]) + 1 - p)) =
      T j * ((4 * (j : ℚ_[p]) + 1 - 2 * p) * (4 * (j : ℚ_[p]) + 3 - 2 * p) * (2 * (j : ℚ_[p]) + 1 - p))) :
    (∀ j, j ≤ m → ‖(p : ℚ_[p]) * U (m - j) - (p : ℚ_[p]) * U m * T j‖ ≤ (p : ℝ)⁻¹ ^ 2) ∧
      (∀ j, j ≤ m → ‖T j‖ ≤ 1) ∧ (∀ j, m < j → j < p → T j = 0) ∧
      (∀ j, j ≤ m → ‖(p : ℚ_[p]) * U j‖ ≤ 1) := by
  have hpp : p.Prime := Fact.out
  obtain ⟨hq0, hq1, hqp⟩ := t4g3_q p
  have hq2 : (p : ℝ)⁻¹ ^ 2 < 1 := by
    rw [pow_two]; exact mul_lt_one_of_nonneg_of_lt_one_left hq0.le hq1 hq1.le
  have U2 := t4g3_Ubd p hp7 m hm U hU0 hU
  have hIV : ∀ j, j ≤ m → ‖(p : ℚ_[p]) * U j‖ ≤ 1 := by
    intro j hj
    rw [norm_mul, Padic.norm_p]
    calc (p : ℝ)⁻¹ * ‖U j‖ ≤ (p : ℝ)⁻¹ * p := by gcongr; exact U2 j hj
      _ = 1 := hqp
  have hUm : ‖(p : ℚ_[p]) * U m‖ = 1 :=
    t4g3_unit _ (lt_of_le_of_lt (t4a_const p hp7 m hm U hU0 hU).2 hq1)
  -- exact reflection with a factor r ≡ 1 (mod p^2)
  have hkey : ∀ j, j ≤ m → ∃ r : ℚ_[p], U (m - j) = U m * T j * r ∧ ‖r - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    intro j
    induction j with
    | zero => intro _; exact ⟨1, by simp [hT0], by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨r, hr, hr1⟩ := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
      have hPK : (p : ℚ_[p]) = 2 * (k : ℚ_[p]) + 2 * j + 3 := by
        have : p = 2 * k + 2 * j + 3 := by omega
        exact_mod_cast this
      have he : ‖(2 * (j : ℚ_[p]) + 2 - p)‖ = 1 := by
        have : (2 * (j : ℚ_[p]) + 2 - p) = -(((2 * k + 1 : ℕ) : ℚ_[p])) := by
          rw [hPK]; push_cast; ring
        rw [this, norm_neg]
        exact t4g3_unitN p _ 0 (by omega) (by omega)
      have he0 : (2 * (j : ℚ_[p]) + 2 - p) ≠ 0 := by
        intro h; rw [h, norm_zero] at he; exact zero_ne_one he
      refine ⟨r * (4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - p) / (2 * (j : ℚ_[p]) + 2 - p) ^ 2), ?_, ?_⟩
      · have hUk := hU k
        rw [hk] at hr
        have hTj := hT j (by omega)
        rw [show m - (j + 1) = k by omega]
        have h1 : (2 * (k : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
        have h2 : ((j : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
        have h5 : (2 * (k : ℚ_[p]) + j + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + j + 2 ≠ 0)
        have h4 : ((j : ℚ_[p]) + 1 - p) ≠ 0 := by
          rw [hPK]; intro h; apply h5; linear_combination -h
        have target : U k * (2 * (j : ℚ_[p]) + 2 - p) ^ 2 =
            U m * T (j + 1) * r * (4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - p)) := by
          have hW : (2 * (2 * (k : ℚ_[p]) + 1) ^ 3) * (16 * ((j : ℚ_[p]) + 1) *
              (2 * (j : ℚ_[p]) + 2 - p) * ((j : ℚ_[p]) + 1 - p)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 h1))
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2) he0) h4)
          apply mul_right_cancel₀ hW
          rw [hPK] at hTj ⊢
          linear_combination
            (-(16 * ((j : ℚ_[p]) + 1) * (2 * (j : ℚ_[p]) + 2 - (2 * (k : ℚ_[p]) + 2 * j + 3)) *
              ((j : ℚ_[p]) + 1 - (2 * (k : ℚ_[p]) + 2 * j + 3)) *
              (2 * (j : ℚ_[p]) + 2 - (2 * (k : ℚ_[p]) + 2 * j + 3)) ^ 2)) * hUk +
            (((k : ℚ_[p]) + 1) * (4 * k + 3) * (4 * k + 5) *
              (16 * ((j : ℚ_[p]) + 1) * (2 * (j : ℚ_[p]) + 2 - (2 * (k : ℚ_[p]) + 2 * j + 3)) *
              ((j : ℚ_[p]) + 1 - (2 * (k : ℚ_[p]) + 2 * j + 3)) *
              (2 * (j : ℚ_[p]) + 2 - (2 * (k : ℚ_[p]) + 2 * j + 3)) ^ 2)) * hr -
            (U m * r * (4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - (2 * (k : ℚ_[p]) + 2 * j + 3))) *
              (2 * (2 * (k : ℚ_[p]) + 1) ^ 3)) * hTj
        calc U k = U k * (2 * (j : ℚ_[p]) + 2 - p) ^ 2 / (2 * (j : ℚ_[p]) + 2 - p) ^ 2 :=
              (mul_div_cancel_right₀ _ (pow_ne_zero 2 he0)).symm
          _ = _ := by rw [target]; ring
      · have hf : 4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - p) / (2 * (j : ℚ_[p]) + 2 - p) ^ 2 - 1 =
            -((p : ℚ_[p]) ^ 2) * ((2 * (j : ℚ_[p]) + 2 - p) ^ 2)⁻¹ := by
          rw [div_sub_one (pow_ne_zero 2 he0), div_eq_mul_inv]; congr 1; ring
        have hf1 : ‖4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - p) / (2 * (j : ℚ_[p]) + 2 - p) ^ 2 - 1‖ ≤
            (p : ℝ)⁻¹ ^ 2 := by
          rw [hf, norm_mul, norm_neg, norm_inv, norm_pow, norm_pow, he, Padic.norm_p]; simp
        have hfn : ‖4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - p) / (2 * (j : ℚ_[p]) + 2 - p) ^ 2‖ ≤ 1 := by
          have := t4g3_add2 (B := 1) (a := 1) (by rw [norm_one]) (hf1.trans hq2.le)
          rwa [add_sub_cancel] at this
        have : r * (4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - p) / (2 * (j : ℚ_[p]) + 2 - p) ^ 2) - 1 =
            (r - 1) * (4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - p) / (2 * (j : ℚ_[p]) + 2 - p) ^ 2) +
            (4 * ((j : ℚ_[p]) + 1) * ((j : ℚ_[p]) + 1 - p) / (2 * (j : ℚ_[p]) + 2 - p) ^ 2 - 1) := by ring
        rw [this]
        exact t4g3_add2 (t4g3_mul1' hr1 hfn) hf1
  have hboth : ∀ j, j ≤ m → ‖(p : ℚ_[p]) * U m * T j‖ ≤ 1 ∧
      ‖(p : ℚ_[p]) * U (m - j) - (p : ℚ_[p]) * U m * T j‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    intro j hj
    obtain ⟨r, hr, hr1⟩ := hkey j hj
    have hrn : ‖r‖ = 1 := t4g3_unit r (lt_of_le_of_lt hr1 hq2)
    have e1 : (p : ℚ_[p]) * U (m - j) = ((p : ℚ_[p]) * U m * T j) * r := by rw [hr]; ring
    have hA : ‖(p : ℚ_[p]) * U m * T j‖ ≤ 1 := by
      have h := hIV (m - j) (by omega)
      rwa [e1, norm_mul, hrn, mul_one] at h
    refine ⟨hA, ?_⟩
    rw [e1, show (p : ℚ_[p]) * U m * T j * r - (p : ℚ_[p]) * U m * T j =
      ((p : ℚ_[p]) * U m * T j) * (r - 1) by ring, norm_mul]
    calc ‖(p : ℚ_[p]) * U m * T j‖ * ‖r - 1‖ ≤ 1 * (p : ℝ)⁻¹ ^ 2 := by gcongr
      _ = _ := one_mul _
  refine ⟨fun j hj => (hboth j hj).2, ?_, ?_, hIV⟩
  · intro j hj
    have h := (hboth j hj).1
    rwa [norm_mul, hUm, one_mul] at h
  · have hP : (p : ℚ_[p]) = 2 * (m : ℚ_[p]) + 1 := by exact_mod_cast hm
    have hz : ∀ d, m + 1 + d < p → T (m + 1 + d) = 0 := by
      intro d
      induction d with
      | zero =>
        intro hd
        have h := hT m (by omega)
        rw [hP] at h
        have hm0 : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hm1 : (m : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
        have h' : T (m + 1) * (-16 * (m : ℚ_[p]) * ((m : ℚ_[p]) + 1)) = 0 := by
          linear_combination h
        rw [add_zero]
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact h''
        · exfalso; exact mul_ne_zero (mul_ne_zero (by norm_num) hm0) hm1 h''
      | succ d ih =>
        intro hd
        have h0 := ih (by omega)
        have h := hT (m + 1 + d) (by omega)
        rw [h0, zero_mul] at h
        rw [show m + 1 + (d + 1) = m + 1 + d + 1 by ring]
        have a1 : ((m + 1 + d : ℕ) : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 + d + 1 ≠ 0)
        have a2 : 2 * ((m + 1 + d : ℕ) : ℚ_[p]) + 2 - p ≠ 0 := by
          rw [hP]; intro h'
          have : ((2 * d + 3 : ℕ) : ℚ_[p]) = 0 := by push_cast at h' ⊢; linear_combination h'
          exact (by omega : 2 * d + 3 ≠ 0) (by exact_mod_cast this)
        have a3 : ((m + 1 + d : ℕ) : ℚ_[p]) + 1 - p ≠ 0 := by
          intro h'
          have : ((m + 1 + d + 1 : ℕ) : ℚ_[p]) = ((p : ℕ) : ℚ_[p]) := by push_cast at h' ⊢; linear_combination h'
          have := Nat.cast_injective this
          omega
        rcases mul_eq_zero.mp h with h'' | h''
        · exact h''
        · exfalso
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) a1) a2) a3 h''
    intro j hj1 hj2
    have := hz (j - (m + 1)) (by omega)
    rwa [show m + 1 + (j - (m + 1)) = j by omega] at this

/-! ===== group g4 ===== -/
lemma t4g4_add2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a + b‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma t4g4_sub2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a - b‖ ≤ B := by
  rw [sub_eq_add_neg]; exact t4g4_add2 ha (by rwa [norm_neg])

lemma t4g4_mul1 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ B) :
    ‖a * b‖ ≤ B := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

lemma t4g4_mul1' {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ B := by
  rw [mul_comm]; exact t4g4_mul1 hb ha

lemma t4g4_normN (p : ℕ) [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) : ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out]; exact h

lemma t4g4_ndvd (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (a b : ℕ) : ¬ p ∣ 2 ^ a * 3 ^ b := by
  have hpp : p.Prime := Fact.out
  intro h
  rcases (Nat.Prime.dvd_mul hpp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega

lemma t4g4_norm2 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := t4g4_normN p (2 ^ 1 * 3 ^ 0) (t4g4_ndvd p hp7 1 0); norm_num at this; exact this

lemma t4g4_norm4 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(4 : ℚ_[p])‖ = 1 := by
  have := t4g4_normN p (2 ^ 2 * 3 ^ 0) (t4g4_ndvd p hp7 2 0); norm_num at this; exact this

lemma t4g4_norm18 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(18 : ℚ_[p])‖ = 1 := by
  have := t4g4_normN p (2 ^ 1 * 3 ^ 2) (t4g4_ndvd p hp7 1 2); norm_num at this; exact this

lemma t4g4_norm1296 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(1296 : ℚ_[p])‖ = 1 := by
  have := t4g4_normN p (2 ^ 4 * 3 ^ 4) (t4g4_ndvd p hp7 4 4); norm_num at this; exact this

lemma t4g4_one_sub (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : ‖1 - x‖ ≤ 1 :=
  t4g4_sub2 (by rw [norm_one]) hx

lemma t4g4_powle (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx


lemma t4g4_zle {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one x

lemma t4g4_natle {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  exact_mod_cast Padic.norm_int_le_one (p := p) (n : ℤ)

lemma t4g4_unit (p : ℕ) [Fact p.Prime] (n : ℕ) (h0 : 0 < n) (hn : n < p) : ‖(n : ℚ_[p])‖ = 1 :=
  t4g4_normN p n (fun h => absurd (Nat.le_of_dvd h0 h) (by omega))

lemma t4g4_inv_le1 (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ ≤ 1 := by
  have hpp : p.Prime := Fact.out
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_lt.le)

lemma t4g4_sq_le (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ :=
  pow_le_of_le_one (by positivity) (t4g4_inv_le1 p) (by norm_num)

lemma t4g4_sq_le1 (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ ^ 2 ≤ 1 :=
  (t4g4_sq_le p).trans (t4g4_inv_le1 p)

lemma t4g4_pm {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : ‖(p : ℚ_[p]) * x‖ ≤ (p : ℝ)⁻¹ := by
  rw [norm_mul, Padic.norm_p]; exact mul_le_of_le_one_right (by positivity) hx

lemma t4g4_mulB {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ)⁻¹) (hy : ‖y‖ ≤ (p : ℝ)⁻¹) :
    ‖x * y‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  rw [norm_mul, pow_two]; exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

lemma t4g4_pdiv (p : ℕ) [Fact p.Prime] (n : ℕ) (h0 : 0 < n) (hn : n < p) :
    ‖(p : ℚ_[p]) / (n : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [norm_div, Padic.norm_p, t4g4_unit p n h0 hn, div_one]

lemma t4g4_c {p : ℕ} [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : ℤ_[p]) : ℚ_[p]) = (OfNat.ofNat n : ℚ_[p]) :=
  PadicInt.coe_natCast n

/-- Lemma 4 core: modulo p^2, c_k(α,γ) is affine in (pα, pγ) with coefficients independent of α, γ. -/
lemma t4g4_lin (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ∀ k, k < p → ∃ B A C : ℤ_[p],
    ∀ (c : ℕ → ℚ_[p]) (α γ : ℚ_[p]), ‖α‖ ≤ 1 → ‖γ‖ ≤ 1 → c 0 = 1 →
    (∀ k : ℕ, k + 1 < p → c (k + 1) * (16 * ((k : ℚ_[p]) + 1) * ((k : ℚ_[p]) + 1 + γ * p)) =
      c k * ((4 * (k : ℚ_[p]) + 1 + 4 * α * p) * (4 * (k : ℚ_[p]) + 3 + 4 * α * p))) →
    ‖c k - ((B : ℚ_[p]) + p * (α * A - γ * C))‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hpp : p.Prime := Fact.out
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, 0, 0, ?_⟩
    intro c α γ _ _ h0 _
    rw [h0]; simp
  | succ k ih =>
    intro hk
    obtain ⟨B, A, C, hc⟩ := ih (by omega)
    have h16 : ¬ p ∣ 16 := by
      have := t4g4_ndvd p hp7 4 0; norm_num at this; exact this
    have hk1 : ¬ p ∣ (k + 1) := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hd0 : ‖((16 * (k + 1) ^ 2 : ℕ) : ℚ_[p])‖ = 1 := by
      apply t4g4_normN
      intro h
      rcases (Nat.Prime.dvd_mul hpp).mp h with h | h
      · exact h16 h
      · exact hk1 (hpp.dvd_of_dvd_pow h)
    have hu : IsUnit ((16 * (k + 1) ^ 2 : ℕ) : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_def]; exact_mod_cast hd0
    have hinvZ : ((16 * (k + 1) ^ 2 : ℕ) : ℤ_[p]) * (↑hu.unit⁻¹ : ℤ_[p]) = 1 := hu.mul_val_inv
    set di : ℤ_[p] := ↑hu.unit⁻¹ with hdi_def
    have hinvQ : (16 * ((k : ℚ_[p]) + 1) ^ 2) * (di : ℚ_[p]) = 1 := by
      have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hinvZ
      push_cast at this; exact this
    clear_value di
    refine ⟨B * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) * di,
      (A * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) +
        B * (4 * (4 * (k : ℤ_[p]) + 1) + 4 * (4 * (k : ℤ_[p]) + 3))) * di,
      (C * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) +
        B * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) * (16 * ((k : ℤ_[p]) + 1)) * di) * di, ?_⟩
    intro c α γ hα hγ h0 hrec
    have e := hc c α γ hα hγ h0 hrec
    have hr := hrec k hk
    obtain ⟨a, rfl⟩ : ∃ a : ℤ_[p], (a : ℚ_[p]) = α := ⟨⟨α, hα⟩, rfl⟩
    obtain ⟨g, rfl⟩ : ∃ g : ℤ_[p], (g : ℚ_[p]) = γ := ⟨⟨γ, hγ⟩, rfl⟩
    -- integral auxiliary quantities
    have hD : ‖16 * ((k : ℚ_[p]) + 1) * ((k : ℚ_[p]) + 1 + (g : ℚ_[p]) * p)‖ = 1 := by
      have hq : ‖((k : ℚ_[p]) + 1)‖ = 1 := by
        have := t4g4_unit p (k + 1) (by omega) hk; push_cast at this; exact this
      have h16' : ‖(16 : ℚ_[p])‖ = 1 := by
        have := t4g4_normN p 16 h16; push_cast at this; exact this
      have hgp : ‖(g : ℚ_[p]) * p‖ ≤ (p : ℝ)⁻¹ := by rw [mul_comm]; exact t4g4_pm (t4g4_zle g)
      have hs : ‖((k : ℚ_[p]) + 1 + (g : ℚ_[p]) * p)‖ = 1 := by
        apply le_antisymm
        · exact t4g4_add2 (le_of_eq hq) (hgp.trans (t4g4_inv_le1 p))
        · by_contra hlt0
          have hlt := lt_of_not_ge hlt0
          have : ‖((k : ℚ_[p]) + 1)‖ < 1 := by
            have e2 : ((k : ℚ_[p]) + 1) = ((k : ℚ_[p]) + 1 + (g : ℚ_[p]) * p) + -((g : ℚ_[p]) * p) := by ring
            rw [e2]
            refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt ?_)
            rw [norm_neg]
            exact lt_of_le_of_lt hgp (inv_lt_one_of_one_lt₀ (by exact_mod_cast hpp.one_lt))
          rw [hq] at this; exact lt_irrefl _ this
      rw [norm_mul, norm_mul, h16', hq, hs]; norm_num
    have hN : ‖(4 * (k : ℚ_[p]) + 1 + 4 * (a : ℚ_[p]) * (p : ℚ_[p])) * (4 * (k : ℚ_[p]) + 3 + 4 * (a : ℚ_[p]) * (p : ℚ_[p]))‖ ≤ 1 := by
      have : (4 * (k : ℚ_[p]) + 1 + 4 * (a : ℚ_[p]) * (p : ℚ_[p])) * (4 * (k : ℚ_[p]) + 3 + 4 * (a : ℚ_[p]) * (p : ℚ_[p])) = (((4 * (k : ℤ_[p]) + 1 + 4 * a * (p : ℤ_[p])) * (4 * (k : ℤ_[p]) + 3 + 4 * a * (p : ℤ_[p])) : ℤ_[p]) : ℚ_[p]) := rfl
      rw [this]; exact t4g4_zle _
    have hX : ‖((a : ℚ_[p]) * (A : ℚ_[p]) - (g : ℚ_[p]) * (C : ℚ_[p])) * (a : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * (a : ℚ_[p]) ^ 2 * 16 + (p : ℚ_[p]) * ((a : ℚ_[p]) * (A : ℚ_[p]) - (g : ℚ_[p]) * (C : ℚ_[p])) * (a : ℚ_[p]) ^ 2 * 16 - ((a : ℚ_[p]) * (((A : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3))) * (di : ℚ_[p])) - (g : ℚ_[p]) * (((C : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) * (16 * ((k : ℚ_[p]) + 1)) * (di : ℚ_[p])) * (di : ℚ_[p]))) * (g : ℚ_[p]) * (16 * ((k : ℚ_[p]) + 1))‖ ≤ 1 := by
      have : ((a : ℚ_[p]) * (A : ℚ_[p]) - (g : ℚ_[p]) * (C : ℚ_[p])) * (a : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * (a : ℚ_[p]) ^ 2 * 16 + (p : ℚ_[p]) * ((a : ℚ_[p]) * (A : ℚ_[p]) - (g : ℚ_[p]) * (C : ℚ_[p])) * (a : ℚ_[p]) ^ 2 * 16 - ((a : ℚ_[p]) * (((A : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3))) * (di : ℚ_[p])) - (g : ℚ_[p]) * (((C : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) * (16 * ((k : ℚ_[p]) + 1)) * (di : ℚ_[p])) * (di : ℚ_[p]))) * (g : ℚ_[p]) * (16 * ((k : ℚ_[p]) + 1)) = (((a * A - g * C) * a * (4 * (4 * (k : ℤ_[p]) + 1) + 4 * (4 * (k : ℤ_[p]) + 3)) + B * a ^ 2 * 16 + (p : ℤ_[p]) * (a * A - g * C) * a ^ 2 * 16 - (a * ((A * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) + B * (4 * (4 * (k : ℤ_[p]) + 1) + 4 * (4 * (k : ℤ_[p]) + 3))) * di) - g * ((C * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) + B * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) * (16 * ((k : ℤ_[p]) + 1)) * di) * di)) * g * (16 * ((k : ℤ_[p]) + 1)) : ℤ_[p]) : ℚ_[p]) := rfl
      rw [this]; exact t4g4_zle _
    have hT1 : ((B * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) * di : ℤ_[p]) : ℚ_[p]) = (B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) * (di : ℚ_[p]) := rfl
    have hT2 : (((A * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) + B * (4 * (4 * (k : ℤ_[p]) + 1) + 4 * (4 * (k : ℤ_[p]) + 3))) * di : ℤ_[p]) : ℚ_[p]) = ((A : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3))) * (di : ℚ_[p]) := rfl
    have hT3 : (((C * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) + B * ((4 * (k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + 3)) * (16 * ((k : ℤ_[p]) + 1)) * di) * di : ℤ_[p]) : ℚ_[p]) = ((C : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) * (16 * ((k : ℚ_[p]) + 1)) * (di : ℚ_[p])) * (di : ℚ_[p]) := rfl
    rw [hT1, hT2, hT3]
    have key : (c (k + 1) - ((B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) * (di : ℚ_[p]) + (p : ℚ_[p]) * ((a : ℚ_[p]) * (((A : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3))) * (di : ℚ_[p])) - (g : ℚ_[p]) * (((C : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) * (16 * ((k : ℚ_[p]) + 1)) * (di : ℚ_[p])) * (di : ℚ_[p]))))) * (16 * ((k : ℚ_[p]) + 1) * ((k : ℚ_[p]) + 1 + (g : ℚ_[p]) * (p : ℚ_[p]))) =
        (c k - ((B : ℚ_[p]) + (p : ℚ_[p]) * ((a : ℚ_[p]) * (A : ℚ_[p]) - (g : ℚ_[p]) * (C : ℚ_[p])))) * ((4 * (k : ℚ_[p]) + 1 + 4 * (a : ℚ_[p]) * (p : ℚ_[p])) * (4 * (k : ℚ_[p]) + 3 + 4 * (a : ℚ_[p]) * (p : ℚ_[p]))) + (p : ℚ_[p]) ^ 2 * (((a : ℚ_[p]) * (A : ℚ_[p]) - (g : ℚ_[p]) * (C : ℚ_[p])) * (a : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * (a : ℚ_[p]) ^ 2 * 16 + (p : ℚ_[p]) * ((a : ℚ_[p]) * (A : ℚ_[p]) - (g : ℚ_[p]) * (C : ℚ_[p])) * (a : ℚ_[p]) ^ 2 * 16 - ((a : ℚ_[p]) * (((A : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3))) * (di : ℚ_[p])) - (g : ℚ_[p]) * (((C : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) * (16 * ((k : ℚ_[p]) + 1)) * (di : ℚ_[p])) * (di : ℚ_[p]))) * (g : ℚ_[p]) * (16 * ((k : ℚ_[p]) + 1))) := by
      linear_combination hr - ((B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (p : ℚ_[p]) * ((a : ℚ_[p]) * (A : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) - (g : ℚ_[p]) * (C : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) + (a : ℚ_[p]) * (B : ℚ_[p]) * (4 * (4 * (k : ℚ_[p]) + 1) + 4 * (4 * (k : ℚ_[p]) + 3)) - (g : ℚ_[p]) * (B : ℚ_[p]) * ((4 * (k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + 3)) * (16 * ((k : ℚ_[p]) + 1)) * (di : ℚ_[p]))) * hinvQ
    have hb := congrArg norm key
    rw [norm_mul, hD, mul_one] at hb
    rw [hb]
    apply t4g4_add2
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hN |>.trans e
    · rw [norm_mul, norm_pow, Padic.norm_p]; exact mul_le_of_le_one_right (by positivity) hX

theorem t4a_4a (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (G Hh H Ht : ℕ → ℚ_[p])
    (hG0 : G 0 = 1)
    (hG : ∀ k : ℕ, k + 1 < p → G (k + 1) * (8 * ((k : ℚ_[p]) + 1) * (2 * (k : ℚ_[p]) + 2 - p)) =
      G k * ((4 * (k : ℚ_[p]) + 1 - 2 * p) * (4 * (k : ℚ_[p]) + 3 - 2 * p)))
    (hHh0 : Hh 0 = 1)
    (hHh : ∀ k : ℕ, k + 1 < p → Hh (k + 1) * (16 * ((k : ℚ_[p]) + 1) ^ 2) =
      Hh k * ((4 * (k : ℚ_[p]) + 1 + p) * (4 * (k : ℚ_[p]) + 3 + p)))
    (hH0 : H 0 = 1)
    (hH : ∀ k : ℕ, k + 1 < p → H (k + 1) * (16 * ((k : ℚ_[p]) + 1) ^ 2) =
      H k * ((4 * (k : ℚ_[p]) + 1 - p) * (4 * (k : ℚ_[p]) + 3 - p)))
    (hHt0 : Ht 0 = 1)
    (hHt : ∀ k : ℕ, k + 1 < p → Ht (k + 1) * (8 * ((k : ℚ_[p]) + 1) * (2 * (k : ℚ_[p]) + 2 - p)) =
      Ht k * ((4 * (k : ℚ_[p]) + 1 - p) * (4 * (k : ℚ_[p]) + 3 - p))) :
    ∀ k, k < p → ‖2 * G k + Hh k - H k - 2 * Ht k‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  intro k hk
  obtain ⟨B, A, C, hc⟩ := t4g4_lin p hp7 k hk
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := t4g4_norm2 p hp7
  have h4 : ‖(4 : ℚ_[p])‖ = 1 := t4g4_norm4 p hp7
  have hh : ‖(-1 / 2 : ℚ_[p])‖ ≤ 1 := by rw [norm_div, norm_neg, norm_one, h2]; norm_num
  have hq : ‖(1 / 4 : ℚ_[p])‖ ≤ 1 := by rw [norm_div, norm_one, h4]; norm_num
  have hq' : ‖(-1 / 4 : ℚ_[p])‖ ≤ 1 := by rw [norm_div, norm_neg, norm_one, h4]; norm_num
  have h0 : ‖(0 : ℚ_[p])‖ ≤ 1 := by simp
  have eG := hc G (-1 / 2) (-1 / 2) hh hh hG0 (fun j hj => by linear_combination hG j hj)
  have eHh := hc Hh (1 / 4) 0 hq h0 hHh0 (fun j hj => by linear_combination hHh j hj)
  have eH := hc H (-1 / 4) 0 hq' h0 hH0 (fun j hj => by linear_combination hH j hj)
  have eHt := hc Ht (-1 / 4) (-1 / 2) hq' hh hHt0 (fun j hj => by linear_combination hHt j hj)
  have hid : 2 * G k + Hh k - H k - 2 * Ht k =
      2 * (G k - ((B : ℚ_[p]) + p * (-1 / 2 * A - -1 / 2 * C))) +
      (Hh k - ((B : ℚ_[p]) + p * (1 / 4 * A - 0 * C))) -
      (H k - ((B : ℚ_[p]) + p * (-1 / 4 * A - 0 * C))) -
      2 * (Ht k - ((B : ℚ_[p]) + p * (-1 / 4 * A - -1 / 2 * C))) := by ring
  rw [hid]
  exact t4g4_sub2 (t4g4_sub2 (t4g4_add2 (t4g4_mul1 h2.le eG) eHh) eH) (t4g4_mul1 h2.le eHt)

theorem t4a_cmp1 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (c c' : ℕ → ℚ_[p]) (α γ α' γ' : ℚ_[p])
    (hα : ‖α‖ ≤ 1) (hγ : ‖γ‖ ≤ 1) (hα' : ‖α'‖ ≤ 1) (hγ' : ‖γ'‖ ≤ 1)
    (hc0 : c 0 = 1)
    (hc : ∀ k : ℕ, k + 1 < p → c (k + 1) * (16 * ((k : ℚ_[p]) + 1) * ((k : ℚ_[p]) + 1 + γ * p)) =
      c k * ((4 * (k : ℚ_[p]) + 1 + 4 * α * p) * (4 * (k : ℚ_[p]) + 3 + 4 * α * p)))
    (hc0' : c' 0 = 1)
    (hc' : ∀ k : ℕ, k + 1 < p → c' (k + 1) * (16 * ((k : ℚ_[p]) + 1) * ((k : ℚ_[p]) + 1 + γ' * p)) =
      c' k * ((4 * (k : ℚ_[p]) + 1 + 4 * α' * p) * (4 * (k : ℚ_[p]) + 3 + 4 * α' * p))) :
    ∀ k, k < p → ‖c k‖ ≤ 1 ∧ ‖c k - c' k‖ ≤ (p : ℝ)⁻¹ := by
  intro k hk
  obtain ⟨B, A, C, hl⟩ := t4g4_lin p hp7 k hk
  have e := hl c α γ hα hγ hc0 hc
  have e' := hl c' α' γ' hα' hγ' hc0' hc'
  have hs : ‖α * (A : ℚ_[p]) - γ * C‖ ≤ 1 :=
    t4g4_sub2 (t4g4_mul1 hα (t4g4_zle A)) (t4g4_mul1 hγ (t4g4_zle C))
  have hs' : ‖α' * (A : ℚ_[p]) - γ' * C‖ ≤ 1 :=
    t4g4_sub2 (t4g4_mul1 hα' (t4g4_zle A)) (t4g4_mul1 hγ' (t4g4_zle C))
  constructor
  · have hid : c k = (c k - ((B : ℚ_[p]) + p * (α * A - γ * C))) + ((B : ℚ_[p]) + p * (α * A - γ * C)) := by
      ring
    rw [hid]
    exact t4g4_add2 (e.trans (t4g4_sq_le1 p))
      (t4g4_add2 (t4g4_zle B) ((t4g4_pm hs).trans (t4g4_inv_le1 p)))
  · have hid : c k - c' k = (c k - ((B : ℚ_[p]) + p * (α * A - γ * C))) -
        (c' k - ((B : ℚ_[p]) + p * (α' * A - γ' * C))) + p * ((α * A - γ * C) - (α' * A - γ' * C)) := by
      ring
    rw [hid]
    exact t4g4_add2 (t4g4_sub2 (e.trans (t4g4_sq_le p)) (e'.trans (t4g4_sq_le p)))
      (t4g4_pm (t4g4_sub2 hs hs'))

/-- auxiliary for Lemma 6: e_i + p/(2i) = O(p^2). -/
lemma t4g4_E (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (E : ℕ → ℚ_[p])
    (hE0 : E 0 = 1) (hE : ∀ k : ℕ, E (k + 1) * ((k : ℚ_[p]) + 1) = E k * ((k : ℚ_[p]) - (p : ℚ_[p]) / 2)) :
    ∀ i, 1 ≤ i → i < p → ‖E i + (p : ℚ_[p]) / (2 * (i : ℚ_[p]))‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    have h := hE 0
    rw [hE0] at h
    push_cast at h ⊢
    have : E 1 + (p : ℚ_[p]) / (2 * 1) = 0 := by linear_combination h
    rw [this, norm_zero]; positivity
  | succ i hi ih =>
    intro hip
    have e := ih (by omega)
    have hiu : ‖(i : ℚ_[p])‖ = 1 := t4g4_unit p i (by omega) (by omega)
    have hi1u : ‖((i : ℚ_[p]) + 1)‖ = 1 := by
      have := t4g4_unit p (i + 1) (by omega) hip; push_cast at this; exact this
    have hi0 : (i : ℚ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at hiu; exact zero_ne_one hiu
    have hi10 : (i : ℚ_[p]) + 1 ≠ 0 := by intro h; rw [h, norm_zero] at hi1u; exact zero_ne_one hi1u
    have h1 : (i : ℚ_[p]) * (i : ℚ_[p])⁻¹ = 1 := mul_inv_cancel₀ hi0
    have h2 : (2 * ((i : ℚ_[p]) + 1)) * (2 * ((i : ℚ_[p]) + 1))⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hi10)
    have key : (E (i + 1) + (p : ℚ_[p]) / (2 * ((i + 1 : ℕ) : ℚ_[p]))) * ((i : ℚ_[p]) + 1) =
        (E i + (p : ℚ_[p]) / (2 * (i : ℚ_[p]))) * ((i : ℚ_[p]) - (p : ℚ_[p]) / 2) +
          (p : ℚ_[p]) * (p : ℚ_[p]) / (4 * (i : ℚ_[p])) := by
      push_cast
      linear_combination hE i + (p : ℚ_[p]) / 2 * h2 - (p : ℚ_[p]) / 2 * h1
    have hb := congrArg norm key
    rw [norm_mul, hi1u, mul_one] at hb
    rw [hb]
    have hm : ‖(i : ℚ_[p]) - (p : ℚ_[p]) / 2‖ ≤ 1 := by
      apply t4g4_sub2 hiu.le
      rw [norm_div, Padic.norm_p, t4g4_norm2 p hp7, div_one]; exact t4g4_inv_le1 p
    apply t4g4_add2 (t4g4_mul1' e hm)
    rw [mul_div_assoc]
    apply t4g4_mulB (le_of_eq Padic.norm_p)
    rw [norm_div, Padic.norm_p, norm_mul, t4g4_norm4 p hp7, hiu]; norm_num

theorem t4a_euler_cong (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (H Hh E : ℕ → ℚ_[p])
    (hE0 : E 0 = 1) (hE : ∀ k : ℕ, E (k + 1) * ((k : ℚ_[p]) + 1) = E k * ((k : ℚ_[p]) - (p : ℚ_[p]) / 2))
    (hEul : ∀ n : ℕ, H n = ∑ i ∈ range (n + 1), E i * Hh (n - i))
    (hHh : ∀ k, k < p → ‖Hh k‖ ≤ 1 ∧ ‖Hh k - H k‖ ≤ (p : ℝ)⁻¹) :
    ∀ k, k < p → ‖Hh k - H k - (p : ℚ_[p]) / 2 * ∑ l ∈ Ico 1 (k + 1), H (k - l) / (l : ℚ_[p])‖ ≤
      (p : ℝ)⁻¹ ^ 2 := by
  intro k hk
  have hsplit : H k = Hh k + ∑ i ∈ Ico 1 (k + 1), E i * Hh (k - i) := by
    rw [hEul, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), hE0]; simp
  have h2 : ∑ i ∈ Ico 1 (k + 1), ((E i + (p : ℚ_[p]) / (2 * (i : ℚ_[p]))) * Hh (k - i) -
      (p : ℚ_[p]) / (2 * (i : ℚ_[p])) * (Hh (k - i) - H (k - i))) =
      ∑ i ∈ Ico 1 (k + 1), E i * Hh (k - i) +
        (p : ℚ_[p]) / 2 * ∑ l ∈ Ico 1 (k + 1), H (k - l) / (l : ℚ_[p]) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hid : Hh k - H k - (p : ℚ_[p]) / 2 * ∑ l ∈ Ico 1 (k + 1), H (k - l) / (l : ℚ_[p]) =
      -∑ i ∈ Ico 1 (k + 1), ((E i + (p : ℚ_[p]) / (2 * (i : ℚ_[p]))) * Hh (k - i) -
        (p : ℚ_[p]) / (2 * (i : ℚ_[p])) * (Hh (k - i) - H (k - i))) := by
    rw [hsplit, h2]; ring
  rw [hid, norm_neg]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  rw [mem_Ico] at hi
  have hHi := hHh (k - i) (by omega)
  apply t4g4_sub2 (t4g4_mul1' (t4g4_E p hp7 E hE0 hE i hi.1 (by omega)) hHi.1)
  apply t4g4_mulB _ hHi.2
  rw [norm_div, Padic.norm_p, norm_mul, t4g4_norm2 p hp7, t4g4_unit p i (by omega) (by omega)]; norm_num

theorem t4a_square (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (G Ht H M : ℕ → ℚ_[p])
    (hG : ∀ k, k < p → ‖G k - Ht k + (p : ℚ_[p]) / 4 * M k‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hHt : ∀ k, k < p → ‖Ht k‖ ≤ 1 ∧ ‖Ht k - H k‖ ≤ (p : ℝ)⁻¹) (hM : ∀ k, k < p → ‖M k‖ ≤ 1)
    (n : ℕ) (hn : n < p) :
    ‖∑ k ∈ range (n + 1), G k * G (n - k) - ∑ k ∈ range (n + 1), Ht k * Ht (n - k) +
      (p : ℚ_[p]) / 2 * ∑ k ∈ range (n + 1), H k * M (n - k)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  set q : ℚ_[p] := (p : ℚ_[p]) / 4 with hq_def
  have hq : ‖q‖ ≤ (p : ℝ)⁻¹ := by rw [hq_def, norm_div, Padic.norm_p, t4g4_norm4 p hp7, div_one]
  have hq1 : ‖q‖ ≤ 1 := hq.trans (t4g4_inv_le1 p)
  have hrefl : ∑ k ∈ range (n + 1), M k * H (n - k) = ∑ k ∈ range (n + 1), H k * M (n - k) := by
    rw [← Finset.sum_range_reflect (fun k => H k * M (n - k)) (n + 1)]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]; ring
  have hid : ∑ k ∈ range (n + 1), G k * G (n - k) - ∑ k ∈ range (n + 1), Ht k * Ht (n - k) +
      (p : ℚ_[p]) / 2 * ∑ k ∈ range (n + 1), H k * M (n - k) =
      ∑ k ∈ range (n + 1), (G k * G (n - k) - Ht k * Ht (n - k) +
        q * (H k * M (n - k) + M k * H (n - k))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrefl, hq_def]; ring
  rw [hid]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k hk
  rw [mem_range] at hk
  have hk' : k < p := by omega
  have hj' : n - k < p := by omega
  set d : ℕ → ℚ_[p] := fun i => G i - Ht i + q * M i with hd
  set δ : ℕ → ℚ_[p] := fun i => Ht i - H i with hδ
  have hterm : G k * G (n - k) - Ht k * Ht (n - k) + q * (H k * M (n - k) + M k * H (n - k)) =
      Ht k * d (n - k) + d k * Ht (n - k) + d k * d (n - k) - q * M k * d (n - k) -
        q * M (n - k) * d k + q * q * (M k * M (n - k)) - q * δ k * M (n - k) - q * δ (n - k) * M k := by
    simp only [hd, hδ]; ring
  rw [hterm]
  have dk : ‖d k‖ ≤ (p : ℝ)⁻¹ ^ 2 := hG k hk'
  have dj : ‖d (n - k)‖ ≤ (p : ℝ)⁻¹ ^ 2 := hG (n - k) hj'
  have δk : ‖δ k‖ ≤ (p : ℝ)⁻¹ := (hHt k hk').2
  have δj : ‖δ (n - k)‖ ≤ (p : ℝ)⁻¹ := (hHt (n - k) hj').2
  have Hk := (hHt k hk').1
  have Hj := (hHt (n - k) hj').1
  have Mk := hM k hk'
  have Mj := hM (n - k) hj'
  exact t4g4_sub2 (t4g4_sub2 (t4g4_add2 (t4g4_sub2 (t4g4_sub2 (t4g4_add2 (t4g4_add2
    (t4g4_mul1 Hk dj) (t4g4_mul1' dk Hj)) (t4g4_mul1 (dk.trans (t4g4_sq_le1 p)) dj))
    (t4g4_mul1 (t4g4_mul1' hq1 Mk) dj)) (t4g4_mul1 (t4g4_mul1' hq1 Mj) dk))
    (t4g4_mul1' (t4g4_mulB hq hq) (t4g4_mul1 Mk Mj)))
    (t4g4_mul1' (t4g4_mulB hq δk) Mj)) (t4g4_mul1' (t4g4_mulB hq δj) Mk)

theorem t4a_int (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hc M : ℕ → ℚ_[p]) (h N L : ℚ_[p] → ℚ_[p])
    (hhc : ∀ k, hc k = ((m.choose (2 * k) : ℕ) : ℚ_[p]) * (((2 * k).choose k : ℕ) : ℚ_[p]) / 4 ^ k)
    (hM : ∀ j, M j = ∑ l ∈ Ico 1 (j + 1), hc (j - l) / (l : ℚ_[p]))
    (hh : ∀ y, h y = ∑ k ∈ range (m + 1), hc k * y ^ k)
    (hN : ∀ y, N y = ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), hc k * M (n - k)) * y ^ n)
    (hL : ∀ y, L y = ∑ k ∈ Ico 1 p, y ^ k / (k : ℚ_[p])) :
    (∀ k, ‖hc k‖ ≤ 1) ∧ (∀ k, k < p → ‖M k‖ ≤ 1) ∧
      ∀ x : ℚ_[p], ‖x‖ ≤ 1 → ‖h x‖ ≤ 1 ∧ ‖N x‖ ≤ 1 ∧ ‖L x‖ ≤ 1 := by
  have h1 : ∀ k, ‖hc k‖ ≤ 1 := by
    intro k
    rw [hhc, norm_div, norm_mul, norm_pow, t4g4_norm4 p hp7, one_pow, div_one]
    exact mul_le_one₀ (t4g4_natle _) (norm_nonneg _) (t4g4_natle _)
  have h2 : ∀ k, k < p → ‖M k‖ ≤ 1 := by
    intro k hk
    rw [hM]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro l hl
    rw [mem_Ico] at hl
    rw [norm_div, t4g4_unit p l (by omega) (by omega), div_one]; exact h1 _
  refine ⟨h1, h2, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [hh]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro k _
    exact t4g4_mul1 (h1 k) (t4g4_powle p hx k)
  · rw [hN]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro n hn
    rw [mem_range] at hn
    apply t4g4_mul1 _ (t4g4_powle p hx n)
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro k hk
    rw [mem_range] at hk
    exact t4g4_mul1 (h1 k) (h2 (n - k) (by omega))
  · rw [hL]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro k hk
    rw [mem_Ico] at hk
    rw [norm_div, t4g4_unit p k (by omega) (by omega), div_one]; exact t4g4_powle p hx k

/-! ===== group g5 ===== -/



lemma t4g5_chooseR (n m : ℕ) :
    ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) = ((n : ℤ) - m) * (n.choose m : ℤ) := by
  by_cases h : m ≤ n
  · have e : ((n.choose (m + 1) : ℤ) * ((m : ℤ) + 1)) = (n.choose m : ℤ) * ((n : ℤ) - m) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq n m)
      push_cast [h] at this; exact this
    linear_combination e
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m),
      Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]

lemma t4g5_chooseL (i k : ℕ) :
    ((i + 1).choose k : ℤ) * ((i : ℤ) + 1 - k) = (i.choose k : ℤ) * ((i : ℤ) + 1) := by
  by_cases h : k ≤ i + 1
  · have := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_mul_succ_eq i k)
    push_cast [h] at this; linear_combination -this
  · simp [Nat.choose_eq_zero_of_lt (by omega : i < k),
      Nat.choose_eq_zero_of_lt (by omega : i + 1 < k)]

lemma t4g5_central (i : ℕ) :
    ((2 * (i + 1)).choose (i + 1) : ℤ) * ((i : ℤ) + 1) ^ 2 =
      ((2 * i).choose i : ℤ) * (2 * i + 1) * (2 * i + 2) := by
  have e1 := Nat.add_one_mul_choose_eq (2 * i + 1) i
  have e2 := Nat.add_one_mul_choose_eq (2 * i) i
  have e3 := Nat.choose_symm_half i
  have h2 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
  rw [h2]
  have e1' := congrArg (fun t : ℕ => (t : ℤ)) e1
  have e2' := congrArg (fun t : ℕ => (t : ℤ)) e2
  have e3' := congrArg (fun t : ℕ => (t : ℤ)) e3
  push_cast at e1' e2' e3'
  rw [e3'] at e2'
  linear_combination (-((i : ℤ) + 1)) * e1' - (2 * (i : ℤ) + 2) * e2'

/-- h recurrence (integer form). -/
lemma t4g5_hrecZ (m i : ℕ) :
    4 * ((i : ℤ) + 1) ^ 2 * ((m.choose (2 * (i + 1)) : ℤ) * ((2 * (i + 1)).choose (i + 1) : ℤ)) =
      4 * (((m : ℤ) - 2 * i) * ((m : ℤ) - 2 * i - 1)) * ((m.choose (2 * i) : ℤ) * ((2 * i).choose i : ℤ)) := by
  have a1 := t4g5_chooseR m (2 * i + 1)
  have a2 := t4g5_chooseR m (2 * i)
  have c := t4g5_central i
  have h2 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
  rw [h2] at c ⊢
  push_cast at a1 a2 c ⊢
  linear_combination (4 * ((2 * i).choose i : ℤ) * (2 * i + 1)) * a1 +
    (4 * ((2 * i).choose i : ℤ) * ((m : ℤ) - (2 * i + 1))) * a2 +
    4 * (m.choose (2 * i + 1 + 1) : ℤ) * c

lemma t4g5_hrec {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (m i : ℕ) :
    4 * ((i : F) + 1) ^ 2 * (((m.choose (2 * (i + 1)) : ℕ) : F) * (((2 * (i + 1)).choose (i + 1) : ℕ) : F) /
        4 ^ (i + 1)) =
      ((m : F) - 2 * i) * ((m : F) - 2 * i - 1) *
        (((m.choose (2 * i) : ℕ) : F) * (((2 * i).choose i : ℕ) : F) / 4 ^ i) := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have e := congrArg (fun t : ℤ => (t : F)) (t4g5_hrecZ m i)
  push_cast at e
  calc 4 * ((i : F) + 1) ^ 2 * (((m.choose (2 * (i + 1)) : ℕ) : F) *
          (((2 * (i + 1)).choose (i + 1) : ℕ) : F) / 4 ^ (i + 1))
      = 4 * ((i : F) + 1) ^ 2 * (((m.choose (2 * (i + 1)) : ℕ) : F) *
          (((2 * (i + 1)).choose (i + 1) : ℕ) : F)) / 4 ^ (i + 1) := by ring
    _ = 4 * (((m : F) - 2 * i) * ((m : F) - 2 * i - 1)) * (((m.choose (2 * i) : ℕ) : F) *
          (((2 * i).choose i : ℕ) : F)) / 4 ^ (i + 1) := by rw [e]
    _ = _ := by rw [pow_succ]; field_simp

/-- telescoping: the key relation of Lemma 5. -/
lemma t4g5_key {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (m k : ℕ) :
    8 * ((k : F) + 1) * (2 * k + 1 - 2 * m) *
        ∑ i ∈ range (m + 1), ((m.choose (2 * i) : ℕ) : F) * (((2 * i).choose i : ℕ) : F) / 4 ^ i *
          ((i.choose (k + 1) : ℕ) : F) +
      4 * (2 * (k : F) - m) * (2 * k + 1 - m) *
        ∑ i ∈ range (m + 1), ((m.choose (2 * i) : ℕ) : F) * (((2 * i).choose i : ℕ) : F) / 4 ^ i *
          ((i.choose k : ℕ) : F) = 0 := by
  obtain ⟨hh, hhdef⟩ : ∃ hh : ℕ → F, ∀ i,
      hh i = ((m.choose (2 * i) : ℕ) : F) * (((2 * i).choose i : ℕ) : F) / 4 ^ i := ⟨_, fun i => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → F, ∀ i,
      G i = hh i * ((i.choose k : ℕ) : F) * i * ((i : F) - k) := ⟨_, fun i => rfl⟩
  have hstep : ∀ i, 16 * (G (i + 1) - G i) =
      8 * ((k : F) + 1) * (2 * k + 1 - 2 * m) * (hh i * ((i.choose (k + 1) : ℕ) : F)) +
        4 * (2 * (k : F) - m) * (2 * k + 1 - m) * (hh i * ((i.choose k : ℕ) : F)) := by
    intro i
    have r := t4g5_hrec h2 m i
    rw [← hhdef, ← hhdef] at r
    have cl := congrArg (fun t : ℤ => (t : F)) (t4g5_chooseL i k)
    have cr := congrArg (fun t : ℤ => (t : F)) (t4g5_chooseR i k)
    push_cast at cl cr
    rw [hG, hG]
    push_cast
    linear_combination (4 * ((i.choose k : ℕ) : F)) * r + (16 * hh (i + 1) * ((i : F) + 1)) * cl -
      (8 * (2 * (k : F) + 1 - 2 * m) * hh i) * cr
  have htel : ∀ n, 16 * (G n - G 0) = ∑ i ∈ range n,
      (8 * ((k : F) + 1) * (2 * k + 1 - 2 * m) * (hh i * ((i.choose (k + 1) : ℕ) : F)) +
        4 * (2 * (k : F) - m) * (2 * k + 1 - m) * (hh i * ((i.choose k : ℕ) : F))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ← ih, ← hstep]; ring
  have hG0 : G 0 = 0 := by rw [hG]; simp
  have hGm : G (m + 1) = 0 := by
    rw [hG, hhdef, Nat.choose_eq_zero_of_lt (by omega : m < 2 * (m + 1))]; simp
  have := htel (m + 1)
  rw [hG0, hGm, sum_add_distrib, ← mul_sum, ← mul_sum] at this
  simp only [hhdef] at this
  linear_combination -this

/-- binomial expansion of a polynomial at 1 - y. -/
lemma t4g5_expand {R : Type*} [CommRing R] (m : ℕ) (c : ℕ → R) (y : R) :
    ∑ i ∈ range (m + 1), c i * (1 - y) ^ i =
      ∑ k ∈ range (m + 1), ((-1) ^ k * ∑ i ∈ range (m + 1), c i * ((i.choose k : ℕ) : R)) * y ^ k := by
  have e : ∀ i ∈ range (m + 1), c i * (1 - y) ^ i =
      ∑ k ∈ range (m + 1), c i * ((i.choose k : ℕ) : R) * ((-1) ^ k * y ^ k) := by
    intro i hi
    have hi' : i + 1 ≤ m + 1 := by simp at hi; omega
    rw [sub_eq_add_neg, add_comm, add_pow, mul_sum]
    rw [← sum_range_add_sum_Ico _ hi']
    have hz : ∑ k ∈ Ico (i + 1) (m + 1), c i * ((i.choose k : ℕ) : R) * ((-1) ^ k * y ^ k) = 0 := by
      apply sum_eq_zero; intro k hk; simp at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : i < k)]; simp
    rw [hz, add_zero]
    apply sum_congr rfl; intro k _
    rw [neg_pow, one_pow, mul_one]; ring
  rw [sum_congr rfl e, sum_comm]
  apply sum_congr rfl; intro k _
  rw [mul_sum, sum_mul]; apply sum_congr rfl; intro i _; ring

lemma t4g5_ne (p : ℕ) [Fact p.Prime] (n : ℕ) (h0 : 0 < n) (hn : n < p) : ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; exact absurd (Nat.le_of_dvd h0 h) (by omega)


open PowerSeries in
lemma t4g5_Lcoeff {F : Type*} [Field F] (a b c : F) (f : PowerSeries F) (n : ℕ) :
    coeff n (X * (1 - X) * d⁄dX F (d⁄dX F f) + (C c - (C a + C b + 1) * X) * d⁄dX F f -
        C a * C b * f) =
      ((n : F) + 1) * (c + n) * coeff (n + 1) f - (a + n) * (b + n) * coeff n f := by
  have e : X * (1 - X) * d⁄dX F (d⁄dX F f) + (C c - (C a + C b + 1) * X) * d⁄dX F f -
      C a * C b * f = X * d⁄dX F (d⁄dX F f) - X ^ 2 * d⁄dX F (d⁄dX F f) + C c * d⁄dX F f -
        C (a + b + 1) * (X * d⁄dX F f) - C (a * b) * f := by
    simp only [map_add, map_mul, map_one]; ring
  rw [e, map_sub, map_sub, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_zero_X_mul, coeff_X_pow_mul', if_neg (by norm_num)]
    simp only [coeff_derivative]; push_cast; ring
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul']
    rcases n with _ | n
    · rw [if_neg (by norm_num)]; simp only [coeff_derivative]; push_cast; ring
    · rw [if_pos (by omega), show n + 1 + 1 - 2 = n by omega]
      simp only [coeff_derivative]; push_cast; ring

open PowerSeries in
theorem t4g5_euler {F : Type*} [Field F] [CharZero F] (a b c : F) (hc : ∀ k : ℕ, c + k ≠ 0)
    (A B E : ℕ → F) (hA0 : A 0 = 1)
    (hA : ∀ k : ℕ, A (k + 1) * (((k : F) + 1) * (c + k)) = A k * ((a + k) * (b + k)))
    (hB0 : B 0 = 1)
    (hB : ∀ k : ℕ, B (k + 1) * (((k : F) + 1) * (c + k)) = B k * ((c - a + k) * (c - b + k)))
    (hE0 : E 0 = 1) (hE : ∀ k : ℕ, E (k + 1) * ((k : F) + 1) = E k * (a + b - c + k)) (n : ℕ) :
    A n = ∑ i ∈ range (n + 1), E i * B (n - i) := by
  obtain ⟨e, he⟩ : ∃ e : PowerSeries F, e = mk E := ⟨_, rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ bb : PowerSeries F, bb = mk B := ⟨_, rfl⟩
  have h1 : (1 - X) * d⁄dX F e = (C a + C b - C c) * e := by
    have hC : (C a + C b - C c : PowerSeries F) = C (a + b - c) := by simp only [map_add, map_sub]
    rw [hC]
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_C_mul]
    rcases n with _ | n
    · rw [coeff_zero_X_mul, coeff_derivative, he, coeff_mk, coeff_mk]
      have := hE 0; push_cast at this ⊢; linear_combination this
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, he]
      simp only [coeff_mk]
      have := hE (n + 1); push_cast at this ⊢; linear_combination this
  have h2 : (1 - X) * d⁄dX F (d⁄dX F e) = (C a + C b - C c + 1) * d⁄dX F e := by
    have := congrArg (d⁄dX F) h1
    simp only [Derivation.leibniz, map_sub, map_add, smul_eq_mul, derivative_X, derivative_one,
      derivative_C] at this
    linear_combination this
  have hLB : X * (1 - X) * d⁄dX F (d⁄dX F bb) + (C c - (C (c - a) + C (c - b) + 1) * X) * d⁄dX F bb -
      C (c - a) * C (c - b) * bb = 0 := by
    ext n
    rw [t4g5_Lcoeff, map_zero, hbb, coeff_mk, coeff_mk]
    have := hB n; linear_combination this
  have hLA : X * (1 - X) * d⁄dX F (d⁄dX F (e * bb)) + (C c - (C a + C b + 1) * X) * d⁄dX F (e * bb) -
      C a * C b * (e * bb) = 0 := by
    have hne : (1 - X : PowerSeries F) ≠ 0 := by
      intro h0; have := congrArg (coeff 0) h0; simp at this
    have hm : (1 - X) * (X * (1 - X) * d⁄dX F (d⁄dX F (e * bb)) +
        (C c - (C a + C b + 1) * X) * d⁄dX F (e * bb) - C a * C b * (e * bb)) = 0 := by
      simp only [map_sub] at hLB
      simp only [Derivation.leibniz, smul_eq_mul, map_add]
      linear_combination (1 - X) * e * hLB + X * (1 - X) * bb * h2 +
        (X * (C a + C b - C c + 1) * bb + 2 * X * (1 - X) * d⁄dX F bb +
          (C c - (C a + C b + 1) * X) * bb) * h1
    exact (mul_eq_zero.mp hm).resolve_left hne
  have hrec : ∀ k : ℕ, ((k : F) + 1) * (c + k) * coeff (k + 1) (e * bb) =
      (a + k) * (b + k) * coeff k (e * bb) := by
    intro k
    have := congrArg (coeff k) hLA
    rw [t4g5_Lcoeff, map_zero] at this
    linear_combination this
  have hcf : ∀ k, coeff k (e * bb) = ∑ i ∈ range (k + 1), E i * B (k - i) := by
    intro k
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [he, hbb, coeff_mk]
  rw [← hcf]
  induction n with
  | zero => rw [hcf]; simp [hA0, hE0, hB0]
  | succ k ih =>
    have hk : ((k : F) + 1) * (c + k) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (hc k)
    apply mul_right_cancel₀ hk
    rw [hA k, ih]
    linear_combination -(hrec k)


/-- `C(2m, j) = (-1)^j` modulo `p = 2m+1` (copied from R1 `choose_pred_mod`). -/
lemma t4g5_choose_pred_mod (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (j : ℕ) (hj : j ≤ 2 * m) :
    ((2 * m).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.choose_succ_succ (2 * m) j
    have hdvd : p ∣ (2 * m + 1).choose (j + 1) := by
      rw [← hp]
      exact (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
    have h0 : (((2 * m + 1).choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    rw [h1] at h0
    push_cast at h0
    rw [ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

lemma t4g5_cauchy {R : Type*} [CommRing R] (m : ℕ) (a b : ℕ → R) (ha : ∀ k, m < k → a k = 0)
    (hb : ∀ k, m < k → b k = 0) (y : R) :
    (∑ k ∈ range (m + 1), a k * y ^ k) * (∑ k ∈ range (m + 1), b k * y ^ k) =
      ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), a k * b (n - k)) * y ^ n := by
  simp_rw [sum_mul]
  rw [sum_comm' (t' := range (2 * m + 1)) (s' := fun k => Ico k (2 * m + 1))
    (fun n k => by simp only [mem_range, mem_Ico]; omega)]
  rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ 2 * m + 1 by omega)]
  have hz : ∑ k ∈ Ico (m + 1) (2 * m + 1), ∑ n ∈ Ico k (2 * m + 1), a k * b (n - k) * y ^ n = 0 := by
    apply sum_eq_zero; intro k hk; simp only [mem_Ico] at hk
    apply sum_eq_zero; intro n _; rw [ha k (by omega)]; ring
  rw [hz, add_zero]
  simp_rw [mul_sum]
  apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
  rw [sum_Ico_eq_sum_range, ← sum_range_add_sum_Ico _ (show m + 1 ≤ 2 * m + 1 - k by omega)]
  have hz2 : ∑ j ∈ Ico (m + 1) (2 * m + 1 - k), a k * b (k + j - k) * y ^ (k + j) = 0 := by
    apply sum_eq_zero; intro j hj; simp only [mem_Ico] at hj
    rw [show k + j - k = j by omega, hb j (by omega)]; ring
  rw [hz2, add_zero]
  apply sum_congr rfl; intro j _
  rw [show k + j - k = j by omega, pow_add]; ring

lemma t4g5_refl (p : ℕ) [Fact p.Prime] (g : ℕ → ZMod p) :
    ∑ l ∈ Ico 1 p, g l / (l : ZMod p) = -∑ l ∈ Ico 1 p, g (p - l) / (l : ZMod p) := by
  rw [← sum_neg_distrib]
  apply sum_nbij' (fun l => p - l) (fun l => p - l)
  · intro l hl; simp only [mem_Ico] at hl ⊢; omega
  · intro l hl; simp only [mem_Ico] at hl ⊢; omega
  · intro l hl; simp only [mem_Ico] at hl; omega
  · intro l hl; simp only [mem_Ico] at hl; omega
  · intro l hl
    simp only [mem_Ico] at hl
    rw [show p - (p - l) = l by omega, Nat.cast_sub (by omega : l ≤ p), ZMod.natCast_self, zero_sub,
      div_neg, neg_neg]

lemma t4g5_reflI (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i < p) (g : ℕ → ZMod p) :
    ∑ l ∈ Ico 1 (i + 1), g (p + i - l) / (l : ZMod p) = -∑ l ∈ Ico (p - i) p, g (i + l) / (l : ZMod p) := by
  rw [← sum_neg_distrib]
  apply sum_nbij' (fun l => p - l) (fun l => p - l)
  · intro l hl; simp only [mem_Ico] at hl ⊢; omega
  · intro l hl; simp only [mem_Ico] at hl ⊢; omega
  · intro l hl; simp only [mem_Ico] at hl; omega
  · intro l hl; simp only [mem_Ico] at hl; omega
  · intro l hl
    simp only [mem_Ico] at hl
    rw [show i + (p - l) = p + i - l by omega, Nat.cast_sub (by omega : l ≤ p), ZMod.natCast_self,
      zero_sub, div_neg, neg_neg]

lemma t4g5_coeff1X {R : Type*} [CommRing R] (j i : ℕ) :
    (((1 : Polynomial R) - Polynomial.X) ^ j).coeff i = (-1) ^ i * (j.choose i : R) := by
  open Polynomial in
  have h1 : (1 : R[X]) - X = C (-1) * (X + C (-1)) := by
    simp only [map_neg, map_one]; ring
  rw [h1, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_gt i j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add]
    have hd : ((-1 : R) ^ d) * ((-1) ^ d) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((-1 : R) ^ i * ((i + d).choose i : R)) * hd
  · rw [Nat.choose_eq_zero_of_lt h]; simp

lemma t4g5_altinv (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : r + 1 < p) :
    ∑ j ∈ range p, (-1 : ZMod p) ^ j * ((r.choose j : ℕ) : ZMod p) / ((j : ZMod p) + 1) =
      1 / ((r : ZMod p) + 1) := by
  have hne : ∀ j, j + 1 < p → ((j : ZMod p) + 1) ≠ 0 := by
    intro j hj; have := t4g5_ne p (j + 1) (by omega) hj; push_cast at this; exact this
  rw [← sum_range_add_sum_Ico _ (show r + 1 ≤ p by omega)]
  have hz : ∑ j ∈ Ico (r + 1) p, (-1 : ZMod p) ^ j * ((r.choose j : ℕ) : ZMod p) /
      ((j : ZMod p) + 1) = 0 := by
    apply sum_eq_zero; intro j hj; simp only [mem_Ico] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hz, add_zero]
  have hr1 := hne r hr
  rw [eq_div_iff hr1, sum_mul]
  have e : ∀ j ∈ range (r + 1), (-1 : ZMod p) ^ j * ((r.choose j : ℕ) : ZMod p) / ((j : ZMod p) + 1) *
      ((r : ZMod p) + 1) = (-1) ^ j * (((r + 1).choose (j + 1) : ℕ) : ZMod p) := by
    intro j hj; simp only [mem_range] at hj
    have hj1 := hne j (by omega)
    have c := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.add_one_mul_choose_eq r j)
    push_cast at c
    rw [div_mul_eq_mul_div, div_eq_iff hj1]
    push_cast
    linear_combination (-1 : ZMod p) ^ j * c
  rw [sum_congr rfl e]
  have alt := congrArg (fun t : ℤ => (t : ZMod p)) (Int.alternating_sum_range_choose (n := r + 1))
  simp only [Nat.succ_ne_zero, if_false, Int.cast_zero] at alt
  push_cast at alt
  rw [sum_range_succ'] at alt
  have hn : ∑ j ∈ range (r + 1), (-1 : ZMod p) ^ (j + 1) * (((r + 1).choose (j + 1) : ℕ) : ZMod p) =
      -∑ j ∈ range (r + 1), (-1 : ZMod p) ^ j * (((r + 1).choose (j + 1) : ℕ) : ZMod p) := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; ring
  rw [hn] at alt
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at alt
  linear_combination -alt

lemma t4g5_Iinv (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) (hf : f.natDegree < p - 1) :
    ∑ j ∈ range p, (f.comp (1 - Polynomial.X)).coeff j / ((j : ZMod p) + 1) =
      ∑ j ∈ range p, f.coeff j / ((j : ZMod p) + 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfs : f = ∑ r ∈ range (p - 1), Polynomial.C (f.coeff r) * Polynomial.X ^ r :=
    Polynomial.as_sum_range_C_mul_X_pow' f hf
  have hcomp : ∀ j, (f.comp (1 - Polynomial.X)).coeff j =
      ∑ r ∈ range (p - 1), f.coeff r * ((-1) ^ j * ((r.choose j : ℕ) : ZMod p)) := by
    intro j
    conv_lhs => rw [hfs]
    simp only [Polynomial.comp, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, t4g5_coeff1X]
  simp_rw [hcomp, sum_div]
  rw [sum_comm]
  have hR : ∑ j ∈ range p, f.coeff j / ((j : ZMod p) + 1) =
      ∑ r ∈ range (p - 1), f.coeff r / ((r : ZMod p) + 1) := by
    rw [← sum_range_add_sum_Ico _ (show p - 1 ≤ p by omega)]
    have : ∑ j ∈ Ico (p - 1) p, f.coeff j / ((j : ZMod p) + 1) = 0 := by
      apply sum_eq_zero; intro j hj; simp only [mem_Ico] at hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [this, add_zero]
  rw [hR]
  apply sum_congr rfl; intro r hr; simp only [mem_range] at hr
  have := t4g5_altinv p r (by omega)
  rw [div_eq_mul_one_div (f.coeff r), ← this, mul_sum]
  apply sum_congr rfl; intro j _; ring

lemma t4g5_hockey (n k : ℕ) : ∑ i ∈ range n, i.choose k = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

lemma t4g5_invsum (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∑ k ∈ range p, 1 / (k : ZMod p) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := t4g5_ne p 2 (by norm_num) (by omega); exact_mod_cast this
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.cast_zero, div_zero, zero_add]
  have this : ∑ l ∈ Ico 1 p, (1 : ZMod p) / (l : ZMod p) =
      -∑ l ∈ Ico 1 p, (1 : ZMod p) / (l : ZMod p) := t4g5_refl p (fun _ => 1)
  have h3 : 2 * ∑ l ∈ Ico 1 p, (1 : ZMod p) / (l : ZMod p) = 0 := by linear_combination this
  exact (mul_eq_zero.mp h3).resolve_left h2

lemma t4g5_Linv (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (y : ZMod p) :
    ∑ k ∈ Ico 1 p, (1 - y) ^ k / (k : ZMod p) = ∑ k ∈ Ico 1 p, y ^ k / (k : ZMod p) := by
  have hconv : ∀ z : ZMod p, ∑ k ∈ Ico 1 p, z ^ k / (k : ZMod p) =
      ∑ k ∈ range (p - 1 + 1), 1 / (k : ZMod p) * z ^ k := by
    intro z
    symm
    rw [show p - 1 + 1 = p by omega, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, div_zero, zero_mul, zero_add]
    apply sum_congr rfl; intro k _; ring
  rw [hconv, hconv, t4g5_expand]
  apply sum_congr rfl
  intro j hj
  rw [show p - 1 + 1 = p by omega] at hj ⊢
  simp only [mem_range] at hj
  congr 1
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.cast_zero, div_zero]
    exact t4g5_invsum p hp7
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_eq_sum_range]
    simp only [Nat.cast_zero, div_zero, zero_mul, zero_add]
    have hj' : ((j : ZMod p)) ≠ 0 := t4g5_ne p j hj0 hj
    have e : ∀ i ∈ range (p - 1), 1 / ((1 + i : ℕ) : ZMod p) * (((1 + i).choose j : ℕ) : ZMod p) =
        1 / (j : ZMod p) * ((i.choose (j - 1) : ℕ) : ZMod p) := by
      intro i hi; simp only [mem_range] at hi
      rw [show 1 + i = i + 1 by omega]
      have hi' : ((i + 1 : ℕ) : ZMod p) ≠ 0 := t4g5_ne p (i + 1) (by omega) (by omega)
      have c := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.add_one_mul_choose_eq i (j - 1))
      rw [show j - 1 + 1 = j by omega] at c
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hi' hj']
      push_cast at c ⊢
      linear_combination -c
    rw [sum_congr rfl e, ← mul_sum]
    have hk := congrArg (fun t : ℕ => (t : ZMod p)) (t4g5_hockey (p - 1) (j - 1))
    push_cast at hk
    rw [hk, show j - 1 + 1 = j by omega, show p - 1 = 2 * m by omega,
      t4g5_choose_pred_mod p m hm j (by omega)]
    rw [← mul_assoc, mul_comm ((-1 : ZMod p) ^ j), mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp

/-- Lemma 5 (connection formula, exact): h(1) * htilde(y) = h(1 - y), and htilde has degree ≤ m. -/
theorem t4a_conn {F : Type*} [Field F] [CharZero F] (p m : ℕ) (hm : p = 2 * m + 1) (Ht : ℕ → F)
    (hHt0 : Ht 0 = 1)
    (hHt : ∀ k : ℕ, Ht (k + 1) * (8 * ((k : F) + 1) * (2 * (k : F) + 2 - p)) =
      Ht k * ((4 * (k : F) + 1 - p) * (4 * (k : F) + 3 - p))) :
    (∀ k, m < k → Ht k = 0) ∧ ∀ y : F,
      (∑ i ∈ range (m + 1), ((m.choose (2 * i) : ℕ) : F) * (((2 * i).choose i : ℕ) : F) / 4 ^ i) *
          ∑ k ∈ range (m + 1), Ht k * y ^ k =
        ∑ i ∈ range (m + 1), ((m.choose (2 * i) : ℕ) : F) * (((2 * i).choose i : ℕ) : F) / 4 ^ i *
          (1 - y) ^ i := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hnz : ∀ k : ℕ, (8 * ((k : F) + 1) * (2 * (k : F) + 2 - p)) ≠ 0 := by
    intro k
    have e : (2 * (k : F) + 2 - p) = ((2 * k + 1 - 2 * m : ℤ) : F) := by rw [hm]; push_cast; ring
    rw [e]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_add_one_ne_zero k)) ?_
    exact_mod_cast (by omega : (2 * k + 1 - 2 * m : ℤ) ≠ 0)
  have hz : ∀ k, m < k → Ht k = 0 := by
    obtain ⟨r, hr0, hrm⟩ : ∃ r : ℕ, ((4 * (r : F) + 1 - p) * (4 * (r : F) + 3 - p)) = 0 ∧ r ≤ m := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r, by rw [hm, hr]; push_cast; ring, by omega⟩
      · exact ⟨r, by rw [hm, hr]; push_cast; ring, by omega⟩
    have hj : ∀ j, Ht (r + 1 + j) = 0 := by
      intro j
      induction j with
      | zero =>
        have := hHt r; rw [hr0, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_right (hnz r)
      | succ j ih =>
        have := hHt (r + 1 + j); rw [ih, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_right (hnz _)
    intro k hk
    have := hj (k - r - 1)
    rwa [show r + 1 + (k - r - 1) = k by omega] at this
  obtain ⟨d, hd⟩ : ∃ d : ℕ → F, ∀ k, d k = (-1) ^ k * ∑ i ∈ range (m + 1),
      ((m.choose (2 * i) : ℕ) : F) * (((2 * i).choose i : ℕ) : F) / 4 ^ i * ((i.choose k : ℕ) : F) :=
    ⟨_, fun k => rfl⟩
  have hdrec : ∀ k : ℕ, d (k + 1) * (8 * ((k : F) + 1) * (2 * (k : F) + 2 - p)) =
      d k * ((4 * (k : F) + 1 - p) * (4 * (k : F) + 3 - p)) := by
    intro k
    have key := t4g5_key h2 m k
    rw [hd, hd, hm]; push_cast
    linear_combination (-(-1 : F) ^ k) * key
  have hdk : ∀ k, d k = d 0 * Ht k := by
    intro k
    induction k with
    | zero => rw [hHt0, mul_one]
    | succ k ih =>
      apply mul_right_cancel₀ (hnz k)
      linear_combination hdrec k - d 0 * hHt k + ((4 * (k : F) + 1 - p) * (4 * (k : F) + 3 - p)) * ih
  refine ⟨hz, fun y => ?_⟩
  have ex := t4g5_expand m
    (fun i => ((m.choose (2 * i) : ℕ) : F) * (((2 * i).choose i : ℕ) : F) / 4 ^ i) y
  rw [ex, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← hd k, hdk k, hd 0]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  ring

/-- Euler's transformation 2F1(a,b;c;z) = (1-z)^(c-a-b) 2F1(c-a,c-b;c;z), coefficientwise. -/
theorem t4a_euler_id {F : Type*} [Field F] [CharZero F] (a b c : F) (hc : ∀ k : ℕ, c + k ≠ 0)
    (A B E : ℕ → F) (hA0 : A 0 = 1)
    (hA : ∀ k : ℕ, A (k + 1) * (((k : F) + 1) * (c + k)) = A k * ((a + k) * (b + k)))
    (hB0 : B 0 = 1)
    (hB : ∀ k : ℕ, B (k + 1) * (((k : F) + 1) * (c + k)) = B k * ((c - a + k) * (c - b + k)))
    (hE0 : E 0 = 1) (hE : ∀ k : ℕ, E (k + 1) * ((k : F) + 1) = E k * (a + b - c + k)) (n : ℕ) :
    A n = ∑ i ∈ range (n + 1), E i * B (n - i) :=
  t4g5_euler a b c hc A B E hA0 hA hB0 hB hE0 hE n

/-- Folgerung 5a in F_p: h(1 - X) = h(1) h(X) and h(1)^2 = 1 in (ZMod p)[X]. -/
theorem t4a_parity_z (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (hz : ℕ → ZMod p)
    (hhz : ∀ k, hz k = ((m.choose (2 * k) : ℕ) : ZMod p) * (((2 * k).choose k : ℕ) : ZMod p) / 4 ^ k) :
    ∑ k ∈ range (m + 1), Polynomial.C (hz k) * (1 - Polynomial.X) ^ k =
        Polynomial.C (∑ k ∈ range (m + 1), hz k) *
          ∑ k ∈ range (m + 1), Polynomial.C (hz k) * Polynomial.X ^ k ∧
      (∑ k ∈ range (m + 1), hz k) ^ 2 = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := t4g5_ne p 2 (by norm_num) (by omega); exact_mod_cast this
  have hm0 : (2 * (m : ZMod p) + 1) = 0 := by
    have e : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hm]; exact ZMod.natCast_self p
    push_cast at e; exact e
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ZMod p, ∀ k, d k = (-1) ^ k * ∑ i ∈ range (m + 1),
      ((m.choose (2 * i) : ℕ) : ZMod p) * (((2 * i).choose i : ℕ) : ZMod p) / 4 ^ i *
        ((i.choose k : ℕ) : ZMod p) := ⟨_, fun k => rfl⟩
  have hd0 : d 0 = ∑ k ∈ range (m + 1), hz k := by
    rw [hd]; simp [hhz]
  have hdk : ∀ k, k ≤ m → d k = d 0 * hz k := by
    intro k
    induction k with
    | zero => intro _; rw [hhz]; simp
    | succ k ih =>
      intro hk
      have hk1 : ((k : ZMod p) + 1) ≠ 0 := by
        have := t4g5_ne p (k + 1) (by omega) (by omega); push_cast at this; exact this
      have h16 : (16 : ZMod p) ≠ 0 := by
        have : (16 : ZMod p) = 2 ^ 4 := by norm_num
        rw [this]; exact pow_ne_zero 4 h2
      have hX : 16 * ((k : ZMod p) + 1) ^ 2 ≠ 0 := mul_ne_zero h16 (pow_ne_zero 2 hk1)
      apply mul_right_cancel₀ hX
      have key := t4g5_key h2 m k
      have hr := t4g5_hrec h2 m k
      have ih' := ih (by omega)
      rw [hhz] at ih'
      rw [hd k] at ih'
      rw [hd (k + 1), hhz]
      linear_combination (-(-1 : ZMod p) ^ k) * key +
        (4 * (2 * (k : ZMod p) - m) * (2 * k + 1 - m)) * ih' + (-4 * d 0) * hr +
        (-(-1 : ZMod p) ^ k * 8 * ((k : ZMod p) + 1) *
          ∑ i ∈ range (m + 1), ((m.choose (2 * i) : ℕ) : ZMod p) * (((2 * i).choose i : ℕ) : ZMod p) /
            4 ^ i * ((i.choose (k + 1) : ℕ) : ZMod p)) * hm0
  have hpoly : ∑ k ∈ range (m + 1), Polynomial.C (hz k) * (1 - Polynomial.X) ^ k =
      Polynomial.C (∑ k ∈ range (m + 1), hz k) *
        ∑ k ∈ range (m + 1), Polynomial.C (hz k) * Polynomial.X ^ k := by
    rw [t4g5_expand m (fun i => Polynomial.C (hz i)) Polynomial.X, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ m := by simp at hk; omega
    have e : ((-1) ^ k * ∑ i ∈ range (m + 1), Polynomial.C (hz i) *
        ((i.choose k : ℕ) : Polynomial (ZMod p))) = Polynomial.C (d k) := by
      rw [hd k]
      simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast, hhz, map_div₀]
    rw [e, hdk k hk', hd0, map_mul]; ring
  refine ⟨hpoly, ?_⟩
  have ev := congrArg (Polynomial.eval 1) hpoly
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self, one_pow, mul_one] at ev
  rw [sum_range_succ'] at ev
  simp only [pow_zero, mul_one, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sum_const_zero, zero_add] at ev
  rw [sq, ← ev, hhz]; simp

/-- Lemma 8(d) in F_p: (1-x) N(x) + x N(1-x) = h(x)^2 L(x). -/
theorem t4a_par8_z (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hz Mz : ℕ → ZMod p) (hzf Nz Lz : ZMod p → ZMod p)
    (hhz : ∀ k, hz k = ((m.choose (2 * k) : ℕ) : ZMod p) * (((2 * k).choose k : ℕ) : ZMod p) / 4 ^ k)
    (hMz : ∀ j, Mz j = ∑ l ∈ Ico 1 (j + 1), hz (j - l) / (l : ZMod p))
    (hhzf : ∀ y, hzf y = ∑ k ∈ range (m + 1), hz k * y ^ k)
    (hNz : ∀ y, Nz y = ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), hz k * Mz (n - k)) * y ^ n)
    (hLz : ∀ y, Lz y = ∑ k ∈ Ico 1 p, y ^ k / (k : ZMod p))
    (hpar : ∑ k ∈ range (m + 1), Polynomial.C (hz k) * (1 - Polynomial.X) ^ k =
        Polynomial.C (∑ k ∈ range (m + 1), hz k) *
          ∑ k ∈ range (m + 1), Polynomial.C (hz k) * Polynomial.X ^ k)
    (hpar1 : (∑ k ∈ range (m + 1), hz k) ^ 2 = 1) (x : ZMod p) :
    (1 - x) * Nz x + x * Nz (1 - x) = hzf x ^ 2 * Lz x := by
  have hz0 : ∀ k, m < 2 * k → hz k = 0 := by
    intro k hk; rw [hhz, Nat.choose_eq_zero_of_lt hk]; simp
  have hzm : ∀ k, m < k → hz k = 0 := fun k hk => hz0 k (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ZMod p, ∀ n, A n = ∑ k ∈ range (n + 1), hz k * hz (n - k) :=
    ⟨_, fun n => rfl⟩
  have hAm : ∀ n, m < n → A n = 0 := by
    intro n hn; rw [hA]; apply sum_eq_zero; intro k hk; simp only [mem_range] at hk
    by_cases h : m < 2 * k
    · rw [hz0 k h, zero_mul]
    · rw [hz0 (n - k) (by omega), mul_zero]
  have hP : ∀ y, hzf y ^ 2 = ∑ n ∈ range p, A n * y ^ n := by
    intro y
    rw [hhzf, sq, t4g5_cauchy m hz hz hzm hzm y, ← hm]
    apply sum_congr rfl; intro n _; rw [hA]
  have hPP : ∀ Y : Polynomial (ZMod p), (∑ k ∈ range (m + 1), Polynomial.C (hz k) * Y ^ k) ^ 2 =
      ∑ n ∈ range p, Polynomial.C (A n) * Y ^ n := by
    intro Y
    have hc := t4g5_cauchy m (fun k => Polynomial.C (hz k)) (fun k => Polynomial.C (hz k))
      (fun k hk => by simp [hzm k hk]) (fun k hk => by simp [hzm k hk]) Y
    rw [sq, hc, ← hm]
    apply sum_congr rfl; intro n _; rw [hA, map_sum]; simp only [map_mul]
  have hsymP : ∑ n ∈ range p, Polynomial.C (A n) * (1 - Polynomial.X) ^ n =
      ∑ n ∈ range p, Polynomial.C (A n) * Polynomial.X ^ n := by
    rw [← hPP, ← hPP, hpar, mul_pow, ← map_pow, hpar1, map_one, one_mul]
  have hsymp : ∀ y, ∑ n ∈ range p, A n * (1 - y) ^ n = ∑ n ∈ range p, A n * y ^ n := by
    intro y
    have := congrArg (Polynomial.eval y) hsymP
    simpa [Polynomial.eval_finset_sum] using this
  have hNc : ∀ n, ∑ k ∈ range (n + 1), hz k * Mz (n - k) =
      ∑ l ∈ Ico 1 (n + 1), A (n - l) / (l : ZMod p) := by
    intro n
    simp only [hMz, mul_sum]
    rw [sum_comm' (t' := Ico 1 (n + 1)) (s' := fun l => range (n - l + 1))
      (fun k l => by simp only [mem_range, mem_Ico]; omega)]
    apply sum_congr rfl; intro l hl
    rw [hA, sum_div]
    apply sum_congr rfl; intro k hk
    rw [Nat.sub_right_comm n k l]; ring
  have hN : ∀ y, Nz y = ∑ n ∈ range p, (∑ k ∈ range (n + 1), hz k * Mz (n - k)) * y ^ n := by
    intro y; rw [hNz, ← hm]
  -- Lemma 8(a), exact form: N(y) = P(y) L(y) + y^p Xi(y)
  have ha : ∀ y, Nz y = (∑ i ∈ range p, A i * y ^ i) * (∑ l ∈ Ico 1 p, y ^ l / (l : ZMod p)) +
      y ^ p * ∑ i ∈ range p, A i * ∑ l ∈ Ico 1 (i + 1), y ^ (i - l) / (l : ZMod p) := by
    intro y
    have hN1 : Nz y = ∑ l ∈ Ico 1 p, ∑ i ∈ range (p - l), A i * y ^ (i + l) / (l : ZMod p) := by
      rw [hN]; simp_rw [hNc, sum_mul]
      rw [sum_comm' (t' := Ico 1 p) (s' := fun l => Ico l p)
        (fun n l => by simp only [mem_range, mem_Ico]; omega)]
      apply sum_congr rfl; intro l hl; simp only [mem_Ico] at hl
      rw [sum_Ico_eq_sum_range]
      apply sum_congr rfl; intro i _
      rw [show l + i - l = i by omega, show l + i = i + l by omega]; ring
    have hPL : (∑ i ∈ range p, A i * y ^ i) * (∑ l ∈ Ico 1 p, y ^ l / (l : ZMod p)) =
        ∑ l ∈ Ico 1 p, ∑ i ∈ range p, A i * y ^ (i + l) / (l : ZMod p) := by
      rw [sum_mul_sum, sum_comm]; apply sum_congr rfl; intro l _; apply sum_congr rfl; intro i _
      rw [pow_add]; ring
    have hdiff : (∑ i ∈ range p, A i * y ^ i) * (∑ l ∈ Ico 1 p, y ^ l / (l : ZMod p)) - Nz y =
        ∑ i ∈ range p, ∑ l ∈ Ico (p - i) p, A i * y ^ (i + l) / (l : ZMod p) := by
      rw [hPL, hN1, ← sum_sub_distrib]
      have e : ∀ l ∈ Ico 1 p, ∑ i ∈ range p, A i * y ^ (i + l) / (l : ZMod p) -
          ∑ i ∈ range (p - l), A i * y ^ (i + l) / (l : ZMod p) =
          ∑ i ∈ Ico (p - l) p, A i * y ^ (i + l) / (l : ZMod p) := by
        intro l hl
        rw [← sum_range_add_sum_Ico _ (show p - l ≤ p by omega)]; ring
      rw [sum_congr rfl e]
      exact sum_comm' (fun l i => by simp only [mem_range, mem_Ico]; omega)
    have hXi : y ^ p * ∑ i ∈ range p, A i * ∑ l ∈ Ico 1 (i + 1), y ^ (i - l) / (l : ZMod p) =
        -∑ i ∈ range p, ∑ l ∈ Ico (p - i) p, A i * y ^ (i + l) / (l : ZMod p) := by
      rw [mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
      have this : ∑ l ∈ Ico 1 (i + 1), A i * y ^ (p + i - l) / (l : ZMod p) =
          -∑ l ∈ Ico (p - i) p, A i * y ^ (i + l) / (l : ZMod p) := t4g5_reflI p i hi (fun e => A i * y ^ e)
      rw [← this, ← mul_assoc, mul_sum]
      apply sum_congr rfl; intro l hl; simp only [mem_Ico] at hl
      rw [show p + i - l = p + (i - l) by omega, pow_add]; ring
    linear_combination -hdiff - hXi
  -- Lemma 8(b): Xi(1 - x) = -Xi(x), via the functional I[s^r] = 1/(r+1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ZMod p → Polynomial (ZMod p), ∀ y, Q y = ∑ i ∈ range p,
      Polynomial.C (A i) * ∑ r ∈ range i, Polynomial.C (y ^ (i - 1 - r)) * Polynomial.X ^ r :=
    ⟨_, fun y => rfl⟩
  have hQmul : ∀ y, (Polynomial.X - Polynomial.C y) * Q y =
      ∑ i ∈ range p, Polynomial.C (A i) * Polynomial.X ^ i -
        Polynomial.C (∑ i ∈ range p, A i * y ^ i) := by
    intro y
    rw [hQ, mul_sum, map_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    have g := geom_sum₂_mul (Polynomial.X : Polynomial (ZMod p)) (Polynomial.C y) i
    have e : ∑ r ∈ range i, Polynomial.C (y ^ (i - 1 - r)) * Polynomial.X ^ r =
        ∑ r ∈ range i, Polynomial.X ^ r * Polynomial.C y ^ (i - 1 - r) := by
      apply sum_congr rfl; intro r _; rw [map_pow]; ring
    rw [e, map_mul, map_pow]
    linear_combination Polynomial.C (A i) * g
  have hQc : ∀ y r, (Q y).coeff r = ∑ i ∈ range p, A i * (if r < i then y ^ (i - 1 - r) else 0) := by
    intro y r
    rw [hQ, Polynomial.finset_sum_coeff]
    apply sum_congr rfl; intro i _
    rw [Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  have hQdeg : ∀ y, (Q y).natDegree < p - 1 := by
    intro y
    have : (Q y).natDegree ≤ p - 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hQc]; apply sum_eq_zero; intro i hi
      by_cases h : N < i
      · rw [hAm i (by omega), zero_mul]
      · rw [if_neg h, mul_zero]
    omega
  have hIQ : ∀ y, ∑ r ∈ range p, (Q y).coeff r / ((r : ZMod p) + 1) =
      ∑ i ∈ range p, A i * ∑ l ∈ Ico 1 (i + 1), y ^ (i - l) / (l : ZMod p) := by
    intro y
    simp_rw [hQc, sum_div]
    rw [sum_comm]
    apply sum_congr rfl; intro i hi; simp only [mem_range] at hi
    rw [mul_sum, sum_Ico_eq_sum_range, show i + 1 - 1 = i by omega]
    rw [← sum_range_add_sum_Ico _ (show i ≤ p by omega)]
    have hz : ∑ r ∈ Ico i p, A i * (if r < i then y ^ (i - 1 - r) else 0) / ((r : ZMod p) + 1) = 0 := by
      apply sum_eq_zero; intro r hr; simp only [mem_Ico] at hr; rw [if_neg (by omega)]; simp
    rw [hz, add_zero]
    apply sum_congr rfl; intro r hr; simp only [mem_range] at hr
    rw [if_pos hr, show i - (1 + r) = i - 1 - r by omega]; push_cast; ring
  have hcomp : (Q (1 - x)).comp (1 - Polynomial.X) = -Q x := by
    have h1 := congrArg (fun f => f.comp (1 - Polynomial.X)) (hQmul (1 - x))
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.sum_comp, Polynomial.X_pow_comp] at h1
    rw [hsymP, hsymp] at h1
    have h2 := hQmul x
    have h3 : (Polynomial.X - Polynomial.C x) * ((Q (1 - x)).comp (1 - Polynomial.X) + Q x) = 0 := by
      rw [map_sub, map_one] at h1
      linear_combination h2 - h1
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h (Polynomial.X_sub_C_ne_zero x)
    · linear_combination h
  have hXi : ∑ i ∈ range p, A i * ∑ l ∈ Ico 1 (i + 1), (1 - x) ^ (i - l) / (l : ZMod p) =
      -∑ i ∈ range p, A i * ∑ l ∈ Ico 1 (i + 1), x ^ (i - l) / (l : ZMod p) := by
    rw [← hIQ, ← hIQ, ← t4g5_Iinv p (Q (1 - x)) (hQdeg _), hcomp]
    simp only [Polynomial.coeff_neg, neg_div, sum_neg_distrib]
  -- Lemma 8(d)
  have hF1 : x ^ p = x := ZMod.pow_card x
  have hF2 : (1 - x) ^ p = 1 - x := ZMod.pow_card (1 - x)
  rw [ha x, ha (1 - x), hF1, hF2, hXi, hsymp, t4g5_Linv p hp7 m hm x, hP, hLz]
  ring


/-! ===== group g6 ===== -/


/-! Helpers of group g6 -/

lemma t4g6_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma t4g6_norm_le_inv {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp h
  rw [norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)

lemma t4g6_normN (p : ℕ) [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) : ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out]; exact h

lemma t4g6_norm2 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := t4g6_normN p 2 (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
  simpa using this

lemma t4g6_norm4 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(4 : ℚ_[p])‖ = 1 := by
  have := t4g6_normN p 4 (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
  simpa using this

lemma t4g6_add2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a + b‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma t4g6_sub2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a - b‖ ≤ B := by
  rw [sub_eq_add_neg]; exact t4g6_add2 ha (by rwa [norm_neg])

lemma t4g6_mulle {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hA : 0 ≤ A) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) hA

lemma t4g6_m1 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ B) :
    ‖a * b‖ ≤ B := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

lemma t4g6_m1' {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ B := by
  rw [mul_comm]; exact t4g6_m1 hb ha

lemma t4g6_choose_pred_mod (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (j : ℕ) (hj : j ≤ 2 * m) :
    ((2 * m).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.choose_succ_succ (2 * m) j
    have hdvd : p ∣ (2 * m + 1).choose (j + 1) := by
      rw [← hp]
      exact (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
    have h0 : (((2 * m + 1).choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    rw [h1] at h0
    push_cast at h0
    rw [ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

/- Reduction relation: q is integral and reduces to r. -/
lemma t4g6_add {p : ℕ} [Fact p.Prime] {q q' : ℚ_[p]} {r r' : ZMod p}
    (h : ∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = r)
    (h' : ∃ z : ℤ_[p], (z : ℚ_[p]) = q' ∧ PadicInt.toZMod z = r') :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = q + q' ∧ PadicInt.toZMod z = r + r' := by
  obtain ⟨z, hz, hr⟩ := h; obtain ⟨z', hz', hr'⟩ := h'
  exact ⟨z + z', by rw [PadicInt.coe_add, hz, hz'], by rw [map_add, hr, hr']⟩

lemma t4g6_sub {p : ℕ} [Fact p.Prime] {q q' : ℚ_[p]} {r r' : ZMod p}
    (h : ∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = r)
    (h' : ∃ z : ℤ_[p], (z : ℚ_[p]) = q' ∧ PadicInt.toZMod z = r') :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = q - q' ∧ PadicInt.toZMod z = r - r' := by
  obtain ⟨z, hz, hr⟩ := h; obtain ⟨z', hz', hr'⟩ := h'
  exact ⟨z - z', by rw [PadicInt.coe_sub, hz, hz'], by rw [map_sub, hr, hr']⟩

lemma t4g6_mul {p : ℕ} [Fact p.Prime] {q q' : ℚ_[p]} {r r' : ZMod p}
    (h : ∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = r)
    (h' : ∃ z : ℤ_[p], (z : ℚ_[p]) = q' ∧ PadicInt.toZMod z = r') :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = q * q' ∧ PadicInt.toZMod z = r * r' := by
  obtain ⟨z, hz, hr⟩ := h; obtain ⟨z', hz', hr'⟩ := h'
  exact ⟨z * z', by rw [PadicInt.coe_mul, hz, hz'], by rw [map_mul, hr, hr']⟩

lemma t4g6_pow {p : ℕ} [Fact p.Prime] {q : ℚ_[p]} {r : ZMod p}
    (h : ∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = r) (n : ℕ) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = q ^ n ∧ PadicInt.toZMod z = r ^ n := by
  obtain ⟨z, hz, hr⟩ := h
  exact ⟨z ^ n, by rw [PadicInt.coe_pow, hz], by rw [map_pow, hr]⟩

lemma t4g6_nat {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = (n : ℚ_[p]) ∧ PadicInt.toZMod z = (n : ZMod p) :=
  ⟨n, by simp, by simp⟩

lemma t4g6_one {p : ℕ} [Fact p.Prime] :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = 1 ∧ PadicInt.toZMod z = 1 :=
  ⟨1, by simp, by simp⟩

lemma t4g6_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) (g : ι → ZMod p)
    (h : ∀ i ∈ s, ∃ z : ℤ_[p], (z : ℚ_[p]) = f i ∧ PadicInt.toZMod z = g i) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = ∑ i ∈ s, f i ∧ PadicInt.toZMod z = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact t4g6_add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma t4g6_div {p : ℕ} [Fact p.Prime] {q w : ℚ_[p]} {r s : ZMod p}
    (h : ∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = r)
    (hw : ∃ z : ℤ_[p], (z : ℚ_[p]) = w ∧ PadicInt.toZMod z = s) (hw1 : ‖w‖ = 1) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = q / w ∧ PadicInt.toZMod z = r / s := by
  obtain ⟨z, hz, hr⟩ := h; obtain ⟨u, hu, hs⟩ := hw
  have hu1 : ‖u‖ = 1 := by rw [PadicInt.norm_def, hu, hw1]
  have h1 : u.inv * u = 1 := PadicInt.inv_mul hu1
  have hc : ((u.inv : ℤ_[p]) : ℚ_[p]) = w⁻¹ := by
    rw [← hu]; exact eq_inv_of_mul_eq_one_left (by rw [← PadicInt.coe_mul, h1, PadicInt.coe_one])
  have hs' : PadicInt.toZMod u.inv = s⁻¹ := by
    rw [← hs]; exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h1, map_one])
  exact ⟨z * u.inv, by rw [PadicInt.coe_mul, hz, hc, div_eq_mul_inv],
    by rw [map_mul, hr, hs', div_eq_mul_inv]⟩

lemma t4g6_small {p : ℕ} [Fact p.Prime] {q : ℚ_[p]}
    (h : ∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = 0) : ‖q‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨z, hz, hr⟩ := h
  rw [← hz, ← PadicInt.norm_def]
  exact t4g6_norm_le_inv z ((t4g6_toZMod_eq_zero z).mp hr)

lemma t4g6_fermat {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖x ^ p - x‖ ≤ (p : ℝ)⁻¹ := by
  apply t4g6_small
  have hX : ∃ z : ℤ_[p], (z : ℚ_[p]) = x ∧ PadicInt.toZMod z = PadicInt.toZMod ⟨x, hx⟩ :=
    ⟨⟨x, hx⟩, rfl, rfl⟩
  have := t4g6_sub (t4g6_pow hX p) hX
  rwa [ZMod.pow_card, sub_self] at this

/-! Assigned theorems -/

/-- Transfer of Lemma 8(d) from F_p to integral elements of Q_p. -/
theorem t4a_lift8 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hz Mz : ℕ → ZMod p) (hzf Nz Lz : ZMod p → ZMod p)
    (hhz : ∀ k, hz k = ((m.choose (2 * k) : ℕ) : ZMod p) * (((2 * k).choose k : ℕ) : ZMod p) / 4 ^ k)
    (hMz : ∀ j, Mz j = ∑ l ∈ Ico 1 (j + 1), hz (j - l) / (l : ZMod p))
    (hhzf : ∀ y, hzf y = ∑ k ∈ range (m + 1), hz k * y ^ k)
    (hNz : ∀ y, Nz y = ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), hz k * Mz (n - k)) * y ^ n)
    (hLz : ∀ y, Lz y = ∑ k ∈ Ico 1 p, y ^ k / (k : ZMod p))
    (h8z : ∀ y : ZMod p, (1 - y) * Nz y + y * Nz (1 - y) = hzf y ^ 2 * Lz y)
    (hc M : ℕ → ℚ_[p]) (h N L : ℚ_[p] → ℚ_[p])
    (hhc : ∀ k, hc k = ((m.choose (2 * k) : ℕ) : ℚ_[p]) * (((2 * k).choose k : ℕ) : ℚ_[p]) / 4 ^ k)
    (hM : ∀ j, M j = ∑ l ∈ Ico 1 (j + 1), hc (j - l) / (l : ℚ_[p]))
    (hh : ∀ y, h y = ∑ k ∈ range (m + 1), hc k * y ^ k)
    (hN : ∀ y, N y = ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), hc k * M (n - k)) * y ^ n)
    (hL : ∀ y, L y = ∑ k ∈ Ico 1 p, y ^ k / (k : ℚ_[p]))
    (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(1 - x) * N x + x * N (1 - x) - h x ^ 2 * L x‖ ≤ (p : ℝ)⁻¹ := by
  have hnd : ∀ l : ℕ, 1 ≤ l → l < p → ‖(l : ℚ_[p])‖ = 1 := fun l h1 h2 =>
    t4g6_normN p l (Nat.not_dvd_of_pos_of_lt (by omega) h2)
  have hc' : ∀ k, ∃ z : ℤ_[p], (z : ℚ_[p]) = hc k ∧ PadicInt.toZMod z = hz k := by
    intro k
    rw [hhc, hhz]
    have h4 : ∃ z : ℤ_[p], (z : ℚ_[p]) = (4 : ℚ_[p]) ^ k ∧ PadicInt.toZMod z = (4 : ZMod p) ^ k := by
      have := t4g6_pow (t4g6_nat (p := p) 4) k
      simpa using this
    exact t4g6_div (t4g6_mul (t4g6_nat _) (t4g6_nat _)) h4
      (by rw [norm_pow, t4g6_norm4 p hp7, one_pow])
  have hM' : ∀ j, j < p → ∃ z : ℤ_[p], (z : ℚ_[p]) = M j ∧ PadicInt.toZMod z = Mz j := by
    intro j hj
    rw [hM, hMz]
    refine t4g6_sum _ _ _ (fun l hl => ?_)
    rw [mem_Ico] at hl
    exact t4g6_div (hc' _) (t4g6_nat l) (hnd l hl.1 (by omega))
  have hh' : ∀ q r, (∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = r) →
      ∃ z : ℤ_[p], (z : ℚ_[p]) = h q ∧ PadicInt.toZMod z = hzf r := by
    intro q r hqr
    rw [hh, hhzf]
    exact t4g6_sum _ _ _ (fun k _ => t4g6_mul (hc' k) (t4g6_pow hqr k))
  have hN' : ∀ q r, (∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = r) →
      ∃ z : ℤ_[p], (z : ℚ_[p]) = N q ∧ PadicInt.toZMod z = Nz r := by
    intro q r hqr
    rw [hN, hNz]
    refine t4g6_sum _ _ _ (fun n hn => t4g6_mul (t4g6_sum _ _ _ (fun k hk => ?_)) (t4g6_pow hqr n))
    rw [mem_range] at hn hk
    exact t4g6_mul (hc' k) (hM' _ (by omega))
  have hL' : ∀ q r, (∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ PadicInt.toZMod z = r) →
      ∃ z : ℤ_[p], (z : ℚ_[p]) = L q ∧ PadicInt.toZMod z = Lz r := by
    intro q r hqr
    rw [hL, hLz]
    refine t4g6_sum _ _ _ (fun k hk => ?_)
    rw [mem_Ico] at hk
    exact t4g6_div (t4g6_pow hqr k) (t4g6_nat k) (hnd k hk.1 hk.2)
  have hX : ∃ z : ℤ_[p], (z : ℚ_[p]) = x ∧ PadicInt.toZMod z = PadicInt.toZMod ⟨x, hx⟩ :=
    ⟨⟨x, hx⟩, rfl, rfl⟩
  have hE := t4g6_sub (t4g6_add (t4g6_mul (t4g6_sub t4g6_one hX) (hN' _ _ hX))
    (t4g6_mul hX (hN' _ _ (t4g6_sub t4g6_one hX)))) (t4g6_mul (t4g6_pow (hh' _ _ hX) 2) (hL' _ _ hX))
  rw [h8z, sub_self] at hE
  exact t4g6_small hE

/-- Lemma 8(c): Ltilde = (1 - x^p - (1-x)^p)/p is L(x) mod p. -/
theorem t4a_L_tilde (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(1 - x ^ p - (1 - x) ^ p) / (p : ℚ_[p]) - ∑ k ∈ Ico 1 p, x ^ k / (k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hpp : p.Prime := Fact.out
  have hodd : Odd p := hpp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hodd
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hpc : ((p : ℕ) : ℚ_[p]) = ((2 * m + 1 : ℕ) : ℚ_[p]) := congrArg Nat.cast hm
  have hr : range p = range (2 * m + 1) := by rw [hm]
  have hexp : (1 - x) ^ p =
      ∑ k ∈ range (2 * m), (-x) ^ (k + 1) * (p.choose (k + 1) : ℚ_[p]) + 1 - x ^ p := by
    have h1 : (1 - x) ^ p = ∑ k ∈ range (p + 1), (-x) ^ k * (p.choose k : ℚ_[p]) := by
      rw [show (1 : ℚ_[p]) - x = -x + 1 by ring, add_pow]; simp
    rw [h1, sum_range_succ, hr, sum_range_succ', Nat.choose_self, Nat.choose_zero_right,
      (hpp.odd_of_ne_two (by omega)).neg_pow]
    simp only [pow_zero, Nat.cast_one, mul_one]
    ring
  have hIco : ∑ k ∈ Ico 1 p, x ^ k / (k : ℚ_[p]) =
      ∑ k ∈ range (2 * m), x ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[p]) := by
    rw [sum_Ico_eq_sum_range, show p - 1 = 2 * m by omega]
    exact sum_congr rfl (fun k _ => by rw [add_comm 1 k])
  have hA : ∑ k ∈ range (2 * m), (-x) ^ (k + 1) * (p.choose (k + 1) : ℚ_[p]) =
      -(p : ℚ_[p]) * (∑ k ∈ range (2 * m), x ^ (k + 1) *
          (((-1) ^ k * ((2 * m).choose k : ℚ_[p]) - 1) / ((k + 1 : ℕ) : ℚ_[p])) +
        ∑ k ∈ range (2 * m), x ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[p])) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    have hk : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hC : ((p.choose (k + 1) : ℕ) : ℚ_[p]) * ((k + 1 : ℕ) : ℚ_[p]) =
        (p : ℚ_[p]) * ((2 * m).choose k : ℚ_[p]) := by
      rw [hpc, show p.choose (k + 1) = (2 * m + 1).choose (k + 1) by rw [hm]]
      have := Nat.add_one_mul_choose_eq (2 * m) k
      exact_mod_cast this.symm
    rw [neg_pow, pow_succ (-1 : ℚ_[p])]
    field_simp
    linear_combination (-(-1 : ℚ_[p]) ^ k * x ^ (k + 1)) * hC
  have hid : (1 - x ^ p - (1 - x) ^ p) / (p : ℚ_[p]) - ∑ k ∈ Ico 1 p, x ^ k / (k : ℚ_[p]) =
      ∑ k ∈ range (2 * m), x ^ (k + 1) *
          (((-1) ^ k * ((2 * m).choose k : ℚ_[p]) - 1) / ((k + 1 : ℕ) : ℚ_[p])) := by
    rw [hexp, hIco, hA]
    field_simp
    ring
  rw [hid]
  apply t4g6_small
  have hX : ∃ z : ℤ_[p], (z : ℚ_[p]) = x ∧ PadicInt.toZMod z = PadicInt.toZMod ⟨x, hx⟩ :=
    ⟨⟨x, hx⟩, rfl, rfl⟩
  have hneg : ∃ z : ℤ_[p], (z : ℚ_[p]) = -1 ∧ PadicInt.toZMod z = -1 := ⟨-1, by simp, by simp⟩
  have := t4g6_sum (range (2 * m)) _ (fun _ => (0 : ZMod p)) (fun k hk => by
    rw [mem_range] at hk
    have h1 := t4g6_mul (t4g6_pow hX (k + 1)) (t4g6_div (t4g6_sub (t4g6_mul (t4g6_pow hneg k)
      (t4g6_nat ((2 * m).choose k))) t4g6_one) (t4g6_nat (k + 1))
      (t4g6_normN p _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))))
    rwa [t4g6_choose_pred_mod p m hm k (by omega), ← mul_pow, neg_one_mul, neg_neg, one_pow,
      sub_self, zero_div, mul_zero] at h1)
  rwa [sum_const_zero] at this

/-- Satz 9 (P), the algebra step: from 7(c) at x and at 1 - x, 8(c) and 8(d). -/
theorem t4a_P (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (x F hx hy Nx Ny Lx : ℚ_[p]) (hx1 : ‖x‖ ≤ 1)
    (h1 : ‖F - (2 ^ (p - 1) * hy ^ 2 - (p : ℚ_[p]) / 2 * Nx)‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (h2 : ‖F - (2 ^ (p - 1) * hx ^ 2 - (p : ℚ_[p]) / 2 * Ny)‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (h8 : ‖(1 - x) * Nx + x * Ny - hx ^ 2 * Lx‖ ≤ (p : ℝ)⁻¹)
    (hL : ‖(1 - x ^ p - (1 - x) ^ p) / (p : ℚ_[p]) - Lx‖ ≤ (p : ℝ)⁻¹)
    (hhx : ‖hx‖ ≤ 1) (hhy : ‖hy‖ ≤ 1) (hNx : ‖Nx‖ ≤ 1) (hNy : ‖Ny‖ ≤ 1) (hLx : ‖Lx‖ ≤ 1) :
    ‖F - 2 ^ (p - 2) * ((x + x ^ p) * hx ^ 2 + ((1 - x) + (1 - x) ^ p) * hy ^ 2)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hpp : p.Prime := Fact.out
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hi0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hi1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_le)
  have hsq : (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_left hi0 hi1
  have hn2 := t4g6_norm2 p hp7
  have hnp2 : ‖(p : ℚ_[p]) / 2‖ = (p : ℝ)⁻¹ := by rw [norm_div, hn2, div_one, Padic.norm_p]
  have hnh : ‖(1 : ℚ_[p]) / 2‖ = 1 := by rw [norm_div, hn2, norm_one, div_one]
  have hle : ∀ (a : ℚ_[p]) (n : ℕ), ‖a‖ ≤ 1 → ‖a ^ n‖ ≤ 1 := fun a n ha => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
  have h1x : ‖1 - x‖ ≤ 1 := t4g6_sub2 (by rw [norm_one]) hx1
  have hf1 := t4g6_fermat x hx1
  have hf2 := t4g6_fermat (1 - x) h1x
  have hf3 := t4g6_fermat (2 : ℚ_[p]) (le_of_eq hn2)
  have h2p : (2 : ℚ_[p]) ^ (p - 1) = 2 * 2 ^ (p - 2) := by
    rw [← pow_succ']; congr 1; have := hpp.two_le; omega
  have h2p' : (2 : ℚ_[p]) ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hpp.two_le; omega
  have hτ : ‖(2 : ℚ_[p]) ^ (p - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
    have e : (2 : ℚ_[p]) ^ p - 2 = 2 * (2 ^ (p - 1) - 1) := by rw [h2p']; ring
    rw [e, norm_mul, hn2, one_mul] at hf3; exact hf3
  have hLt : (p : ℚ_[p]) * ((1 - x ^ p - (1 - x) ^ p) / (p : ℚ_[p])) = 1 - x ^ p - (1 - x) ^ p := by
    field_simp
  have hF : ‖F‖ ≤ 1 := by
    have : F = (F - (2 ^ (p - 1) * hx ^ 2 - (p : ℚ_[p]) / 2 * Ny)) +
        (2 ^ (p - 1) * hx ^ 2 - (p : ℚ_[p]) / 2 * Ny) := by ring
    rw [this]
    refine t4g6_add2 ((h2.trans hsq).trans hi1) (t4g6_sub2 ?_ ?_)
    · exact t4g6_m1 (by rw [norm_pow, hn2, one_pow]) (hle hx 2 hhx)
    · exact (t4g6_m1' (le_of_eq hnp2) hNy).trans hi1
  have key : F - 2 ^ (p - 2) * ((x + x ^ p) * hx ^ 2 + ((1 - x) + (1 - x) ^ p) * hy ^ 2) =
      (p : ℚ_[p]) / 2 * (F * ((1 - x ^ p - (1 - x) ^ p) / (p : ℚ_[p]) - Lx)
        + (2 ^ (p - 1) - 1) * hx ^ 2 * Lx - (p : ℚ_[p]) / 2 * Ny * Lx
        + (F - (2 ^ (p - 1) * hx ^ 2 - (p : ℚ_[p]) / 2 * Ny)) * Lx
        - ((1 - x) * Nx + x * Ny - hx ^ 2 * Lx) - (x ^ p - x) * Ny * (1 / 2)
        - ((1 - x) ^ p - (1 - x)) * Nx * (1 / 2))
      + (x + x ^ p) * (1 / 2) * (F - (2 ^ (p - 1) * hx ^ 2 - (p : ℚ_[p]) / 2 * Ny))
      + ((1 - x) + (1 - x) ^ p) * (1 / 2) * (F - (2 ^ (p - 1) * hy ^ 2 - (p : ℚ_[p]) / 2 * Nx)) := by
    rw [h2p]
    linear_combination (-(F / 2)) * hLt
  have hsq1 : ∀ a : ℚ_[p], ‖a‖ ≤ (p : ℝ)⁻¹ ^ 2 → ‖a‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := fun a ha => by
    rwa [← sq]
  rw [key, show (p : ℝ)⁻¹ ^ 2 = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ from sq _]
  refine t4g6_add2 (t4g6_add2 ?_ ?_) ?_
  · refine (t4g6_mulle (le_of_eq hnp2) ?_ hi0)
    refine t4g6_sub2 (t4g6_sub2 (t4g6_sub2 (t4g6_add2 (t4g6_sub2 (t4g6_add2 ?_ ?_) ?_) ?_) h8) ?_) ?_
    · exact t4g6_m1 hF hL
    · exact t4g6_m1' (t4g6_m1' hτ (hle hx 2 hhx)) hLx
    · exact t4g6_m1' (t4g6_m1' (le_of_eq hnp2) hNy) hLx
    · exact t4g6_m1' (h2.trans hsq) hLx
    · exact t4g6_m1' (t4g6_m1' hf1 hNy) hnh.le
    · exact t4g6_m1' (t4g6_m1' hf2 hNx) hnh.le
  · exact t4g6_m1 (t4g6_m1 (t4g6_add2 hx1 (hle x p hx1)) hnh.le) (hsq1 _ h2)
  · exact t4g6_m1 (t4g6_m1 (t4g6_add2 h1x (hle (1 - x) p h1x)) hnh.le) (hsq1 _ h1)

/-! ===== glue from stubsA ===== -/


/-! Block A of part 1/2 (blockA.md): the supercongruence (S-star) modulo p^2.
Conventions: congruences modulo p^k are norm bounds in Q_p, `‖A - B‖ ≤ (p : ℝ)⁻¹ ^ k`.
Sequences (u_j, T_j, g, hhat, h, htilde, e) are parameters with recurrence hypotheses. -/

/-! ## Small helpers (glue) -/

lemma t4a_seq {K : Type*} [Field K] (num den : ℕ → K) :
    ∃ c : ℕ → K, c 0 = 1 ∧ ∀ k, den k ≠ 0 → c (k + 1) * den k = c k * num k :=
  ⟨fun k => Nat.rec (1 : K) (fun k x => x * num k / den k) k, rfl, fun k hk => div_mul_cancel₀ _ hk⟩

lemma t4a_add2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a + b‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma t4a_sub2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a - b‖ ≤ B := by
  rw [sub_eq_add_neg]; exact t4a_add2 ha (by rwa [norm_neg])

lemma t4a_mul1 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ B) :
    ‖a * b‖ ≤ B := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

lemma t4a_mul1' {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ B := by
  rw [mul_comm]; exact t4a_mul1 hb ha

lemma t4a_normN (p : ℕ) [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) : ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out]; exact h

lemma t4a_ndvd (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (a b : ℕ) : ¬ p ∣ 2 ^ a * 3 ^ b := by
  have hpp : p.Prime := Fact.out
  intro h
  rcases (Nat.Prime.dvd_mul hpp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega

lemma t4a_norm2 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := t4a_normN p (2 ^ 1 * 3 ^ 0) (t4a_ndvd p hp7 1 0); norm_num at this; exact this

lemma t4a_norm4 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(4 : ℚ_[p])‖ = 1 := by
  have := t4a_normN p (2 ^ 2 * 3 ^ 0) (t4a_ndvd p hp7 2 0); norm_num at this; exact this

lemma t4a_norm18 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(18 : ℚ_[p])‖ = 1 := by
  have := t4a_normN p (2 ^ 1 * 3 ^ 2) (t4a_ndvd p hp7 1 2); norm_num at this; exact this

lemma t4a_norm1296 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(1296 : ℚ_[p])‖ = 1 := by
  have := t4a_normN p (2 ^ 4 * 3 ^ 4) (t4a_ndvd p hp7 4 4); norm_num at this; exact this

lemma t4a_one_sub (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : ‖1 - x‖ ≤ 1 :=
  t4a_sub2 (by rw [norm_one]) hx

lemma t4a_powle (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx

/-! ## Pieces -/






















/-! ## Assembly -/

/-- Lemma 7(c) at a value: F_S(4x(1-x)) = 2^(p-1) h(1-x)^2 - (p/2) N(x) mod p^2. -/
theorem t4a_7c (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (hc M : ℕ → ℚ_[p]) (h N : ℚ_[p] → ℚ_[p])
    (hhc : ∀ k, hc k = ((m.choose (2 * k) : ℕ) : ℚ_[p]) * (((2 * k).choose k : ℕ) : ℚ_[p]) / 4 ^ k)
    (hM : ∀ j, M j = ∑ l ∈ Ico 1 (j + 1), hc (j - l) / (l : ℚ_[p]))
    (hh : ∀ y, h y = ∑ k ∈ range (m + 1), hc k * y ^ k)
    (hN : ∀ y, N y = ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), hc k * M (n - k)) * y ^ n)
    (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖∑ j ∈ range (m + 1), (p : ℚ_[p]) * U (m - j) * (4 * x * (1 - x)) ^ j -
      (2 ^ (p - 1) * h (1 - x) ^ 2 - (p : ℚ_[p]) / 2 * N x)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hpp : p.Prime := Fact.out
  have hp2 := t4a_norm2 p hp7
  have hp4 := t4a_norm4 p hp7
  have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hq : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hp2n : ‖(p : ℚ_[p]) / 2‖ = (p : ℝ)⁻¹ := by rw [norm_div, hpn, hp2, div_one]
  have hcast : ∀ a b : ℕ, a ≠ b → (a : ℚ_[p]) - (b : ℚ_[p]) ≠ 0 :=
    fun a b h => sub_ne_zero.mpr (by exact_mod_cast h)
  have hodd : ∀ k : ℕ, 2 * (k : ℚ_[p]) + 2 - p ≠ 0 := by
    intro k; have := hcast (2 * k + 2) p (by omega); push_cast at this; exact this
  have hk1 : ∀ k : ℕ, (k : ℚ_[p]) + 1 ≠ 0 := fun k => by exact_mod_cast Nat.succ_ne_zero k
  -- the sequences T, g, hhat, htilde, e
  obtain ⟨T, hT0, hT'⟩ := t4a_seq
    (fun j : ℕ => (4 * (j : ℚ_[p]) + 1 - 2 * p) * (4 * (j : ℚ_[p]) + 3 - 2 * p) * (2 * (j : ℚ_[p]) + 1 - p))
    (fun j : ℕ => 16 * ((j : ℚ_[p]) + 1) * (2 * (j : ℚ_[p]) + 2 - p) * ((j : ℚ_[p]) + 1 - p))
  have hT : ∀ j : ℕ, j + 1 < p → T (j + 1) * (16 * ((j : ℚ_[p]) + 1) * (2 * (j : ℚ_[p]) + 2 - p) *
        ((j : ℚ_[p]) + 1 - p)) =
      T j * ((4 * (j : ℚ_[p]) + 1 - 2 * p) * (4 * (j : ℚ_[p]) + 3 - 2 * p) * (2 * (j : ℚ_[p]) + 1 - p)) := by
    intro j hj
    have h2 : (j : ℚ_[p]) + 1 - p ≠ 0 := by
      have := hcast (j + 1) p (by omega); push_cast at this; exact this
    exact hT' j (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hk1 j)) (hodd j)) h2)
  obtain ⟨G, hG0, hG'⟩ := t4a_seq
    (fun k : ℕ => (4 * (k : ℚ_[p]) + 1 - 2 * p) * (4 * (k : ℚ_[p]) + 3 - 2 * p))
    (fun k : ℕ => 8 * ((k : ℚ_[p]) + 1) * (2 * (k : ℚ_[p]) + 2 - p))
  have hG : ∀ k : ℕ, G (k + 1) * (8 * ((k : ℚ_[p]) + 1) * (2 * (k : ℚ_[p]) + 2 - p)) =
      G k * ((4 * (k : ℚ_[p]) + 1 - 2 * p) * (4 * (k : ℚ_[p]) + 3 - 2 * p)) :=
    fun k => hG' k (mul_ne_zero (mul_ne_zero (by norm_num) (hk1 k)) (hodd k))
  obtain ⟨Hh, hHh0, hHh'⟩ := t4a_seq
    (fun k : ℕ => (4 * (k : ℚ_[p]) + 1 + p) * (4 * (k : ℚ_[p]) + 3 + p))
    (fun k : ℕ => 16 * ((k : ℚ_[p]) + 1) ^ 2)
  have hHh : ∀ k : ℕ, Hh (k + 1) * (16 * ((k : ℚ_[p]) + 1) ^ 2) =
      Hh k * ((4 * (k : ℚ_[p]) + 1 + p) * (4 * (k : ℚ_[p]) + 3 + p)) :=
    fun k => hHh' k (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hk1 k)))
  obtain ⟨Ht, hHt0, hHt'⟩ := t4a_seq
    (fun k : ℕ => (4 * (k : ℚ_[p]) + 1 - p) * (4 * (k : ℚ_[p]) + 3 - p))
    (fun k : ℕ => 8 * ((k : ℚ_[p]) + 1) * (2 * (k : ℚ_[p]) + 2 - p))
  have hHt : ∀ k : ℕ, Ht (k + 1) * (8 * ((k : ℚ_[p]) + 1) * (2 * (k : ℚ_[p]) + 2 - p)) =
      Ht k * ((4 * (k : ℚ_[p]) + 1 - p) * (4 * (k : ℚ_[p]) + 3 - p)) :=
    fun k => hHt' k (mul_ne_zero (mul_ne_zero (by norm_num) (hk1 k)) (hodd k))
  obtain ⟨E, hE0, hE'⟩ := t4a_seq (fun k : ℕ => (k : ℚ_[p]) - (p : ℚ_[p]) / 2) (fun k : ℕ => (k : ℚ_[p]) + 1)
  have hE : ∀ k : ℕ, E (k + 1) * ((k : ℚ_[p]) + 1) = E k * ((k : ℚ_[p]) - (p : ℚ_[p]) / 2) :=
    fun k => hE' k (hk1 k)
  -- h as hypergeometric sequence (Lemma 0)
  have hc0 : hc 0 = 1 := by rw [hhc]; simp
  have hH : ∀ k : ℕ, hc (k + 1) * (16 * ((k : ℚ_[p]) + 1) ^ 2) =
      hc k * ((4 * (k : ℚ_[p]) + 1 - p) * (4 * (k : ℚ_[p]) + 3 - p)) := by
    intro k; rw [hhc, hhc]; exact t4a_hrec p m hm k
  -- Lemma 2
  obtain ⟨hR1, -, hTz, hpU⟩ := t4a_refl p hp7 m hm U hU0 hU T hT0 hT
  -- Lemma 3
  have hB : ∀ n, n ≤ 2 * m → ∑ j ∈ range (n + 1), T j * 4 ^ j * ((j.choose (n - j) : ℕ) : ℚ_[p]) *
      (-1) ^ (n - j) = ∑ k ∈ range (n + 1), G k * G (n - k) := by
    intro n hn
    refine t4a_bailey (-(p : ℚ_[p]) / 2) G T n ?_ hG0 ?_ hT0 ?_
    · intro k hk
      constructor
      · intro h0; apply hodd k; linear_combination 2 * h0
      · intro h0
        have := hcast (k + 1) p (by omega)
        apply this; push_cast; linear_combination h0
    · intro k _; linear_combination hG k
    · intro j hj; linear_combination hT j (by omega)
  have hPS := t4a_PS m T G x hB (fun j h1 h2 => hTz j h1 (by omega))
  -- Lemma 4
  have h4a := t4a_4a p hp7 G Hh hc Ht hG0 (fun k _ => hG k) hHh0 (fun k _ => hHh k) hc0
    (fun k _ => hH k) hHt0 (fun k _ => hHt k)
  have hn14 : ‖(1 / 4 : ℚ_[p])‖ ≤ 1 := by rw [norm_div, norm_one, hp4]; norm_num
  have hnm14 : ‖(-1 / 4 : ℚ_[p])‖ ≤ 1 := by rw [norm_div, norm_neg, norm_one, hp4]; norm_num
  have hnm12 : ‖(-1 / 2 : ℚ_[p])‖ ≤ 1 := by rw [norm_div, norm_neg, norm_one, hp2]; norm_num
  have hHhm := t4a_cmp1 p hp7 Hh hc (1 / 4) 0 (-1 / 4) 0 hn14 (by simp) hnm14 (by simp) hHh0
    (fun k _ => by linear_combination hHh k) hc0 (fun k _ => by linear_combination hH k)
  have hHtm := t4a_cmp1 p hp7 Ht hc (-1 / 4) (-1 / 2) (-1 / 4) 0 hnm14 hnm12 hnm14 (by simp) hHt0
    (fun k _ => by linear_combination hHt k) hc0 (fun k _ => by linear_combination hH k)
  -- Euler (Lemma 6)
  have hEul : ∀ n : ℕ, hc n = ∑ i ∈ range (n + 1), E i * Hh (n - i) := fun n =>
    t4a_euler_id (1 / 4 - (p : ℚ_[p]) / 4) (3 / 4 - (p : ℚ_[p]) / 4) 1
      (fun k => by exact_mod_cast (show 1 + k ≠ 0 by omega)) hc Hh E hc0
      (fun k => by linear_combination (1 / 16 : ℚ_[p]) * hH k) hHh0
      (fun k => by linear_combination (1 / 16 : ℚ_[p]) * hHh k) hE0
      (fun k => by linear_combination hE k) n
  have hL6 := t4a_euler_cong p hp7 hc Hh E hE0 hE hEul (fun k hk => hHhm k hk)
  -- Lemma 7(a), coefficientwise
  have h12 : ‖(1 / 2 : ℚ_[p])‖ ≤ 1 := by rw [norm_div, norm_one, hp2]; norm_num
  have hG7 : ∀ k, k < p → ‖G k - Ht k + (p : ℚ_[p]) / 4 * M k‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    intro k hk
    have e : G k - Ht k + (p : ℚ_[p]) / 4 * M k =
        (1 / 2 : ℚ_[p]) * (2 * G k + Hh k - hc k - 2 * Ht k) -
          (1 / 2 : ℚ_[p]) * (Hh k - hc k - (p : ℚ_[p]) / 2 *
            ∑ l ∈ Ico 1 (k + 1), hc (k - l) / (l : ℚ_[p])) := by
      rw [hM]; ring
    rw [e]; exact t4a_sub2 (t4a_mul1 h12 (h4a k hk)) (t4a_mul1 h12 (hL6 k hk))
  -- integrality
  obtain ⟨L, hL⟩ : ∃ L : ℚ_[p] → ℚ_[p], ∀ y, L y = ∑ k ∈ Ico 1 p, y ^ k / (k : ℚ_[p]) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨-, hMint, hint⟩ := t4a_int p hp7 m hm hc M h N L hhc hM hh hN hL
  -- Lemma 7(b)
  have hsq : ∀ n, n < p → _ := fun n hn =>
    t4a_square p hp7 G Ht hc M hG7 (fun k hk => hHtm k hk) hMint n hn
  -- Lemma 5
  obtain ⟨hHtz, hconn⟩ := t4a_conn (F := ℚ_[p]) p m hm Ht hHt0 hHt
  have hC : (((2 * m).choose m : ℕ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hhx1 : h (1 - x) = (((2 * m).choose m : ℕ) : ℚ_[p]) / 2 ^ m *
      ∑ k ∈ range (m + 1), Ht k * x ^ k := by
    have e := hconn x
    rw [t4a_h_one] at e
    rw [hh]; simp only [hhc]; exact e.symm
  have hht : ∑ k ∈ range (m + 1), Ht k * x ^ k =
      (2 : ℚ_[p]) ^ m / (((2 * m).choose m : ℕ) : ℚ_[p]) * h (1 - x) := by
    rw [hhx1]; field_simp
  -- value form of 7(b)
  have hPSv : ‖∑ j ∈ range (m + 1), T j * (4 * x * (1 - x)) ^ j -
      ((∑ k ∈ range (m + 1), Ht k * x ^ k) ^ 2 - (p : ℚ_[p]) / 2 * N x)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    rw [hPS, sq, t4a_cauchy m Ht Ht hHtz hHtz x, hN, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro n hn
    rw [mem_range] at hn
    have e : (∑ k ∈ range (n + 1), G k * G (n - k)) * x ^ n -
        ((∑ k ∈ range (n + 1), Ht k * Ht (n - k)) * x ^ n -
          (p : ℚ_[p]) / 2 * ((∑ k ∈ range (n + 1), hc k * M (n - k)) * x ^ n)) =
        (∑ k ∈ range (n + 1), G k * G (n - k) - ∑ k ∈ range (n + 1), Ht k * Ht (n - k) +
          (p : ℚ_[p]) / 2 * ∑ k ∈ range (n + 1), hc k * M (n - k)) * x ^ n := by ring
    rw [e]; exact t4a_mul1' (hsq n (by omega)) (t4a_powle p hx n)
  -- Lemma 2(c) at the value y = 4x(1-x)
  have hy1 : ‖4 * x * (1 - x)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, hp4, one_mul]
    exact mul_le_one₀ hx (norm_nonneg _) (t4a_one_sub p hx)
  have hstep : ‖∑ j ∈ range (m + 1), (p : ℚ_[p]) * U (m - j) * (4 * x * (1 - x)) ^ j -
      (p : ℚ_[p]) * U m * ∑ j ∈ range (m + 1), T j * (4 * x * (1 - x)) ^ j‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j hj
    rw [mem_range] at hj
    have e : (p : ℚ_[p]) * U (m - j) * (4 * x * (1 - x)) ^ j -
        (p : ℚ_[p]) * U m * (T j * (4 * x * (1 - x)) ^ j) =
        ((p : ℚ_[p]) * U (m - j) - (p : ℚ_[p]) * U m * T j) * (4 * x * (1 - x)) ^ j := by ring
    rw [e]; exact t4a_mul1' (hR1 j (by omega)) (t4a_powle p hy1 j)
  -- constants (Lemma 1)
  obtain ⟨hK, hpU1⟩ := t4a_const p hp7 m hm U hU0 hU
  have hpUm : ‖(p : ℚ_[p]) * U m‖ ≤ 1 := hpU m le_rfl
  obtain ⟨hhy, -, -⟩ := hint (1 - x) (t4a_one_sub p hx)
  obtain ⟨-, hNx, -⟩ := hint x hx
  rw [hht] at hPSv
  have e : ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U (m - j) * (4 * x * (1 - x)) ^ j -
      (2 ^ (p - 1) * h (1 - x) ^ 2 - (p : ℚ_[p]) / 2 * N x) =
      (∑ j ∈ range (m + 1), (p : ℚ_[p]) * U (m - j) * (4 * x * (1 - x)) ^ j -
        (p : ℚ_[p]) * U m * ∑ j ∈ range (m + 1), T j * (4 * x * (1 - x)) ^ j) +
      (p : ℚ_[p]) * U m * (∑ j ∈ range (m + 1), T j * (4 * x * (1 - x)) ^ j -
        (((2 : ℚ_[p]) ^ m / (((2 * m).choose m : ℕ) : ℚ_[p]) * h (1 - x)) ^ 2 - (p : ℚ_[p]) / 2 * N x)) +
      ((p : ℚ_[p]) * U m * ((2 : ℚ_[p]) ^ m / (((2 * m).choose m : ℕ) : ℚ_[p])) ^ 2 - 2 ^ (p - 1)) *
        h (1 - x) ^ 2 -
      ((p : ℚ_[p]) * U m - 1) * ((p : ℚ_[p]) / 2 * N x) := by ring
  rw [e]
  refine t4a_sub2 (t4a_add2 (t4a_add2 hstep (t4a_mul1 hpUm hPSv)) (t4a_mul1' hK (t4a_powle p hhy 2))) ?_
  rw [norm_mul, norm_mul, hp2n, sq]
  exact mul_le_mul hpU1 (mul_le_of_le_one_right hq hNx) (by positivity) hq

/-- Satz 10 (S-star), chi-free form: for x, 1 - x units and w = 1/(4x(1-x)),
S_p(w) = ((x + x^p) h(x)^2 + ((1-x) + (1-x)^p) h(1-x)^2) / (2 (x(1-x))^m) mod p^2. -/
theorem t4a_Sstar (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (x : ℚ_[p])
    (hx : ‖x‖ = 1) (hx1 : ‖1 - x‖ = 1) :
    ‖(∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 *
          (1 / (4 * x * (1 - x))) ^ j) -
      ((x + x ^ p) * (∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
          (((2 * k).choose k : ℕ) : ℚ_[p]) * (x / 4) ^ k) ^ 2 +
        ((1 - x) + (1 - x) ^ p) * (∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
          (((2 * k).choose k : ℕ) : ℚ_[p]) * ((1 - x) / 4) ^ k) ^ 2) /
        (2 * (x * (1 - x)) ^ m)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hpp : p.Prime := Fact.out
  have hp2 := t4a_norm2 p hp7
  have hp4 := t4a_norm4 p hp7
  have hxle : ‖x‖ ≤ 1 := hx.le
  have hx1le : ‖1 - x‖ ≤ 1 := hx1.le
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hx10 : 1 - x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx1]; norm_num)
  obtain ⟨U, hU0, hU⟩ := t4a_seq (fun j : ℕ => (2 * (2 * (j : ℚ_[p]) + 1) ^ 3 : ℚ_[p]))
    (fun j : ℕ => ((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5))
  replace hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) =
      U j * (2 * (2 * j + 1) ^ 3) := by
    intro j
    apply hU j
    have : (((j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    push_cast at this
    exact this
  obtain ⟨hc, hhc⟩ : ∃ hc : ℕ → ℚ_[p], ∀ k, hc k =
      ((m.choose (2 * k) : ℕ) : ℚ_[p]) * (((2 * k).choose k : ℕ) : ℚ_[p]) / 4 ^ k := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℚ_[p], ∀ j, M j = ∑ l ∈ Ico 1 (j + 1), hc (j - l) / (l : ℚ_[p]) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℚ_[p] → ℚ_[p], ∀ y, h y = ∑ k ∈ range (m + 1), hc k * y ^ k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℚ_[p] → ℚ_[p], ∀ y, N y =
      ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), hc k * M (n - k)) * y ^ n := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℚ_[p] → ℚ_[p], ∀ y, L y = ∑ k ∈ Ico 1 p, y ^ k / (k : ℚ_[p]) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hz, hhz⟩ : ∃ hz : ℕ → ZMod p, ∀ k, hz k =
      ((m.choose (2 * k) : ℕ) : ZMod p) * (((2 * k).choose k : ℕ) : ZMod p) / 4 ^ k := ⟨_, fun _ => rfl⟩
  obtain ⟨Mz, hMz⟩ : ∃ Mz : ℕ → ZMod p, ∀ j, Mz j = ∑ l ∈ Ico 1 (j + 1), hz (j - l) / (l : ZMod p) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hzf, hhzf⟩ : ∃ hzf : ZMod p → ZMod p, ∀ y, hzf y = ∑ k ∈ range (m + 1), hz k * y ^ k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Nz, hNz⟩ : ∃ Nz : ZMod p → ZMod p, ∀ y, Nz y =
      ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), hz k * Mz (n - k)) * y ^ n := ⟨_, fun _ => rfl⟩
  obtain ⟨Lz, hLz⟩ : ∃ Lz : ZMod p → ZMod p, ∀ y, Lz y = ∑ k ∈ Ico 1 p, y ^ k / (k : ZMod p) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hpar, hpar1⟩ := t4a_parity_z p hp7 m hm hz hhz
  have h8z := fun y => t4a_par8_z p hp7 m hm hz Mz hzf Nz Lz hhz hMz hhzf hNz hLz hpar hpar1 y
  have h8 := t4a_lift8 p hp7 m hm hz Mz hzf Nz Lz hhz hMz hhzf hNz hLz h8z hc M h N L hhc hM hh hN hL x hxle
  have hLt := t4a_L_tilde p hp7 x hxle
  rw [← hL x] at hLt
  obtain ⟨-, -, hint⟩ := t4a_int p hp7 m hm hc M h N L hhc hM hh hN hL
  obtain ⟨hhx, hNx, hLx⟩ := hint x hxle
  obtain ⟨hhy, hNy, -⟩ := hint (1 - x) hx1le
  have h7a := t4a_7c p hp7 m hm U hU0 hU hc M h N hhc hM hh hN x hxle
  have h7b := t4a_7c p hp7 m hm U hU0 hU hc M h N hhc hM hh hN (1 - x) hx1le
  rw [sub_sub_cancel, mul_right_comm (4 : ℚ_[p]) (1 - x) x] at h7b
  have hP := t4a_P p hp7 x _ (h x) (h (1 - x)) (N x) (N (1 - x)) (L x) hxle h7a h7b h8 hLt hhx hhy hNx hNy hLx
  -- A1 at w
  set w := 1 / (4 * x * (1 - x)) with hw_def
  have hwn : ‖w‖ = 1 := by rw [hw_def, norm_div, norm_one, norm_mul, norm_mul, hp4, hx, hx1]; norm_num
  have hA := t4a_A1 p hp7 m hm U hU0 hU w hwn.le
  have hwy : w * (4 * x * (1 - x)) = 1 := by rw [hw_def]; field_simp
  have hrefl : ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U j * w ^ j =
      w ^ m * ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U (m - j) * (4 * x * (1 - x)) ^ j := by
    rw [← Finset.sum_range_reflect (fun j => (p : ℚ_[p]) * U j * w ^ j) (m + 1), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have e : w ^ m * (4 * x * (1 - x)) ^ j = w ^ (m - j) := by
      rw [← pow_mul_pow_sub w (by omega : j ≤ m), mul_comm (w ^ j), mul_assoc, ← mul_pow, hwy,
        one_pow, mul_one]
    simp only [add_tsub_cancel_right]
    rw [← e]; ring
  have hhx' : h x = ∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
      (((2 * k).choose k : ℕ) : ℚ_[p]) * (x / 4) ^ k := by
    rw [hh]; apply Finset.sum_congr rfl; intro k _; rw [hhc, div_pow]; ring
  have hhy' : h (1 - x) = ∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
      (((2 * k).choose k : ℕ) : ℚ_[p]) * ((1 - x) / 4) ^ k := by
    rw [hh]; apply Finset.sum_congr rfl; intro k _; rw [hhc, div_pow]; ring
  rw [← hhx', ← hhy']
  have hD : (2 : ℚ_[p]) * (x * (1 - x)) ^ m ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ (mul_ne_zero hx0 hx10))
  have h2p : (2 : ℚ_[p]) ^ (p - 2) * 2 = 4 ^ m := by
    rw [← pow_succ, show p - 2 + 1 = 2 * m by omega, pow_mul]; norm_num
  have hw2 : (2 : ℚ_[p]) ^ (p - 2) * w ^ m * (2 * (x * (1 - x)) ^ m) = 1 := by
    calc (2 : ℚ_[p]) ^ (p - 2) * w ^ m * (2 * (x * (1 - x)) ^ m)
        = ((2 : ℚ_[p]) ^ (p - 2) * 2) * (w * (x * (1 - x))) ^ m := by simp only [mul_pow]; ring
      _ = (w * (4 * x * (1 - x))) ^ m := by rw [h2p, ← mul_pow]; congr 1; ring
      _ = 1 := by rw [hwy, one_pow]
  set Q := (x + x ^ p) * h x ^ 2 + ((1 - x) + (1 - x) ^ p) * h (1 - x) ^ 2 with hQ
  set F := ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U (m - j) * (4 * x * (1 - x)) ^ j with hF
  have hfin : w ^ m * (2 ^ (p - 2) * Q) = Q / (2 * (x * (1 - x)) ^ m) := by
    rw [eq_div_iff hD]; linear_combination Q * hw2
  have key : (∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * w ^ j) -
      Q / (2 * (x * (1 - x)) ^ m) =
      ((∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 * w ^ j) -
        ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U j * w ^ j) + w ^ m * (F - 2 ^ (p - 2) * Q) := by
    rw [hrefl, ← hfin]; ring
  rw [key]
  exact t4a_add2 hA (t4a_mul1 (by rw [norm_pow, hwn, one_pow]) hP)

/-- Step (i) of Satz 10: if χ^2 = 1 and χ x^m = 1 mod p, then 1 + x^(p-1) = 2 χ x^m mod p^2. -/
theorem t4a_chi (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (x χ : ℚ_[p])
    (hχ : χ ^ 2 = 1) (hχx : ‖χ * x ^ m - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖1 + x ^ (p - 1) - 2 * χ * x ^ m‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have e : 1 + x ^ (p - 1) - 2 * χ * x ^ m = (χ * x ^ m - 1) ^ 2 := by
    rw [show p - 1 = m * 2 by omega, pow_mul]; linear_combination (-(x ^ m) ^ 2) * hχ
  rw [e, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hχx 2

/-- Satz 10 (S-star) in the form with χ, blockA 11 step (iii). -/
theorem t4a_Sstar_chi (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (x χ1 χ2 : ℚ_[p])
    (hx : ‖x‖ = 1) (hx1 : ‖1 - x‖ = 1) (hχ1 : χ1 ^ 2 = 1) (hχ1x : ‖χ1 * x ^ m - 1‖ ≤ (p : ℝ)⁻¹)
    (hχ2 : χ2 ^ 2 = 1) (hχ2x : ‖χ2 * (1 - x) ^ m - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖(∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 *
          (1 / (4 * x * (1 - x))) ^ j) -
      (χ1 * x * (∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
          (((2 * k).choose k : ℕ) : ℚ_[p]) * (x / 4) ^ k) ^ 2 / (1 - x) ^ m +
        χ2 * (1 - x) * (∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
          (((2 * k).choose k : ℕ) : ℚ_[p]) * ((1 - x) / 4) ^ k) ^ 2 / x ^ m)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hS := t4a_Sstar p hp7 m hm x hx hx1
  have hp2 := t4a_norm2 p hp7
  have hxle : ‖x‖ ≤ 1 := hx.le
  have hx1le : ‖1 - x‖ ≤ 1 := hx1.le
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hx10 : 1 - x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx1]; norm_num)
  obtain ⟨hc, hhc⟩ : ∃ hc : ℕ → ℚ_[p], ∀ k, hc k =
      ((m.choose (2 * k) : ℕ) : ℚ_[p]) * (((2 * k).choose k : ℕ) : ℚ_[p]) / 4 ^ k := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℚ_[p], ∀ j, M j = ∑ l ∈ Ico 1 (j + 1), hc (j - l) / (l : ℚ_[p]) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℚ_[p] → ℚ_[p], ∀ y, h y = ∑ k ∈ range (m + 1), hc k * y ^ k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℚ_[p] → ℚ_[p], ∀ y, N y =
      ∑ n ∈ range (2 * m + 1), (∑ k ∈ range (n + 1), hc k * M (n - k)) * y ^ n := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℚ_[p] → ℚ_[p], ∀ y, L y = ∑ k ∈ Ico 1 p, y ^ k / (k : ℚ_[p]) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨-, -, hint⟩ := t4a_int p hp7 m hm hc M h N L hhc hM hh hN hL
  have hhx' : h x = ∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
      (((2 * k).choose k : ℕ) : ℚ_[p]) * (x / 4) ^ k := by
    rw [hh]; apply Finset.sum_congr rfl; intro k _; rw [hhc, div_pow]; ring
  have hhy' : h (1 - x) = ∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
      (((2 * k).choose k : ℕ) : ℚ_[p]) * ((1 - x) / 4) ^ k := by
    rw [hh]; apply Finset.sum_congr rfl; intro k _; rw [hhc, div_pow]; ring
  rw [← hhx', ← hhy'] at hS ⊢
  obtain ⟨hhX, -, -⟩ := hint x hxle
  obtain ⟨hhY, -, -⟩ := hint (1 - x) hx1le
  set SW := ∑ n ∈ range p, ∑ j ∈ range (n + 1),
        ((n.choose (2 * j) : ℕ) : ℚ_[p]) ^ 2 * ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 *
          (1 / (4 * x * (1 - x))) ^ j with hSW
  have hxp : x ^ p = x * x ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  have hyp : (1 - x) ^ p = (1 - x) * (1 - x) ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  have hx2m : x ^ (p - 1) = (x ^ m) ^ 2 := by rw [← pow_mul]; congr 1; omega
  have hy2m : (1 - x) ^ (p - 1) = ((1 - x) ^ m) ^ 2 := by rw [← pow_mul]; congr 1; omega
  have ha : x ^ m ≠ 0 := pow_ne_zero _ hx0
  have hb : (1 - x) ^ m ≠ 0 := pow_ne_zero _ hx10
  have key : ((x + x ^ p) * h x ^ 2 + ((1 - x) + (1 - x) ^ p) * h (1 - x) ^ 2) / (2 * (x * (1 - x)) ^ m) -
      (χ1 * x * h x ^ 2 / (1 - x) ^ m + χ2 * (1 - x) * h (1 - x) ^ 2 / x ^ m) =
      (x * (1 + x ^ (p - 1) - 2 * χ1 * x ^ m) * h x ^ 2 +
        (1 - x) * (1 + (1 - x) ^ (p - 1) - 2 * χ2 * (1 - x) ^ m) * h (1 - x) ^ 2) /
        (2 * (x * (1 - x)) ^ m) := by
    rw [hxp, hyp, hx2m, hy2m, mul_pow]
    field_simp
    ring
  have hDn : ‖(2 : ℚ_[p]) * (x * (1 - x)) ^ m‖ = 1 := by
    rw [norm_mul, norm_pow, norm_mul, hx, hx1, hp2]; norm_num
  rw [show SW - (χ1 * x * h x ^ 2 / (1 - x) ^ m + χ2 * (1 - x) * h (1 - x) ^ 2 / x ^ m) =
      (SW - ((x + x ^ p) * h x ^ 2 + ((1 - x) + (1 - x) ^ p) * h (1 - x) ^ 2) / (2 * (x * (1 - x)) ^ m)) +
      (((x + x ^ p) * h x ^ 2 + ((1 - x) + (1 - x) ^ p) * h (1 - x) ^ 2) / (2 * (x * (1 - x)) ^ m) -
      (χ1 * x * h x ^ 2 / (1 - x) ^ m + χ2 * (1 - x) * h (1 - x) ^ 2 / x ^ m)) by ring, key]
  refine t4a_add2 hS ?_
  rw [norm_div, hDn, div_one]
  exact t4a_add2
    (t4a_mul1' (t4a_mul1 hxle (t4a_chi p hp7 m hm x χ1 hχ1 hχ1x)) (t4a_powle p hhX 2))
    (t4a_mul1' (t4a_mul1 hx1le (t4a_chi p hp7 m hm (1 - x) χ2 hχ2 hχ2x)) (t4a_powle p hhY 2))

/-- Application in part 1/2: x = (1 - t0)/2 with t0 = 5s/18, s^2 = 13, gives w = -324, so
S p = ((x + x^p) h(x)^2 + ((1-x) + (1-x)^p) h(1-x)^2) / (2 (x(1-x))^m) mod p^2. -/
theorem t4a_Sapp (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (s x : ℚ_[p])
    (hs : s ^ 2 = 13) (hs1 : ‖s‖ ≤ 1) (hxs : x = (1 - 5 * s / 18) / 2) :
    ‖((S p : ℤ) : ℚ_[p]) -
      ((x + x ^ p) * (∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
          (((2 * k).choose k : ℕ) : ℚ_[p]) * (x / 4) ^ k) ^ 2 +
        ((1 - x) + (1 - x) ^ p) * (∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
          (((2 * k).choose k : ℕ) : ℚ_[p]) * ((1 - x) / 4) ^ k) ^ 2) /
        (2 * (x * (1 - x)) ^ m)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hp2 := t4a_norm2 p hp7
  have h18 := t4a_norm18 p hp7
  have h1296 := t4a_norm1296 p hp7
  have hxx : x * (1 - x) = -1 / 1296 := by rw [hxs]; linear_combination (-25 / 1296 : ℚ_[p]) * hs
  have h5 : ‖(5 : ℚ_[p])‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := p) 5; push_cast at this; exact this
  have hxle : ‖x‖ ≤ 1 := by
    rw [hxs, norm_div, hp2, div_one]
    refine t4a_sub2 (by rw [norm_one]) ?_
    rw [norm_div, h18, div_one, norm_mul]
    exact mul_le_one₀ h5 (norm_nonneg _) hs1
  have hx1le : ‖1 - x‖ ≤ 1 := t4a_one_sub p hxle
  have hprod : ‖x‖ * ‖1 - x‖ = 1 := by
    rw [← norm_mul, hxx, norm_div, norm_neg, norm_one, h1296, div_one]
  have hx : ‖x‖ = 1 := le_antisymm hxle (by nlinarith [norm_nonneg x, norm_nonneg (1 - x)])
  have hx1 : ‖1 - x‖ = 1 := le_antisymm hx1le (by nlinarith [norm_nonneg x, norm_nonneg (1 - x)])
  have hw : 1 / (4 * x * (1 - x)) = -324 := by rw [mul_assoc, hxx]; norm_num
  have := t4a_Sstar p hp7 m hm x hx hx1
  rw [hw] at this
  rw [t4a_S_eq]
  exact this


theorem t4a_H1 : OMA.R_oeis_a179536_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a179536_R1_H1_R1.H1
  intro p _ hp7 m hm s x hs hs1 hx
  exact t4a_Sapp p hp7 m hm s x hs hs1 hx

end OMA.A179536P1H1A

theorem OMA.solution : OMA.R_oeis_a179536_R1_H1_R1.H1 :=
  OMA.A179536P1H1A.t4a_H1
