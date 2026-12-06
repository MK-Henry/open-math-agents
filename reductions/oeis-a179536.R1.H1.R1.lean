import OMAReductions.R_oeis_a179536_R1
import Mathlib

-- Reduction oeis-a179536.R1.H1.R1 of step oeis-a179536.R1.H1 (part 1 of Sun's A179536 conjecture).
-- Credit: @MK-Henry
-- For primes p with (p/13) = (-1/p) = 1 and p = x^2 + 13 y^2: S(p) = 4x^2 - 2p mod p^2.
-- The argument is elementary (no Deuring reduction, no modular forms). This file proves Blocks B, C (global part)
-- and D and the assembly completely; three self-contained ingredients are kept as hypotheses:
--   H1 (Block A): S(p) is congruent mod p^2 to an explicit expression in X = (1 - 5s/18)/2 built from
--      h(X) = sum_k C(m,2k) C(2k,k) (X/4)^k, p = 2m + 1 (formal identity, Bailey and Euler transformations).
--   H2: the two symmetry identities D4, D5 of the explicit CM data N, D (degree 13 and 6 over Z[s], s^2 = 13)
--      under X -> b/X, 9b = 18 - 5s.
--   H3: the height identity D6 for P0 + phi P0 and P0 - phi P0 over a field of characteristic zero.
-- H2 and H3 are polynomial identities with large coefficients (certificate proofs); H1 is classical analysis
-- of hypergeometric sums. The remaining argument: Block B (local lemma replacing Coster-van Hamme),
-- Block C (heights via an exact parallelogram law, the invariant differential, the involution, reduction mod p),
-- Block D ((-2)^m h(1 - b/4) as a coefficient of (1 + 4s + b s^2)^(-1/2)) and the assembly for both roots s.

namespace OMA.R_oeis_a179536_R1_H1_R1
open OMA.S_oeis_a179536 Finset

/-- Block A: the supercongruence for S(p) modulo p^2 at X = (1 - 5s/18)/2, s^2 = 13
(a formal identity, Bailey and Euler transformations, a Pochhammer comparison mod p). -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ m : ℕ, p = 2 * m + 1 → ∀ s x : ℚ_[p],
    s ^ 2 = 13 → ‖s‖ ≤ 1 → x = (1 - 5 * s / 18) / 2 →
    ‖((S p : ℤ) : ℚ_[p]) -
      ((x + x ^ p) * (∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
          (((2 * k).choose k : ℕ) : ℚ_[p]) * (x / 4) ^ k) ^ 2 +
        ((1 - x) + (1 - x) ^ p) * (∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : ℚ_[p]) *
          (((2 * k).choose k : ℕ) : ℚ_[p]) * ((1 - x) / 4) ^ k) ^ 2) /
        (2 * (x * (1 - x)) ^ m)‖ ≤ (p : ℝ)⁻¹ ^ 2

section hyps
open Polynomial

/-- Data identities D4 and D5 for the CM data N, D, Wd = N' D - 2 N D' (twisted by b):
the involution X -> b/X maps N/D^2 to b/(N/D^2) and the y-coordinate accordingly. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] (s b : R), s ^ 2 = 13 → 9 * b = 18 - 5 * s → IsUnit (3 : R) →
    ∀ N D Wd : R[X],
      N = (-(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1) + C s * (32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1) →
      D = (9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0) + C s * (-(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0) →
      Wd = derivative N * D - 2 * N * derivative D →
      ∑ i ∈ range 14, C (N.coeff i * b ^ i) * X ^ (13 - i) = -(C (b ^ 7) * D ^ 2) ∧
      (∑ i ∈ range 19, C (Wd.coeff i * b ^ i) * X ^ (18 - i)) * N ^ 2 =
        X ^ 2 * Wd * D * (∑ i ∈ range 7, C (D.coeff i * b ^ i) * X ^ (6 - i)) ^ 3

/-- Data identity D6: the x-coordinates of P0 + phi P0 and P0 - phi P0 have height at most 14. -/
def H3 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] (φ : R →+* K) (s k b : R),
    s ^ 2 = 13 → k ^ 2 = -13 → 9 * b = 18 - 5 * s →
    ∀ N D Wd : R[X],
      N = (-(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1) + C s * (32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1) →
      D = (9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0) + C s * (-(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0) →
      Wd = derivative N * D - 2 * N * derivative D →
      ∃ U V : K[X], V ≠ 0 ∧ U.natDegree ≤ 14 ∧ V.natDegree ≤ 14 ∧
        V * ((X ^ 3 + C 4 * X ^ 2 + C (φ b) * X) * (Wd.map φ - C (φ k) * D.map φ ^ 3) ^ 2 -
          (C 4 + X) * C (φ k ^ 2) * D.map φ ^ 2 * (N.map φ - X * D.map φ ^ 2) ^ 2 -
          C (φ k ^ 2) * N.map φ * (N.map φ - X * D.map φ ^ 2) ^ 2) =
        U * (C (φ k ^ 2) * D.map φ ^ 2 * (N.map φ - X * D.map φ ^ 2) ^ 2)

end hyps

section blockB

/-! ===== PB_Bcoeff.lean ===== -/


theorem t5b_Bcoeff {K : Type*} [Field K] (p : ℕ) (κ b : K) (hκ : κ ≠ 0) (A B : Polynomial K)
    (hB : Polynomial.C κ * B = ∑ i ∈ range (p + 1),
        Polynomial.C (A.coeff i * b ^ i) * Polynomial.X ^ (p - i)) :
    B.natDegree ≤ p ∧ ∀ j, j ≤ p → B.coeff (p - j) = A.coeff j * b ^ j / κ := by
  have hc : ∀ k, κ * B.coeff k =
      ∑ i ∈ range (p + 1), if k = p - i then A.coeff i * b ^ i else 0 := by
    intro k
    rw [← Polynomial.coeff_C_mul, hB, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
  constructor
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h1 := hc k
    rw [Finset.sum_eq_zero (fun i _ => if_neg (by omega))] at h1
    exact (mul_eq_zero.mp h1).resolve_left hκ
  · intro j hj
    have h1 := hc (p - j)
    rw [Finset.sum_eq_single j
      (fun i hi hij => if_neg (by rw [Finset.mem_range] at hi; omega))
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos rfl] at h1
    rw [eq_div_iff hκ, ← h1, mul_comm]


/-! ===== PB_Mcoeff.lean ===== -/



lemma t5bMc_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem t5b_Mcoeff {K : Type*} [Field K] (N : ℕ) (g : ℕ → K) (Λ : Polynomial K)
    (hΛ : Λ = ∑ j ∈ range (N + 1), Polynomial.C (g j / (2 * (j : K) + 1)) * Polynomial.X ^ j)
    (k : ℕ) (hk : k ≤ N + 1) :
    (Polynomial.X * Λ ^ 2).coeff k = ∑ j ∈ range k,
      g j * g (k - 1 - j) / ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) := by
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_X_mul, pow_two, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    dsimp only
    rw [hΛ, t5bMc_sumX_coeff, t5bMc_sumX_coeff, if_pos (by omega), if_pos (by omega),
      show k + 1 - 1 - j = k - j by omega, div_mul_div_comm]


/-! ===== PB_binom.lean ===== -/



lemma t5bbinom_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

lemma t5bbinom_key {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (-1 / 4 : K) ^ (n + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : K) * 2 * ((n : K) + 1) =
      -(2 * (n : K) + 1) * ((-1 / 4 : K) ^ n * (((2 * n).choose n : ℕ) : K)) := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((n : K) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : K) =
      2 * (2 * (n : K) + 1) * (((2 * n).choose n : ℕ) : K) := by
    exact_mod_cast h
  rw [pow_succ]
  linear_combination (-1 / 2 : K) * (-1 / 4 : K) ^ n * h'

theorem t5b_binom {K : Type*} [Field K] [CharZero K] (N : ℕ) (Cs : Polynomial K)
    (hCs : Cs = ∑ n ∈ range (N + 1),
      Polynomial.C ((-1 / 4 : K) ^ n * (((2 * n).choose n : ℕ) : K)) * Polynomial.X ^ n) :
    Polynomial.X ^ (N + 1) ∣ Cs ^ 2 * (1 + Polynomial.X) - 1 := by
  have hc : ∀ k, Cs.coeff k = if k < N + 1 then
      (-1 / 4 : K) ^ k * (((2 * k).choose k : ℕ) : K) else 0 := by
    intro k; rw [hCs, t5bbinom_sumX_coeff]
  have hE : Polynomial.X ^ N ∣ Polynomial.C 2 * Polynomial.derivative Cs +
      Polynomial.X * (Polynomial.C 2 * Polynomial.derivative Cs) + Cs := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rcases d with _ | d
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative, hc, hc, if_pos (by omega),
        if_pos (by omega)]
      have := t5bbinom_key (K := K) 0
      simp only [Nat.cast_zero, zero_add, mul_zero] at this ⊢
      linear_combination this
    · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
        Polynomial.coeff_derivative, hc, hc, if_pos (by omega), if_pos (by omega)]
      have := t5bbinom_key (K := K) (d + 1)
      push_cast at this ⊢
      linear_combination this
  have hQ : Polynomial.X ^ N ∣ Polynomial.derivative (Cs ^ 2 * (1 + Polynomial.X)) := by
    have e : Polynomial.derivative (Cs ^ 2 * (1 + Polynomial.X)) =
        Cs * (Polynomial.C 2 * Polynomial.derivative Cs +
          Polynomial.X * (Polynomial.C 2 * Polynomial.derivative Cs) + Cs) := by
      have h2 : (Polynomial.C (2 : K)) = 2 := map_ofNat Polynomial.C 2
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
        Polynomial.derivative_one, Polynomial.derivative_X]
      try simp only [Nat.cast_ofNat]
      try rw [h2]
      ring
    rw [e]; exact Dvd.dvd.mul_left hE Cs
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_one]
  rcases d with _ | d
  · rw [if_pos rfl, pow_two, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, hc,
      if_pos (by omega)]
    simp
  · rw [if_neg (by omega), sub_zero]
    have h1 := (Polynomial.X_pow_dvd_iff.mp hQ) d (by omega)
    rw [Polynomial.coeff_derivative] at h1
    have h2 : ((d : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    exact (mul_eq_zero.mp h1).resolve_right h2

/-! ===== PB_compcoeff.lean ===== -/



theorem t5b_compcoeff {R : Type*} [CommRing R] (P Θ : Polynomial R) (hΘ : Θ.coeff 0 = 0) (n : ℕ) :
    (P.comp Θ).coeff n = ∑ k ∈ range (n + 1), P.coeff k * (Θ ^ k).coeff n := by
  have hX : Polynomial.X ∣ Θ := Polynomial.X_dvd_iff.mpr hΘ
  have hvan : ∀ k, n < k → (Θ ^ k).coeff n = 0 := by
    intro k hk
    exact (Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX k)) n hk
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul]
  have hs : P.support ⊆ range (P.natDegree + n + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)
    omega
  rw [Finset.sum_subset hs (fun k _ hk => by
    rw [Polynomial.mem_support_iff, not_not] at hk; rw [hk, zero_mul])]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun k _ hk => ?_)
  rw [Finset.mem_range, not_lt] at hk
  rw [hvan k (by omega), mul_zero]


/-! ===== PB_gcoeff.lean ===== -/



lemma t5bgcoeff_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

lemma t5bgcoeff_lin {K : Type*} [Field K] (b : K) (n : ℕ) :
    (Polynomial.C b * Polynomial.X + Polynomial.C 4) ^ n = ∑ i ∈ range (n + 1),
      Polynomial.C (b ^ i * 4 ^ (n - i) * ((n.choose i : ℕ) : K)) * Polynomial.X ^ i := by
  rw [add_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [map_mul, map_pow, map_natCast, mul_pow]
  ring

theorem t5b_gcoeff {K : Type*} [Field K] [CharZero K] (N : ℕ) (b : K) (Cs : Polynomial K)
    (hCs : Cs = ∑ n ∈ range (N + 1),
      Polynomial.C ((-1 / 4 : K) ^ n * (((2 * n).choose n : ℕ) : K)) * Polynomial.X ^ n)
    (j : ℕ) (hj : j ≤ N) :
    (Cs.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2)).coeff j =
      ∑ n ∈ range (j + 1), (-1 : K) ^ n * (((2 * n).choose n : ℕ) : K) *
        ((n.choose (j - n) : ℕ) : K) * (b / 4) ^ (j - n) := by
  have hy : Polynomial.C 4 * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 =
      Polynomial.X * (Polynomial.C b * Polynomial.X + Polynomial.C (4 : K)) := by ring
  rw [hCs, hy, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', t5bgcoeff_lin, t5bgcoeff_sumX_coeff]
  have hsub : range (j + 1) ⊆ range (N + 1) := by
    intro n hn; rw [Finset.mem_range] at hn ⊢; omega
  rw [← Finset.sum_subset hsub (fun n _ hn => by
    rw [Finset.mem_range] at hn; rw [if_neg (by omega), mul_zero])]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.mem_range] at hn
  rw [if_pos (by omega)]
  split_ifs with h
  · obtain ⟨k, hk⟩ : ∃ k, n = k + (j - n) := ⟨n - (j - n), by omega⟩
    have hk' : n - (j - n) = k := by omega
    rw [hk']
    have h4 : (4 : K) ≠ 0 := by norm_num
    generalize j - n = i at hk ⊢
    subst hk
    rw [div_pow, div_pow, pow_add, pow_add, neg_pow, one_pow]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (n := n) (k := j - n) (by omega)]
    simp

/-! ===== PB_gint.lean ===== -/



theorem t5b_gint (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (b : ℚ_[p]) (hb : ‖b‖ ≤ 1) (j : ℕ) :
    ‖∑ n ∈ range (j + 1), (-1 : ℚ_[p]) ^ n * (((2 * n).choose n : ℕ) : ℚ_[p]) *
        ((n.choose (j - n) : ℕ) : ℚ_[p]) * (b / 4) ^ (j - n)‖ ≤ 1 := by
  have h4 : ‖(4 : ℚ_[p])‖ = 1 := by
    have h : ‖((4 : ℕ) : ℚ_[p])‖ = 1 := by
      rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out]
      intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    exact_mod_cast h
  have hb4 : ‖b / 4‖ ≤ 1 := by rw [norm_div, h4, div_one]; exact hb
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun n _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine mul_le_one₀ (mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _) (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)) (norm_nonneg _) ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hb4


/-! ===== PB_inv.lean ===== -/


lemma t5binv_coeff_mul_le {p : ℕ} [Fact p.Prime] (P Q : Polynomial ℚ_[p]) (α β : ℝ)
    (hP : ∀ i, ‖P.coeff i‖ ≤ α) (hQ : ∀ i, ‖Q.coeff i‖ ≤ β) (i : ℕ) :
    ‖(P * Q).coeff i‖ ≤ α * β := by
  rw [Polynomial.coeff_mul]
  have hα : 0 ≤ α := (norm_nonneg _).trans (hP 0)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hα ((norm_nonneg _).trans (hQ 0))) ?_
  intro x _
  rw [norm_mul]
  exact mul_le_mul (hP _) (hQ _) (norm_nonneg _) hα

theorem t5b_inv (p : ℕ) [Fact p.Prime] (U : Polynomial ℚ_[p]) (hU0 : ‖U.coeff 0‖ = 1)
    (hU : ∀ j, 1 ≤ j → ‖U.coeff j‖ ≤ (p : ℝ)⁻¹) (N : ℕ) :
    ∃ V : Polynomial ℚ_[p], Polynomial.X ^ (N + 1) ∣ U * V - 1 ∧ V.coeff 0 = (U.coeff 0)⁻¹ ∧
      ∀ j, 1 ≤ j → ‖V.coeff j‖ ≤ (p : ℝ)⁻¹ := by
  have hu0 : U.coeff 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hU0; exact zero_ne_one hU0
  have hui : ‖(U.coeff 0)⁻¹‖ = 1 := by rw [norm_inv, hU0, inv_one]
  have hp1 : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  obtain ⟨d, hd⟩ : ∃ d : Polynomial ℚ_[p],
      d = -(Polynomial.C ((U.coeff 0)⁻¹) * (U - Polynomial.C (U.coeff 0))) := ⟨_, rfl⟩
  have hd0 : d.coeff 0 = 0 := by
    rw [hd, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_zero, sub_self, mul_zero, neg_zero]
  have hdj : ∀ i, ‖d.coeff i‖ ≤ (p : ℝ)⁻¹ := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, hd0, norm_zero]; exact hp0
    · rw [hd, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C, if_neg (by omega), sub_zero, norm_neg, norm_mul, hui, one_mul]
      exact hU i h
  have hdk : ∀ k, ∀ i, ‖(d ^ (k + 1)).coeff i‖ ≤ (p : ℝ)⁻¹ := by
    intro k
    induction k with
    | zero => simpa using hdj
    | succ k ih =>
      intro i
      rw [pow_succ]
      exact (t5binv_coeff_mul_le _ _ _ _ ih hdj i).trans
        (mul_le_of_le_one_left hp0 hp1)
  have hXd : Polynomial.X ∣ d := Polynomial.X_dvd_iff.mpr hd0
  have hU' : U = Polynomial.C (U.coeff 0) * (1 - d) := by
    rw [hd, mul_sub, mul_one, mul_neg, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hu0,
      Polynomial.C_1, one_mul]
    ring
  refine ⟨Polynomial.C ((U.coeff 0)⁻¹) * ∑ k ∈ range (N + 1), d ^ k, ?_, ?_, ?_⟩
  · have e : U * (Polynomial.C ((U.coeff 0)⁻¹) * ∑ k ∈ range (N + 1), d ^ k) - 1 =
        -(d ^ (N + 1)) := by
      have hg := geom_sum_mul d (N + 1)
      have hc : Polynomial.C (U.coeff 0) * Polynomial.C ((U.coeff 0)⁻¹) =
          (1 : Polynomial ℚ_[p]) := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hu0, Polynomial.C_1]
      linear_combination (Polynomial.C ((U.coeff 0)⁻¹) * ∑ k ∈ range (N + 1), d ^ k) * hU' +
        (-1 : Polynomial ℚ_[p]) * hg + (1 - d) * (∑ k ∈ range (N + 1), d ^ k) * hc
    rw [e]
    exact (dvd_neg).mpr (pow_dvd_pow_of_dvd hXd _)
  · rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_range_succ',
      Finset.sum_eq_zero, zero_add, pow_zero, Polynomial.coeff_one_zero, mul_one]
    intro k _
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, hd0, zero_pow (Nat.succ_ne_zero k)]
  · intro j hj
    rw [Polynomial.coeff_C_mul, norm_mul, hui, one_mul, Polynomial.finsetSum_coeff,
      Finset.sum_range_succ', pow_zero, Polynomial.coeff_one, if_neg (by omega), add_zero]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp0 (fun k _ => hdk k j)


/-! ===== PB_lem1.lean ===== -/



lemma t5blem1_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem t5b_lem1 {K : Type*} [Field K] [CharZero K] (N : ℕ) (g : ℕ → K) (F Λ G : Polynomial K)
    (hΛ : Λ = ∑ j ∈ range (N + 1), Polynomial.C (g j / (2 * (j : K) + 1)) * Polynomial.X ^ j)
    (hG : G = ∑ j ∈ range (N + 1), Polynomial.C (g j) * Polynomial.X ^ j)
    (hGF : Polynomial.X ^ (N + 1) ∣ G ^ 2 * F - 1) :
    Polynomial.X ^ (N + 2) ∣ Polynomial.X * F * (Polynomial.derivative (Polynomial.X * Λ ^ 2)) ^ 2 -
      Polynomial.X * Λ ^ 2 := by
  have key : Λ + Polynomial.C 2 * (Polynomial.X * Polynomial.derivative Λ) = G := by
    ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hG, t5blem1_sumX_coeff]
    rcases n with _ | k
    · rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, hΛ, t5blem1_sumX_coeff]
      simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hΛ]
      simp only [t5blem1_sumX_coeff]
      split_ifs with h1
      · have hne : ((2 * (k + 1) + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hne ⊢
        field_simp
        ring
      · simp
  have hM' : Polynomial.derivative (Polynomial.X * Λ ^ 2) = Λ * G := by
    rw [← key, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sq]
    ring
  rw [hM']
  have e : Polynomial.X * F * (Λ * G) ^ 2 - Polynomial.X * Λ ^ 2 =
      (Polynomial.X * Λ ^ 2) * (G ^ 2 * F - 1) := by ring
  rw [e, show N + 2 = 1 + (N + 1) by omega, pow_add, pow_one]
  exact mul_dvd_mul (dvd_mul_right Polynomial.X _) hGF


/-! ===== PB_low.lean ===== -/



lemma t5blow_split {K : Type*} [Field K] (n : ℕ) (Θ : Polynomial K) (hΘ0 : Θ.coeff 0 = 0)
    (hne : ¬ Polynomial.X ^ (n + 1) ∣ Θ) :
    ∃ s : ℕ, ∃ T : Polynomial K, s + 1 ≤ n ∧ Θ = Polynomial.X ^ (s + 1) * T ∧
      T.coeff 0 ≠ 0 ∧ T.coeff 0 = Θ.coeff (s + 1) := by
  rw [Polynomial.X_pow_dvd_iff] at hne
  push Not at hne
  obtain ⟨d, hd, hdne⟩ := hne
  have hex : ∃ r, Θ.coeff r ≠ 0 := ⟨d, hdne⟩
  classical
  set r := Nat.find hex with hr
  have hrne : Θ.coeff r ≠ 0 := Nat.find_spec hex
  have hrd : r ≤ d := Nat.find_min' hex hdne
  have hlt : ∀ i < r, Θ.coeff i = 0 := by
    intro i hi
    by_contra hc
    exact Nat.find_min hex hi hc
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hrne
    exact hrne hΘ0
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hdvd : Polynomial.X ^ r ∣ Θ := (Polynomial.X_pow_dvd_iff).2 hlt
  obtain ⟨T, hT⟩ := hdvd
  have hT0 : T.coeff 0 = Θ.coeff r := by
    rw [hT, ← Polynomial.coeff_X_pow_mul T r 0, zero_add]
  refine ⟨s, T, by omega, ?_, ?_, ?_⟩
  · rw [hT, hs]
  · rw [hT0]; exact hrne
  · rw [hT0, hs]

lemma t5blow_deriv {K : Type*} [Field K] (s : ℕ) (T : Polynomial K) :
    Polynomial.derivative (Polynomial.X ^ (s + 1) * T) =
      Polynomial.X ^ s * (Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T) := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
  ring

lemma t5blow_coeff {K : Type*} [Field K] (k : ℕ) (A : Polynomial K) :
    (Polynomial.X ^ k * A).coeff k = A.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_X_pow_mul A k 0, zero_add]

theorem t5b_low {K : Type*} [Field K] [CharZero K] (n : ℕ) (c : K) (hc : c ≠ 0)
    (F H Θ : Polynomial K) (hF : F.coeff 0 = 1) (hH : H.coeff 0 = 1) (hΘ0 : Θ.coeff 0 = 0)
    (hne : ¬ Polynomial.X ^ (n + 1) ∣ Θ)
    (h : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C c * Θ * H) :
    Θ.coeff 1 = c := by
  obtain ⟨s, T, hsn, hT, hT0, hT0'⟩ := t5blow_split n Θ hΘ0 hne
  have hF' : F.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hF]
  have hH' : H.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hH]
  have hT' : T.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hT0
  set U := Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T with hU
  have hd : Polynomial.derivative Θ = Polynomial.X ^ s * U := by
    rw [hT, t5blow_deriv]
  have hc0 := (Polynomial.X_pow_dvd_iff.1 h) (s + 1) (by omega)
  have hsplit : Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 - Polynomial.C c * Θ * H =
      Polynomial.X ^ (s + 1) * (Polynomial.X ^ s * (F * U ^ 2) - Polynomial.C c * T * H) := by
    rw [hd, hT]; ring
  rw [hsplit, t5blow_coeff] at hc0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, hF', hH', hU, Polynomial.eval_add] at hc0
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, zero_mul, add_zero, mul_one] at hc0
    have : T.eval 0 * (T.eval 0 - c) = 0 := by linear_combination hc0
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hT'
    · rw [← hT0', Polynomial.coeff_zero_eq_eval_zero]; linear_combination h1
  · have : (0 : K) ^ s = 0 := zero_pow (by omega)
    rw [this] at hc0
    simp only [zero_mul, zero_sub, mul_one, neg_eq_zero, mul_eq_zero] at hc0
    rcases hc0 with h1 | h1
    · exact absurd h1 hc
    · exact absurd h1 hT'


/-! ===== PB_mu.lean ===== -/

lemma t5bmu_dn (p : ℕ) [Fact p.Prime] (d : ℕ) (hd0 : 0 < d) (hd : d < 2 * p) (hne : d ≠ p) :
    ‖(d : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, (Fact.out : p.Prime).coprime_iff_not_dvd]
  rintro ⟨c, rfl⟩
  rcases c with _ | _ | c
  · simp at hd0
  · simp at hne
  · nlinarith

lemma t5bmu_cast (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (2 * (j : ℚ_[p]) + 1) = ((2 * j + 1 : ℕ) : ℚ_[p]) := by
  push_cast; ring

lemma t5bmu_dnorm (p : ℕ) [Fact p.Prime] (j : ℕ) (h : 2 * j + 1 < 2 * p) (hne : 2 * j + 1 ≠ p) :
    ‖2 * (j : ℚ_[p]) + 1‖ = 1 := by
  rw [t5bmu_cast]; exact t5bmu_dn p _ (by omega) h hne

lemma t5bmu_dnormp (p : ℕ) [Fact p.Prime] (j : ℕ) (h : 2 * j + 1 = p) :
    ‖2 * (j : ℚ_[p]) + 1‖ = (p : ℝ)⁻¹ := by
  rw [t5bmu_cast, h, Padic.norm_p]

lemma t5bmu_term (p : ℕ) [Fact p.Prime] (g : ℕ → ℚ_[p]) (hg : ∀ j, ‖g j‖ ≤ 1) (j j' : ℕ)
    (c : ℝ) (hc : 0 < c)
    (hD : c ≤ ‖(2 * (j : ℚ_[p]) + 1) * (2 * (j' : ℚ_[p]) + 1)‖) :
    ‖g j * g j' / ((2 * (j : ℚ_[p]) + 1) * (2 * (j' : ℚ_[p]) + 1))‖ ≤ c⁻¹ := by
  rw [norm_div]
  have hDpos : 0 < ‖(2 * (j : ℚ_[p]) + 1) * (2 * (j' : ℚ_[p]) + 1)‖ := hc.trans_le hD
  rw [div_le_iff₀ hDpos]
  calc ‖g j * g j'‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_mul (hg j) (hg j') (norm_nonneg _) zero_le_one).trans (by norm_num)
    _ = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
    _ ≤ c⁻¹ * ‖(2 * (j : ℚ_[p]) + 1) * (2 * (j' : ℚ_[p]) + 1)‖ :=
        mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hc.le)

theorem t5b_mu (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (g : ℕ → ℚ_[p]) (hg : ∀ j, ‖g j‖ ≤ 1) :
    (∀ k, k ≤ m → ‖∑ j ∈ range k, g j * g (k - 1 - j) /
        ((2 * (j : ℚ_[p]) + 1) * (2 * ((k - 1 - j : ℕ) : ℚ_[p]) + 1))‖ ≤ 1) ∧
    (∀ k, k < p → ‖(p : ℚ_[p]) * ∑ j ∈ range k, g j * g (k - 1 - j) /
        ((2 * (j : ℚ_[p]) + 1) * (2 * ((k - 1 - j : ℕ) : ℚ_[p]) + 1))‖ ≤ 1) ∧
    ‖(∑ j ∈ range p, g j * g (p - 1 - j) /
        ((2 * (j : ℚ_[p]) + 1) * (2 * ((p - 1 - j : ℕ) : ℚ_[p]) + 1))) - g m ^ 2 / (p : ℚ_[p]) ^ 2‖ ≤ 1 ∧
    ‖(p : ℚ_[p]) ^ 2 * ∑ j ∈ range p, g j * g (p - 1 - j) /
        ((2 * (j : ℚ_[p]) + 1) * (2 * ((p - 1 - j : ℕ) : ℚ_[p]) + 1))‖ ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hpinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hpQ : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : ∀ k, k ≤ m → ‖∑ j ∈ range k, g j * g (k - 1 - j) /
      ((2 * (j : ℚ_[p]) + 1) * (2 * ((k - 1 - j : ℕ) : ℚ_[p]) + 1))‖ ≤ 1 := by
    intro k hk
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have := t5bmu_term p g hg j (k - 1 - j) 1 one_pos (by
      rw [norm_mul, t5bmu_dnorm p j (by omega) (by omega),
        t5bmu_dnorm p (k - 1 - j) (by omega) (by omega)]; norm_num)
    rwa [inv_one] at this
  have h2 : ∀ k, k < p → ‖(p : ℚ_[p]) * ∑ j ∈ range k, g j * g (k - 1 - j) /
      ((2 * (j : ℚ_[p]) + 1) * (2 * ((k - 1 - j : ℕ) : ℚ_[p]) + 1))‖ ≤ 1 := by
    intro k hk
    rw [norm_mul, Padic.norm_p]
    have hs : ‖∑ j ∈ range k, g j * g (k - 1 - j) /
        ((2 * (j : ℚ_[p]) + 1) * (2 * ((k - 1 - j : ℕ) : ℚ_[p]) + 1))‖ ≤ (p : ℝ) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpR.le (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hD : (p : ℝ)⁻¹ ≤
          ‖(2 * (j : ℚ_[p]) + 1) * (2 * ((k - 1 - j : ℕ) : ℚ_[p]) + 1)‖ := by
        rw [norm_mul]
        by_cases hj1 : 2 * j + 1 = p
        · rw [t5bmu_dnormp p j hj1, t5bmu_dnorm p (k - 1 - j) (by omega) (by omega), mul_one]
        · rw [t5bmu_dnorm p j (by omega) hj1]
          by_cases hj2 : 2 * (k - 1 - j) + 1 = p
          · rw [t5bmu_dnormp p _ hj2, one_mul]
          · rw [t5bmu_dnorm p _ (by omega) hj2, one_mul]; exact hpinv
      have := t5bmu_term p g hg j (k - 1 - j) _ (inv_pos.mpr hpR) hD
      rwa [inv_inv] at this
    calc (p : ℝ)⁻¹ * ‖∑ j ∈ range k, g j * g (k - 1 - j) /
          ((2 * (j : ℚ_[p]) + 1) * (2 * ((k - 1 - j : ℕ) : ℚ_[p]) + 1))‖ ≤ (p : ℝ)⁻¹ * p :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpR.le)
      _ = 1 := inv_mul_cancel₀ hpR.ne'
  have h3 : ‖(∑ j ∈ range p, g j * g (p - 1 - j) /
      ((2 * (j : ℚ_[p]) + 1) * (2 * ((p - 1 - j : ℕ) : ℚ_[p]) + 1))) -
        g m ^ 2 / (p : ℚ_[p]) ^ 2‖ ≤ 1 := by
    have hmem : m ∈ range p := by rw [Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ hmem]
    have hT : g m * g (p - 1 - m) /
        ((2 * (m : ℚ_[p]) + 1) * (2 * ((p - 1 - m : ℕ) : ℚ_[p]) + 1)) =
          g m ^ 2 / (p : ℚ_[p]) ^ 2 := by
      have e1 : p - 1 - m = m := by omega
      have e2 : 2 * (m : ℚ_[p]) + 1 = p := by
        rw [t5bmu_cast]; exact congrArg Nat.cast hm.symm
      rw [e1, e2, sq, sq]
    rw [hT, add_sub_cancel_left]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun j hj => ?_)
    rw [Finset.mem_erase, Finset.mem_range] at hj
    obtain ⟨hjm, hjp⟩ := hj
    have := t5bmu_term p g hg j (p - 1 - j) 1 one_pos (by
      rw [norm_mul, t5bmu_dnorm p j (by omega) (by omega),
        t5bmu_dnorm p (p - 1 - j) (by omega) (by omega)]; norm_num)
    rwa [inv_one] at this
  refine ⟨h1, h2, h3, ?_⟩
  generalize (∑ j ∈ range p, g j * g (p - 1 - j) /
      ((2 * (j : ℚ_[p]) + 1) * (2 * ((p - 1 - j : ℕ) : ℚ_[p]) + 1))) = S at h3 ⊢
  have hc : (p : ℚ_[p]) ^ 2 * (g m ^ 2 / (p : ℚ_[p]) ^ 2) = g m ^ 2 := by field_simp
  have key : (p : ℚ_[p]) ^ 2 * S = (p : ℚ_[p]) ^ 2 * (S - g m ^ 2 / (p : ℚ_[p]) ^ 2) + g m ^ 2 := by
    linear_combination hc
  rw [key]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_pow, Padic.norm_p]
    exact (mul_le_mul (pow_le_one₀ (inv_nonneg.mpr hpR.le) hpinv) h3 (norm_nonneg _)
      zero_le_one).trans (by norm_num)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg m)


/-! ===== PB_powcoeff.lean ===== -/

lemma t5bpowcoeff_zero (p : ℕ) [Fact p.Prime] (Θ : Polynomial ℚ_[p]) (hΘ0 : Θ.coeff 0 = 0)
    (k : ℕ) : (Θ ^ (k + 1)).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
    hΘ0, zero_pow (Nat.succ_ne_zero k)]

lemma t5bpowcoeff_step (p : ℕ) [Fact p.Prime] (Θ : Polynomial ℚ_[p]) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → ‖Θ.coeff i‖ ≤ (p : ℝ)⁻¹) (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hk : ∀ i, i < p → ‖(Θ ^ (k + 1)).coeff i‖ ≤ B) (i : ℕ) (hi : i ≤ p) :
    ‖(Θ ^ (k + 1 + 1)).coeff i‖ ≤ B * (p : ℝ)⁻¹ := by
  rw [pow_succ, Polynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, hΘ0, mul_zero, norm_zero]; positivity
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, t5bpowcoeff_zero p Θ hΘ0 k, zero_mul, norm_zero]; positivity
  rw [norm_mul]
  exact mul_le_mul (hk _ (by omega)) (hΘi _ h2 (by omega)) (norm_nonneg _) hB

theorem t5b_powcoeff (p : ℕ) [Fact p.Prime] (Θ : Polynomial ℚ_[p]) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → ‖Θ.coeff i‖ ≤ (p : ℝ)⁻¹) (k : ℕ) (hk : 2 ≤ k) :
    ‖(Θ ^ k).coeff p‖ ≤ (p : ℝ)⁻¹ ^ k := by
  have hall : ∀ n, ∀ i, i < p → ‖(Θ ^ (n + 1)).coeff i‖ ≤ (p : ℝ)⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [zero_add, pow_one, pow_one]
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, hΘ0, norm_zero]; positivity
      · exact hΘi i h hi
    | succ n ih =>
      intro i hi
      rw [pow_succ ((p : ℝ)⁻¹)]
      exact t5bpowcoeff_step p Θ hΘ0 hΘi n _ (by positivity) ih i hi.le
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 1 := ⟨k - 2, by omega⟩
  rw [pow_succ ((p : ℝ)⁻¹)]
  exact t5bpowcoeff_step p Θ hΘ0 hΘi n _ (by positivity) (hall n) p le_rfl


/-! ===== PB_quot.lean ===== -/


lemma t5bquot_dvd_deriv {K : Type*} [Field K] (n : ℕ) (E : Polynomial K)
    (hE : Polynomial.X ^ (n + 1) ∣ E) : Polynomial.X ^ n ∣ Polynomial.derivative E := by
  obtain ⟨G, rfl⟩ := hE
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
  exact ⟨Polynomial.C ((n + 1 : ℕ) : K) * G + Polynomial.X * Polynomial.derivative G, by ring⟩

lemma t5bquot_key {R : Type*} [CommRing R] (x F At dAt Bt dBt Θ dΘ E dE c a b : R)
    (hBt : Bt = At * Θ - E) (hdBt : dBt = dAt * Θ + At * dΘ - dE)
    (h : x * F * (dAt * Bt - At * dBt) ^ 2 = c * At * Bt * (At ^ 2 + a * At * Bt + b * Bt ^ 2)) :
    At ^ 4 * (x * F * dΘ ^ 2 - c * Θ * (1 + a * Θ + b * Θ ^ 2)) =
      x * (At * dE - dAt * E) * (F * ((At * dE - dAt * E) - 2 * (dAt * Bt - At * dBt))) -
        E * (c * At * (At ^ 2 + a * At * (2 * (At * Θ) - E) +
          b * (3 * (At * Θ) ^ 2 - 3 * (At * Θ) * E + E ^ 2))) := by
  subst hBt hdBt
  linear_combination h

theorem t5b_quot {K : Type*} [Field K] (n : ℕ) (a b c : K) (At Bt Θ : Polynomial K)
    (hA0 : At.coeff 0 ≠ 0) (hΘ : Polynomial.X ^ (n + 1) ∣ At * Θ - Bt)
    (h : Polynomial.X * (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) *
        (Polynomial.derivative At * Bt - At * Polynomial.derivative Bt) ^ 2 =
      Polynomial.C c * At * Bt * (At ^ 2 + Polynomial.C a * At * Bt + Polynomial.C b * Bt ^ 2)) :
    Polynomial.X ^ (n + 1) ∣
      Polynomial.X * (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) *
          (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C c * Θ * (1 + Polynomial.C a * Θ + Polynomial.C b * Θ ^ 2) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = At * Θ - Bt := ⟨_, rfl⟩
  rw [← hEdef] at hΘ
  have hdBt : Polynomial.derivative Bt = Polynomial.derivative At * Θ +
      At * Polynomial.derivative Θ - Polynomial.derivative E := by
    rw [hEdef, Polynomial.derivative_sub, Polynomial.derivative_mul]; ring
  have hBt : Bt = At * Θ - E := by rw [hEdef]; ring
  have key := t5bquot_key Polynomial.X
    (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2)
    At (Polynomial.derivative At) Bt (Polynomial.derivative Bt) Θ (Polynomial.derivative Θ)
    E (Polynomial.derivative E) (Polynomial.C c) (Polynomial.C a) (Polynomial.C b) hBt hdBt h
  have hRd : Polynomial.X ^ n ∣ At * Polynomial.derivative E - Polynomial.derivative At * E :=
    dvd_sub (Dvd.dvd.mul_left (t5bquot_dvd_deriv n E hΘ) _)
      (Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hΘ) _)
  have hXR : Polynomial.X ^ (n + 1) ∣
      Polynomial.X * (At * Polynomial.derivative E - Polynomial.derivative At * E) := by
    rw [pow_succ']; exact mul_dvd_mul_left _ hRd
  have hall : Polynomial.X ^ (n + 1) ∣ At ^ 4 *
      (Polynomial.X * (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) *
          (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C c * Θ * (1 + Polynomial.C a * Θ + Polynomial.C b * Θ ^ 2)) := by
    rw [key]
    exact dvd_sub (Dvd.dvd.mul_right hXR _) (Dvd.dvd.mul_right hΘ _)
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left (n + 1) ?_ hall
  intro hX
  exact hA0 (Polynomial.X_dvd_iff.mp (Polynomial.prime_X.dvd_of_dvd_pow hX))


/-! ===== PB_refl.lean ===== -/


lemma t5brefl_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

lemma t5brefl_eval {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) (hQ : Q.natDegree ≤ p)
    (x : K) (hx : x ≠ 0) :
    (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j).eval x =
      x ^ p * Q.eval x⁻¹ := by
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (n := p + 1) (by omega),
    Finset.mul_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_range_reflect (fun j => Q.coeff (p - j) * x ^ j) (p + 1)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [show p + 1 - 1 - j = p - j by omega, show p - (p - j) = j by omega,
    pow_sub₀ x hx (by omega : j ≤ p), inv_pow]
  ring

lemma t5brefl_XD_coeff {K : Type*} [Field K] (Q : Polynomial K) (m : ℕ) :
    (Polynomial.X * Polynomial.derivative Q).coeff m = Q.coeff m * m := by
  rcases m with _ | m
  · simp
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

lemma t5brefl_deriv {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) :
    Polynomial.X * Polynomial.derivative
        (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j) =
      Polynomial.C (p : K) *
          (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j) -
        ∑ j ∈ range (p + 1), Polynomial.C ((Polynomial.X * Polynomial.derivative Q).coeff (p - j)) *
          Polynomial.X ^ j := by
  ext m
  simp only [t5brefl_XD_coeff, t5brefl_sumX_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  split_ifs with hm
  · rw [Nat.cast_sub (by omega)]
    ring
  · simp

lemma t5brefl_deval {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) (hQ : Q.natDegree ≤ p)
    (x : K) (hx : x ≠ 0) :
    x * (Polynomial.derivative
        (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j)).eval x =
      x ^ p * ((p : K) * Q.eval x⁻¹ - x⁻¹ * (Polynomial.derivative Q).eval x⁻¹) := by
  have hXD : (Polynomial.X * Polynomial.derivative Q).natDegree ≤ p := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [t5brefl_XD_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have e := congrArg (Polynomial.eval x) (t5brefl_deriv p Q)
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, t5brefl_eval p Q hQ x hx,
    t5brefl_eval p _ hXD x hx, Polynomial.eval_mul, Polynomial.eval_X] at e
  rw [e]
  ring

theorem t5b_refl {K : Type*} [Field K] [CharZero K] (p : ℕ) (a b c : K) (A B : Polynomial K)
    (hA : A.natDegree ≤ p) (hB : B.natDegree ≤ p)
    (h : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
        (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X) =
      Polynomial.C c * A * B * (A ^ 2 + Polynomial.C a * A * B + Polynomial.C b * B ^ 2))
    (At Bt : Polynomial K)
    (hAt : At = ∑ j ∈ range (p + 1), Polynomial.C (A.coeff (p - j)) * Polynomial.X ^ j)
    (hBt : Bt = ∑ j ∈ range (p + 1), Polynomial.C (B.coeff (p - j)) * Polynomial.X ^ j) :
    Polynomial.X * (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) *
        (Polynomial.derivative At * Bt - At * Polynomial.derivative Bt) ^ 2 =
      Polynomial.C c * At * Bt * (At ^ 2 + Polynomial.C a * At * Bt + Polynomial.C b * Bt ^ 2) := by
  have : Infinite K := CharZero.infinite K
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : Set.Infinite ({0}ᶜ : Set K) := (Set.finite_singleton (0 : K)).infinite_compl
  refine hinf.mono (fun x hx => ?_)
  have hx0 : x ≠ 0 := hx
  show _ = _
  have eA := t5brefl_eval p A hA x hx0
  have eB := t5brefl_eval p B hB x hx0
  have dA := t5brefl_deval p A hA x hx0
  have dB := t5brefl_deval p B hB x hx0
  rw [← hAt] at eA dA
  rw [← hBt] at eB dB
  have hh := congrArg (Polynomial.eval x⁻¹) h
  have hxy : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hh ⊢
  generalize x⁻¹ = y at eA eB dA dB hh hxy
  generalize x ^ p = P at eA eB dA dB
  generalize (Polynomial.derivative At).eval x = u at dA ⊢
  generalize (Polynomial.derivative Bt).eval x = v at dB ⊢
  generalize At.eval x = Ax at eA ⊢
  generalize Bt.eval x = Bx at eB ⊢
  generalize A.eval y = α at eA dA hh
  generalize B.eval y = β at eB dB hh
  generalize (Polynomial.derivative A).eval y = α' at dA hh
  generalize (Polynomial.derivative B).eval y = β' at dB hh
  subst eA eB
  have hD : u * (P * β) - P * α * v = -(P ^ 2 * y ^ 2 * (α' * β - α * β')) := by
    apply mul_left_cancel₀ hx0
    linear_combination (P * β) * dA - (P * α) * dB + P ^ 2 * y * (α' * β - α * β') * hxy
  rw [hD]
  linear_combination P ^ 4 * hh + P ^ 4 * (α' * β - α * β') ^ 2 *
    (y ^ 3 + a * y ^ 2 * (x * y + 1) + b * y * (x ^ 2 * y ^ 2 + x * y + 1)) * hxy


/-! ===== PB_sumbound.lean ===== -/



theorem t5b_sumbound (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (μ t : ℕ → ℚ_[p]) (ht0 : t 0 = 0) (ht : ∀ k, 2 ≤ k → k ≤ p → ‖t k‖ ≤ (p : ℝ)⁻¹ ^ k)
    (hμ1 : μ 1 = 1) (hμlow : ∀ k, k ≤ m → ‖μ k‖ ≤ 1)
    (hμmid : ∀ k, k < p → ‖(p : ℚ_[p]) * μ k‖ ≤ 1) (hμp : ‖(p : ℚ_[p]) ^ 2 * μ p‖ ≤ 1) :
    ‖∑ k ∈ range (p + 1), μ k * t k - t 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have e : p + 1 = (p - 1) + 1 + 1 := by omega
  rw [e, Finset.sum_range_succ', Finset.sum_range_succ', ht0, mul_zero, add_zero, zero_add, hμ1,
    one_mul, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [norm_mul]
  have htk := ht (i + 1 + 1) (by omega) (by omega)
  rcases le_or_gt (i + 1 + 1) m with h | h
  · calc ‖μ (i + 1 + 1)‖ * ‖t (i + 1 + 1)‖ ≤ 1 * (p : ℝ)⁻¹ ^ 2 :=
          mul_le_mul (hμlow _ h) (htk.trans (pow_le_pow_of_le_one hp0 hp1 (by omega)))
            (norm_nonneg _) zero_le_one
      _ = (p : ℝ)⁻¹ ^ 2 := one_mul _
  · rcases lt_or_eq_of_le (show i + 1 + 1 ≤ p by omega) with h' | h'
    · have hm' := hμmid _ h'
      rw [norm_mul, hpn] at hm'
      have h3 : ‖t (i + 1 + 1)‖ ≤ (p : ℝ)⁻¹ ^ 3 :=
        htk.trans (pow_le_pow_of_le_one hp0 hp1 (by omega))
      calc ‖μ (i + 1 + 1)‖ * ‖t (i + 1 + 1)‖ ≤ ‖μ (i + 1 + 1)‖ * (p : ℝ)⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = ((p : ℝ)⁻¹ * ‖μ (i + 1 + 1)‖) * (p : ℝ)⁻¹ ^ 2 := by ring
        _ ≤ 1 * (p : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hm' (by positivity)
        _ = (p : ℝ)⁻¹ ^ 2 := one_mul _
    · rw [h']
      rw [h'] at htk
      have hm' := hμp
      rw [norm_mul, norm_pow, hpn] at hm'
      have h4 : ‖t p‖ ≤ (p : ℝ)⁻¹ ^ 4 := htk.trans (pow_le_pow_of_le_one hp0 hp1 (by omega))
      calc ‖μ p‖ * ‖t p‖ ≤ ‖μ p‖ * (p : ℝ)⁻¹ ^ 4 := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ = ((p : ℝ)⁻¹ ^ 2 * ‖μ p‖) * (p : ℝ)⁻¹ ^ 2 := by ring
        _ ≤ 1 * (p : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hm' (by positivity)
        _ = (p : ℝ)⁻¹ ^ 2 := one_mul _


/-! ===== PB_theta.lean ===== -/


lemma t5btheta_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem t5b_theta (p : ℕ) [Fact p.Prime] (c : ℕ → ℚ_[p]) (b κ : ℚ_[p]) (hc0 : c 0 = 0)
    (hcp : ‖c p‖ = 1) (hci : ∀ i, 0 < i → i < p → ‖c i‖ ≤ (p : ℝ)⁻¹) (hb : ‖b‖ ≤ 1)
    (hb0 : b ≠ 0) (hκ : ‖κ‖ = 1) (At Bt V : Polynomial ℚ_[p])
    (hBt : Bt = ∑ j ∈ range (p + 1), Polynomial.C (c j * b ^ j / κ) * Polynomial.X ^ j)
    (hV : Polynomial.X ^ (p + 1) ∣ At * V - 1) (hV0 : V.coeff 0 = (c p)⁻¹)
    (hVj : ∀ j, 1 ≤ j → ‖V.coeff j‖ ≤ (p : ℝ)⁻¹) :
    (Bt * V).coeff 0 = 0 ∧ (∀ i, 0 < i → i < p → ‖(Bt * V).coeff i‖ ≤ (p : ℝ)⁻¹) ∧
      ‖(Bt * V).coeff p - b ^ p / κ‖ ≤ (p : ℝ)⁻¹ ^ 2 ∧ ¬ Polynomial.X ^ (p + 1) ∣ Bt * V := by
  have hp1 : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hcp0 : c p ≠ 0 := by
    intro h; rw [h, norm_zero] at hcp; exact zero_ne_one hcp
  have hκ0 : κ ≠ 0 := by
    intro h; rw [h, norm_zero] at hκ; exact zero_ne_one hκ
  have hBc : ∀ j, Bt.coeff j = if j < p + 1 then c j * b ^ j / κ else 0 := by
    intro j; rw [hBt, t5btheta_sumX_coeff]
  have hB0 : Bt.coeff 0 = 0 := by rw [hBc, if_pos (by omega), hc0, zero_mul, zero_div]
  have hBp : Bt.coeff p = c p * b ^ p / κ := by rw [hBc, if_pos (by omega)]
  have hBi : ∀ i, 0 < i → i < p → ‖Bt.coeff i‖ ≤ (p : ℝ)⁻¹ := by
    intro i h1 h2
    rw [hBc, if_pos (by omega), norm_div, hκ, div_one, norm_mul, norm_pow]
    exact (mul_le_mul (hci i h1 h2) (pow_le_one₀ (norm_nonneg _) hb) (by positivity) hp0).trans
      (by rw [mul_one])
  have hVle : ∀ j, ‖V.coeff j‖ ≤ 1 := by
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, hV0, norm_inv, hcp, inv_one]
    · exact (hVj j h).trans hp1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero, hB0, zero_mul]
  · intro i h1 h2
    rw [Polynomial.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp0 (fun x hx => ?_)
    have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · rw [h, hB0, norm_zero, zero_mul]; exact hp0
    · exact (mul_le_mul (hBi x.1 h (by omega)) (hVle _) (norm_nonneg _) hp0).trans
        (by rw [mul_one])
  · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, hBp, hV0]
    have e : c p * b ^ p / κ * (c p)⁻¹ = b ^ p / κ := by field_simp
    rw [e, add_sub_cancel_right]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, hB0, norm_zero, zero_mul]; positivity
    · rw [pow_two]
      exact mul_le_mul (hBi k h hk) (hVj (p - k) (by omega)) (norm_nonneg _) hp0
  · intro hdiv
    have h1 : Polynomial.X ^ (p + 1) ∣ Bt := by
      have e : Bt = Bt * V * At - Bt * (At * V - 1) := by ring
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_right hdiv _) (Dvd.dvd.mul_left hV _)
    have h2 := (Polynomial.X_pow_dvd_iff.mp h1) p (by omega)
    rw [hBp] at h2
    exact div_ne_zero (mul_ne_zero hcp0 (pow_ne_zero p hb0)) hκ0 h2


/-! ===== PB_uniq.lean ===== -/



lemma t5buniq_split {K : Type*} [Field K] (n : ℕ) (Θ : Polynomial K) (hΘ0 : Θ.coeff 0 = 0)
    (hne : ¬ Polynomial.X ^ (n + 1) ∣ Θ) :
    ∃ s : ℕ, ∃ T : Polynomial K, s + 1 ≤ n ∧ Θ = Polynomial.X ^ (s + 1) * T ∧
      T.coeff 0 ≠ 0 ∧ T.coeff 0 = Θ.coeff (s + 1) := by
  rw [Polynomial.X_pow_dvd_iff] at hne
  push Not at hne
  obtain ⟨d, hd, hdne⟩ := hne
  have hex : ∃ r, Θ.coeff r ≠ 0 := ⟨d, hdne⟩
  classical
  set r := Nat.find hex with hr
  have hrne : Θ.coeff r ≠ 0 := Nat.find_spec hex
  have hrd : r ≤ d := Nat.find_min' hex hdne
  have hlt : ∀ i < r, Θ.coeff i = 0 := by
    intro i hi
    by_contra hc
    exact Nat.find_min hex hi hc
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hrne
    exact hrne hΘ0
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hdvd : Polynomial.X ^ r ∣ Θ := (Polynomial.X_pow_dvd_iff).2 hlt
  obtain ⟨T, hT⟩ := hdvd
  have hT0 : T.coeff 0 = Θ.coeff r := by
    rw [hT, ← Polynomial.coeff_X_pow_mul T r 0, zero_add]
  refine ⟨s, T, by omega, ?_, ?_, ?_⟩
  · rw [hT, hs]
  · rw [hT0]; exact hrne
  · rw [hT0, hs]

lemma t5buniq_deriv {K : Type*} [Field K] (s : ℕ) (T : Polynomial K) :
    Polynomial.derivative (Polynomial.X ^ (s + 1) * T) =
      Polynomial.X ^ s * (Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T) := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
  ring

lemma t5buniq_coeff {K : Type*} [Field K] (k : ℕ) (A : Polynomial K) :
    (Polynomial.X ^ k * A).coeff k = A.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_X_pow_mul A k 0, zero_add]

theorem t5b_uniq {K : Type*} [Field K] [CharZero K] (n : ℕ) (F P Q : Polynomial K)
    (hF : F.coeff 0 = 1) (hP0 : P.coeff 0 = 0) (hP1 : P.coeff 1 = 1) (hQ0 : Q.coeff 0 = 0)
    (hQ1 : Q.coeff 1 = 1)
    (hP : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P)
    (hQ : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) :
    Polynomial.X ^ (n + 1) ∣ P - Q := by
  by_contra hne
  have hD0 : (P - Q).coeff 0 = 0 := by rw [Polynomial.coeff_sub, hP0, hQ0, sub_self]
  obtain ⟨s, T, hsn, hT, hT0, -⟩ := t5buniq_split n (P - Q) hD0 hne
  have hF' : F.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hF]
  have hT' : T.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hT0
  have hP' : (Polynomial.derivative P).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hP1]; simp
  have hQ' : (Polynomial.derivative Q).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hQ1]; simp
  set U := Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T with hU
  have hd : Polynomial.derivative P - Polynomial.derivative Q = Polynomial.X ^ s * U := by
    rw [← Polynomial.derivative_sub, hT, t5buniq_deriv]
  have hsub := dvd_sub hP hQ
  have hc0 := (Polynomial.X_pow_dvd_iff.1 hsub) (s + 1) (by omega)
  have hsplit : Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P -
      (Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) =
      Polynomial.X ^ (s + 1) *
        (F * U * (Polynomial.derivative P + Polynomial.derivative Q) - T) := by
    have e1 : Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P -
        (Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) =
        Polynomial.X * F * (Polynomial.derivative P - Polynomial.derivative Q) *
          (Polynomial.derivative P + Polynomial.derivative Q) - (P - Q) := by ring
    rw [e1, hd, hT]; ring
  rw [hsplit, t5buniq_coeff] at hc0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, hF', hU, hP', hQ', zero_mul, add_zero, one_mul] at hc0
  have h2 : ((2 * s + 1 : ℕ) : K) * T.eval 0 = 0 := by
    push_cast; linear_combination hc0
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (2 * s)))
  · exact hT' h3


/-! ===== glue from stubsB ===== -/


/-! Block B of part 1 (blockB.md): the local lemma replacing Coster - van Hamme.
Everything is formulated with polynomials; a congruence modulo s^(n+1) between power series is
`X ^ (n + 1) ∣ P - Q` for polynomial representatives P, Q (no `PowerSeries.subst` needed:
the composition M(Theta) is `M.comp Θ`, and the chain rule is `Polynomial.derivative_comp`).
Congruences modulo p^k are norm bounds in Q_p. The base polynomial is F = 1 + 4X + bX^2. -/

/-! ## Small helpers (proved) -/

lemma t5b_add2 {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖x + y‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma t5b_sub2 {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖x - y‖ ≤ B := by
  rw [sub_eq_add_neg]; exact t5b_add2 hx (by rwa [norm_neg])

/-- Composition preserves congruences modulo X^n when the inner polynomial has no constant term. -/
lemma t5b_comp_dvd {R : Type*} [CommRing R] {P Θ : Polynomial R} {n : ℕ}
    (hP : Polynomial.X ^ n ∣ P) (hΘ : Polynomial.X ∣ Θ) : Polynomial.X ^ n ∣ P.comp Θ := by
  obtain ⟨Q, rfl⟩ := hP
  rw [Polynomial.mul_comp, Polynomial.X_pow_comp]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hΘ n) _

/-- Coefficients of an explicit truncated polynomial. -/
lemma t5b_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

/-- Ultrametric bound for coefficients of a product (useful in several pieces). -/
lemma t5b_coeff_mul_le {p : ℕ} [Fact p.Prime] (P Q : Polynomial ℚ_[p]) (α β : ℝ)
    (hP : ∀ i, ‖P.coeff i‖ ≤ α) (hQ : ∀ i, ‖Q.coeff i‖ ≤ β) (i : ℕ) :
    ‖(P * Q).coeff i‖ ≤ α * β := by
  rw [Polynomial.coeff_mul]
  have hα : 0 ≤ α := (norm_nonneg _).trans (hP 0)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hα ((norm_nonneg _).trans (hQ 0))) ?_
  intro x _
  rw [norm_mul]
  exact mul_le_mul (hP _) (hQ _) (norm_nonneg _) hα

/-! ## Pieces -/

















/-! ## Glue: Satz B1 (polynomial form) -/

/-- Satz B1: if Theta (a polynomial representative of the power series modulo s^(p+1)) satisfies
the Theta-equation mod X^(p+1), theta_0 = 0, p | theta_i (0 < i < p) and Theta ≠ 0 mod X^(p+1),
then gamma_m^2 = theta_p * pibar^2 mod p^2. -/
theorem t5b_B1 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (b π πb : ℚ_[p]) (hππ : π * πb = p) (hπb : ‖πb‖ = 1) (hb : ‖b‖ ≤ 1)
    (Θ : Polynomial ℚ_[p]) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → ‖Θ.coeff i‖ ≤ (p : ℝ)⁻¹) (hne : ¬ Polynomial.X ^ (p + 1) ∣ Θ)
    (hD : Polynomial.X ^ (p + 1) ∣
      Polynomial.X * (1 + Polynomial.C 4 * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) *
          (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C (π ^ 2) * Θ * (1 + Polynomial.C 4 * Θ + Polynomial.C b * Θ ^ 2)) :
    ‖(∑ n ∈ range (m + 1), (-1 : ℚ_[p]) ^ n * (((2 * n).choose n : ℕ) : ℚ_[p]) *
          ((n.choose (m - n) : ℕ) : ℚ_[p]) * (b / 4) ^ (m - n)) ^ 2 - Θ.coeff p * πb ^ 2‖ ≤
      (p : ℝ)⁻¹ ^ 2 := by
  have hp1 : 1 ≤ p := by omega
  -- gamma_j
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℚ_[p], g = fun j => ∑ n ∈ range (j + 1), (-1 : ℚ_[p]) ^ n *
      (((2 * n).choose n : ℕ) : ℚ_[p]) * ((n.choose (j - n) : ℕ) : ℚ_[p]) * (b / 4) ^ (j - n) :=
    ⟨_, rfl⟩
  have hgm : (∑ n ∈ range (m + 1), (-1 : ℚ_[p]) ^ n * (((2 * n).choose n : ℕ) : ℚ_[p]) *
      ((n.choose (m - n) : ℕ) : ℚ_[p]) * (b / 4) ^ (m - n)) = g m := by rw [hg]
  rw [hgm]
  have hg0 : g 0 = 1 := by rw [hg]; simp
  have hgi : ∀ j, ‖g j‖ ≤ 1 := by intro j; rw [hg]; exact t5b_gint p hp5 b hb j
  -- G^2 F = 1 mod X^(p+1)
  obtain ⟨F, hF⟩ : ∃ F : Polynomial ℚ_[p],
      F = 1 + Polynomial.C 4 * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 := ⟨_, rfl⟩
  rw [← hF] at hD
  obtain ⟨Cs, hCs⟩ : ∃ Cs : Polynomial ℚ_[p], Cs = ∑ n ∈ range (p + 1),
      Polynomial.C ((-1 / 4 : ℚ_[p]) ^ n * (((2 * n).choose n : ℕ) : ℚ_[p])) * Polynomial.X ^ n :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Polynomial ℚ_[p],
      y = Polynomial.C 4 * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 := ⟨_, rfl⟩
  have hXy : Polynomial.X ∣ y := ⟨Polynomial.C 4 + Polynomial.C b * Polynomial.X, by rw [hy]; ring⟩
  have h1 : Polynomial.X ^ (p + 1) ∣ (Cs.comp y) ^ 2 * F - 1 := by
    have := t5b_comp_dvd (t5b_binom p Cs hCs) hXy
    have e : (Cs ^ 2 * (1 + Polynomial.X) - 1).comp y = (Cs.comp y) ^ 2 * F - 1 := by
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
      rw [hF, hy]; ring
    rwa [e] at this
  obtain ⟨G, hG⟩ : ∃ G : Polynomial ℚ_[p],
      G = ∑ j ∈ range (p + 1), Polynomial.C (g j) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hGc : Polynomial.X ^ (p + 1) ∣ G - Cs.comp y := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, hG, t5b_sumX_coeff, if_pos hd, hy,
      t5b_gcoeff p b Cs hCs d (by omega)]
    simp [hg]
  have hGF : Polynomial.X ^ (p + 1) ∣ G ^ 2 * F - 1 := by
    have e : G ^ 2 * F - 1 = ((Cs.comp y) ^ 2 * F - 1) + (G - Cs.comp y) * ((G + Cs.comp y) * F) := by
      ring
    rw [e]
    exact dvd_add h1 (Dvd.dvd.mul_right hGc _)
  -- M = X Lambda^2 and Lemma 1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Polynomial ℚ_[p], Λ = ∑ j ∈ range (p + 1),
      Polynomial.C (g j / (2 * (j : ℚ_[p]) + 1)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Polynomial ℚ_[p], M = Polynomial.X * Λ ^ 2 := ⟨_, rfl⟩
  have hL1 : Polynomial.X ^ (p + 1) ∣ Polynomial.X * F * (Polynomial.derivative M) ^ 2 - M := by
    have := t5b_lem1 p g F Λ G hΛ hG hGF
    rw [← hM] at this
    exact (pow_dvd_pow Polynomial.X (by omega : p + 1 ≤ p + 2)).trans this
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ℚ_[p], μ = fun k => ∑ j ∈ range k, g j * g (k - 1 - j) /
      ((2 * (j : ℚ_[p]) + 1) * (2 * ((k - 1 - j : ℕ) : ℚ_[p]) + 1)) := ⟨_, rfl⟩
  have hMc : ∀ k, k ≤ p + 1 → M.coeff k = μ k := by
    intro k hk; rw [hM, hμ]; exact t5b_Mcoeff p g Λ hΛ k hk
  obtain ⟨hmu1, hmu2, hmu3, hmu4⟩ := t5b_mu p hp5 m hm g hgi
  have hM0 : M.coeff 0 = 0 := by rw [hMc 0 (by omega), hμ]; simp
  have hM1 : M.coeff 1 = 1 := by rw [hMc 1 (by omega), hμ]; simp [hg0]
  -- theta_1 = pi^2
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hπ0 : π ≠ 0 := by
    rintro rfl; rw [zero_mul] at hππ; exact hpne hππ.symm
  have hπ20 : π ^ 2 ≠ 0 := pow_ne_zero 2 hπ0
  have hF0 : F.coeff 0 = 1 := by rw [hF]; simp
  obtain ⟨H, hH⟩ : ∃ H : Polynomial ℚ_[p],
      H = 1 + Polynomial.C 4 * Θ + Polynomial.C b * Θ ^ 2 := ⟨_, rfl⟩
  rw [← hH] at hD
  have hXΘ : Polynomial.X ∣ Θ := Polynomial.X_dvd_iff.mpr hΘ0
  have hH0 : H.coeff 0 = 1 := by
    rw [hH]; simp [pow_two, Polynomial.mul_coeff_zero, hΘ0]
  have hθ1 : Θ.coeff 1 = π ^ 2 := t5b_low p (π ^ 2) hπ20 F H Θ hF0 hH0 hΘ0 hne hD
  -- Lemma 1 at Theta, chain rule, uniqueness
  have hL1c : Polynomial.X ^ (p + 1) ∣
      Θ * H * ((Polynomial.derivative M).comp Θ) ^ 2 - M.comp Θ := by
    have := t5b_comp_dvd hL1 hXΘ
    have e : (Polynomial.X * F * (Polynomial.derivative M) ^ 2 - M).comp Θ =
        Θ * H * ((Polynomial.derivative M).comp Θ) ^ 2 - M.comp Θ := by
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      rw [hF, hH]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
    rwa [e] at this
  obtain ⟨Kp, hK⟩ : ∃ Kp : Polynomial ℚ_[p], Kp = Polynomial.C ((π ^ 2)⁻¹) * M.comp Θ := ⟨_, rfl⟩
  have hcc : Polynomial.C ((π ^ 2)⁻¹) * Polynomial.C (π ^ 2) = (1 : Polynomial ℚ_[p]) := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hπ20, Polynomial.C_1]
  have hKD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * F * (Polynomial.derivative Kp) ^ 2 - Kp := by
    obtain ⟨R1, hR1⟩ := hD
    obtain ⟨R2, hR2⟩ := hL1c
    refine ⟨Polynomial.C ((π ^ 2)⁻¹) * R2 +
      Polynomial.C ((π ^ 2)⁻¹) ^ 2 * ((Polynomial.derivative M).comp Θ) ^ 2 * R1, ?_⟩
    rw [hK, Polynomial.derivative_C_mul, Polynomial.derivative_comp]
    linear_combination Polynomial.C ((π ^ 2)⁻¹) ^ 2 * ((Polynomial.derivative M).comp Θ) ^ 2 * hR1 +
      Polynomial.C ((π ^ 2)⁻¹) * hR2 +
      Polynomial.C ((π ^ 2)⁻¹) * Θ * H * ((Polynomial.derivative M).comp Θ) ^ 2 * hcc
  have hK0 : Kp.coeff 0 = 0 := by
    rw [hK, Polynomial.coeff_C_mul, t5b_compcoeff M Θ hΘ0 0]; simp [hM0]
  have hK1 : Kp.coeff 1 = 1 := by
    rw [hK, Polynomial.coeff_C_mul, t5b_compcoeff M Θ hΘ0 1, Finset.sum_range_succ,
      Finset.sum_range_one, hM0, hM1, pow_one, hθ1, zero_mul, zero_add, one_mul]
    exact inv_mul_cancel₀ hπ20
  have huniq := t5b_uniq p F Kp M hF0 hK0 hK1 hM0 hM1 hKD hL1
  have hcompp : (M.comp Θ).coeff p = π ^ 2 * μ p := by
    have h2 := (Polynomial.X_pow_dvd_iff.mp huniq) p (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero, hK, Polynomial.coeff_C_mul, hMc p (by omega)] at h2
    rw [← h2, ← mul_assoc, mul_inv_cancel₀ hπ20, one_mul]
  -- coefficient p of M(Theta)
  have hsum := t5b_sumbound p hp5 m hm M.coeff (fun k => (Θ ^ k).coeff p)
    (by simp only [pow_zero, Polynomial.coeff_one]; rw [if_neg (by omega)])
    (fun k hk2 _ => t5b_powcoeff p Θ hΘ0 hΘi k hk2) hM1
    (fun k hk => by rw [hMc k (by omega), hμ]; exact hmu1 k hk)
    (fun k hk => by rw [hMc k (by omega), hμ]; exact hmu2 k hk)
    (by rw [hMc p (by omega), hμ]; exact hmu4)
  simp only [pow_one] at hsum
  rw [← t5b_compcoeff M Θ hΘ0 p, hcompp] at hsum
  -- arithmetic
  have hπn : ‖π‖ = (p : ℝ)⁻¹ := by
    have := congrArg norm hππ
    rwa [norm_mul, hπb, mul_one, Padic.norm_p] at this
  have hπb0 : πb ≠ 0 := by
    intro h; rw [h, norm_zero] at hπb; exact zero_ne_one hπb
  have hmu3' : ‖μ p - g m ^ 2 / (p : ℚ_[p]) ^ 2‖ ≤ 1 := by rw [hμ]; exact hmu3
  have key : π ^ 2 * μ p - g m ^ 2 / πb ^ 2 = π ^ 2 * (μ p - g m ^ 2 / (p : ℚ_[p]) ^ 2) := by
    rw [← hππ]; field_simp
  have h2 : ‖π ^ 2 * μ p - g m ^ 2 / πb ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    rw [key, norm_mul, norm_pow, hπn]
    exact mul_le_of_le_one_right (by positivity) hmu3'
  have h3 : ‖Θ.coeff p - g m ^ 2 / πb ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    have e : Θ.coeff p - g m ^ 2 / πb ^ 2 =
        -(π ^ 2 * μ p - Θ.coeff p) + (π ^ 2 * μ p - g m ^ 2 / πb ^ 2) := by ring
    rw [e]; exact t5b_add2 (by rwa [norm_neg]) h2
  have e : g m ^ 2 - Θ.coeff p * πb ^ 2 = -(πb ^ 2 * (Θ.coeff p - g m ^ 2 / πb ^ 2)) := by
    field_simp; ring
  rw [e, norm_neg, norm_mul, norm_pow, hπb, one_pow, one_mul]
  exact h3

/-! ## Glue: Satz B2 -/

/-- Satz B2 (blockB.md section 3) with a = 4. Compared with INTERFACE.md the hypothesis
`hb0 : b ≠ 0` is added (for b = 0 all other hypotheses hold with B = 0, but the conclusion fails). -/
theorem t5_B2 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (b π πb κ : ℤ_[p]) (hππ : π * πb = p) (hπb : IsUnit πb) (hκ : IsUnit κ) (hb0 : b ≠ 0)
    (A B : Polynomial ℤ_[p]) (hAdeg : A.natDegree ≤ p) (hA0 : A.coeff 0 = 0)
    (hAp : IsUnit (A.coeff p)) (hAi : ∀ i, 0 < i → i < p → (p : ℤ_[p]) ∣ A.coeff i)
    (hB : Polynomial.C κ * B = ∑ i ∈ range (p + 1),
        Polynomial.C (A.coeff i * b ^ i) * Polynomial.X ^ (p - i))
    (hDGL : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X) =
        Polynomial.C (π ^ 2) * A * B * (A ^ 2 + Polynomial.C 4 * A * B + Polynomial.C b * B ^ 2)) :
    ‖(κ : ℚ_[p]) * (∑ n ∈ range (m + 1), (-1 : ℚ_[p]) ^ n * (((2 * n).choose n : ℕ) : ℚ_[p]) *
          ((n.choose (m - n) : ℕ) : ℚ_[p]) * ((b : ℚ_[p]) / 4) ^ (m - n)) ^ 2 -
        (b : ℚ_[p]) ^ p * (πb : ℚ_[p]) ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  -- pass to Q_p
  obtain ⟨Aq, hAq⟩ : ∃ Aq : Polynomial ℚ_[p], Aq = A.map (PadicInt.Coe.ringHom (p := p)) :=
    ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ Bq : Polynomial ℚ_[p], Bq = B.map (PadicInt.Coe.ringHom (p := p)) :=
    ⟨_, rfl⟩
  have hφ : ∀ x : ℤ_[p], PadicInt.Coe.ringHom (p := p) x = (x : ℚ_[p]) := fun x => rfl
  have hAqc : ∀ i, Aq.coeff i = (A.coeff i : ℚ_[p]) := by
    intro i; rw [hAq, Polynomial.coeff_map]; rfl
  have hκ1 : ‖(κ : ℚ_[p])‖ = 1 := by
    rw [PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.isUnit_iff.mp hκ
  have hκ0 : (κ : ℚ_[p]) ≠ 0 := by
    intro h; rw [h, norm_zero] at hκ1; exact zero_ne_one hκ1
  have hπb1 : ‖(πb : ℚ_[p])‖ = 1 := by
    rw [PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.isUnit_iff.mp hπb
  have hbq : ‖(b : ℚ_[p])‖ ≤ 1 := by
    rw [PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.norm_le_one b
  have hbq0 : (b : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hb0
  have hππq : (π : ℚ_[p]) * (πb : ℚ_[p]) = (p : ℚ_[p]) := by
    rw [← PadicInt.coe_mul, hππ, PadicInt.coe_natCast]
  have hBq' : Polynomial.C (κ : ℚ_[p]) * Bq = ∑ i ∈ range (p + 1),
      Polynomial.C (Aq.coeff i * (b : ℚ_[p]) ^ i) * Polynomial.X ^ (p - i) := by
    have := congrArg (Polynomial.map (PadicInt.Coe.ringHom (p := p))) hB
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_pow,
      Polynomial.map_X] at this
    simp only [hφ, PadicInt.coe_mul, PadicInt.coe_pow, ← hBq] at this
    rw [this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hAqc]
  have hDq : (Polynomial.derivative Aq * Bq - Aq * Polynomial.derivative Bq) ^ 2 *
        (Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X ^ 2 +
          Polynomial.C (b : ℚ_[p]) * Polynomial.X) =
      Polynomial.C ((π : ℚ_[p]) ^ 2) * Aq * Bq *
        (Aq ^ 2 + Polynomial.C 4 * Aq * Bq + Polynomial.C (b : ℚ_[p]) * Bq ^ 2) := by
    have h4 : PadicInt.Coe.ringHom (p := p) 4 = 4 := map_ofNat _ 4
    have := congrArg (Polynomial.map (PadicInt.Coe.ringHom (p := p))) hDGL
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, ← Polynomial.derivative_map] at this
    simp only [h4] at this
    simp only [hφ, PadicInt.coe_pow, ← hAq, ← hBq] at this
    exact this
  have hAqdeg : Aq.natDegree ≤ p := by rw [hAq]; exact Polynomial.natDegree_map_le.trans hAdeg
  obtain ⟨hBqdeg, hBqc⟩ := t5b_Bcoeff p (κ : ℚ_[p]) (b : ℚ_[p]) hκ0 Aq Bq hBq'
  -- reflection
  obtain ⟨At, hAt⟩ : ∃ At : Polynomial ℚ_[p],
      At = ∑ j ∈ range (p + 1), Polynomial.C (Aq.coeff (p - j)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ Bt : Polynomial ℚ_[p], Bt = ∑ j ∈ range (p + 1),
      Polynomial.C (Aq.coeff j * (b : ℚ_[p]) ^ j / (κ : ℚ_[p])) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hBt' : Bt = ∑ j ∈ range (p + 1), Polynomial.C (Bq.coeff (p - j)) * Polynomial.X ^ j := by
    rw [hBt]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hBqc j (by rw [Finset.mem_range] at hj; omega)]
  have hrefl := t5b_refl p 4 (b : ℚ_[p]) ((π : ℚ_[p]) ^ 2) Aq Bq hAqdeg hBqdeg hDq At Bt hAt hBt'
  -- coefficient conditions
  have hc0 : Aq.coeff 0 = 0 := by rw [hAqc, hA0]; rfl
  have hcp : ‖Aq.coeff p‖ = 1 := by
    rw [hAqc, PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.isUnit_iff.mp hAp
  have hci : ∀ i, 0 < i → i < p → ‖Aq.coeff i‖ ≤ (p : ℝ)⁻¹ := by
    intro i hi1 hi2
    obtain ⟨z, hz⟩ := hAi i hi1 hi2
    rw [hAqc, hz, PadicInt.coe_mul, norm_mul, PadicInt.coe_natCast, Padic.norm_p,
      PadicInt.padic_norm_e_of_padicInt]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one z)
  have hAt0c : At.coeff 0 = Aq.coeff p := by
    rw [hAt, t5b_sumX_coeff, if_pos (by omega), Nat.sub_zero]
  have hAt0 : ‖At.coeff 0‖ = 1 := by rw [hAt0c]; exact hcp
  have hAtj : ∀ j, 1 ≤ j → ‖At.coeff j‖ ≤ (p : ℝ)⁻¹ := by
    intro j hj
    rw [hAt, t5b_sumX_coeff]
    split_ifs with h
    · by_cases hjp : j < p
      · exact hci _ (by omega) (by omega)
      · rw [show p - j = 0 by omega, hc0, norm_zero]; positivity
    · rw [norm_zero]; positivity
  obtain ⟨V, hV, hV0, hVj⟩ := t5b_inv p At hAt0 hAtj p
  rw [hAt0c] at hV0
  obtain ⟨hθ0, hθi, hθp, hθne⟩ := t5b_theta p Aq.coeff (b : ℚ_[p]) (κ : ℚ_[p]) hc0 hcp hci hbq
    hbq0 hκ1 At Bt V hBt hV hV0 hVj
  have hAt0ne : At.coeff 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hAt0; exact zero_ne_one hAt0
  have hdiv : Polynomial.X ^ (p + 1) ∣ At * (Bt * V) - Bt := by
    have e : At * (Bt * V) - Bt = Bt * (At * V - 1) := by ring
    rw [e]; exact Dvd.dvd.mul_left hV Bt
  have hq := t5b_quot p 4 (b : ℚ_[p]) ((π : ℚ_[p]) ^ 2) At Bt (Bt * V) hAt0ne hdiv hrefl
  have hB1 := t5b_B1 p hp5 m hm (b : ℚ_[p]) (π : ℚ_[p]) (πb : ℚ_[p]) hππq hπb1 hbq (Bt * V)
    hθ0 hθi hθne hq
  -- conclusion
  have hk : (κ : ℚ_[p]) * ((b : ℚ_[p]) ^ p / (κ : ℚ_[p])) = (b : ℚ_[p]) ^ p :=
    mul_div_cancel₀ _ hκ0
  have e : (κ : ℚ_[p]) * (∑ n ∈ range (m + 1), (-1 : ℚ_[p]) ^ n *
        (((2 * n).choose n : ℕ) : ℚ_[p]) * ((n.choose (m - n) : ℕ) : ℚ_[p]) *
          ((b : ℚ_[p]) / 4) ^ (m - n)) ^ 2 - (b : ℚ_[p]) ^ p * (πb : ℚ_[p]) ^ 2 =
      (κ : ℚ_[p]) * ((∑ n ∈ range (m + 1), (-1 : ℚ_[p]) ^ n *
        (((2 * n).choose n : ℕ) : ℚ_[p]) * ((n.choose (m - n) : ℕ) : ℚ_[p]) *
          ((b : ℚ_[p]) / 4) ^ (m - n)) ^ 2 - (Bt * V).coeff p * (πb : ℚ_[p]) ^ 2) +
      (κ : ℚ_[p]) * (πb : ℚ_[p]) ^ 2 * ((Bt * V).coeff p - (b : ℚ_[p]) ^ p / (κ : ℚ_[p])) := by
    linear_combination (πb : ℚ_[p]) ^ 2 * hk
  rw [e]
  refine t5b_add2 ?_ ?_
  · rw [norm_mul, hκ1, one_mul]; exact hB1
  · rw [norm_mul, norm_mul, norm_pow, hκ1, hπb1, one_pow, one_mul, one_mul]; exact hθp

end blockB

section blockC
open Polynomial

/-! ===== PC_G1.lean ===== -/
section


open Polynomial

theorem t5cG1_dvd {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    RatFunc.num z * B = A * RatFunc.denom z :=
  (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hz

theorem t5cG1_le {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree ≤ max A.natDegree B.natDegree := by
  have h := t5cG1_dvd z A B hB hz
  have hc := RatFunc.isCoprime_num_denom z
  have hd : RatFunc.denom z ∣ B := by
    have : RatFunc.denom z ∣ RatFunc.num z * B := ⟨A, by rw [h]; ring⟩
    exact hc.symm.dvd_of_dvd_mul_left this
  have hdB : (RatFunc.denom z).natDegree ≤ B.natDegree := Polynomial.natDegree_le_of_dvd hd hB
  by_cases hA : A = 0
  · have : z = 0 := by rw [hz, hA]; simp
    subst this
    simp
  · have hn : RatFunc.num z ∣ A := by
      have : RatFunc.num z ∣ A * RatFunc.denom z := ⟨B, by rw [← h]⟩
      exact hc.dvd_of_dvd_mul_right this
    have := Polynomial.natDegree_le_of_dvd hn hA
    omega

theorem t5cG1_eq {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hAB : IsCoprime A B)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree = max A.natDegree B.natDegree := by
  apply le_antisymm (t5cG1_le z A B hB hz)
  have h := t5cG1_dvd z A B hB hz
  by_cases hA : A = 0
  · subst hA
    have hu : IsUnit B := isCoprime_zero_left.mp hAB
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp [this]
  · have hz0 : z ≠ 0 := by
      rw [hz]
      exact div_ne_zero ((RatFunc.algebraMap_ne_zero hA)) (RatFunc.algebraMap_ne_zero hB)
    have hn0 : RatFunc.num z ≠ 0 := RatFunc.num_ne_zero hz0
    have h1 : A ∣ RatFunc.num z := by
      have : A ∣ RatFunc.num z * B := ⟨RatFunc.denom z, h⟩
      exact hAB.dvd_of_dvd_mul_right this
    have h2 : B ∣ RatFunc.denom z := by
      have : B ∣ A * RatFunc.denom z := ⟨RatFunc.num z, by rw [← h]; ring⟩
      exact hAB.symm.dvd_of_dvd_mul_left this
    have := Polynomial.natDegree_le_of_dvd h1 hn0
    have := Polynomial.natDegree_le_of_dvd h2 (RatFunc.denom_ne_zero z)
    omega

theorem t5cG1_lin {K : Type*} [Field K] (a b : K) (P Q : K[X]) :
    (C a * P + C b * Q).natDegree ≤ max P.natDegree Q.natDegree := by
  have h1 := Polynomial.natDegree_C_mul_le a P
  have h2 := Polynomial.natDegree_C_mul_le b Q
  have h3 := Polynomial.natDegree_add_le (C a * P) (C b * Q)
  omega

theorem t5c_ht_coprime {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) =
      max A.natDegree B.natDegree := by
  exact t5cG1_eq _ A B hB hAB rfl

theorem t5c_ht_le {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) ≤
      max A.natDegree B.natDegree := by
  exact t5cG1_le _ A B hB rfl

theorem t5c_ht_const {K : Type*} [Field K] (z : RatFunc K) (hz : (max (RatFunc.num (z)).natDegree (RatFunc.denom (z)).natDegree) = 0) :
    ∃ c : K, z = algebraMap K (RatFunc K) c := by
  have hn : (RatFunc.num z).natDegree = 0 := by omega
  have hd : (RatFunc.denom z).natDegree = 0 := by omega
  have hd1 : RatFunc.denom z = 1 := Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom z) hd
  refine ⟨(RatFunc.num z).coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom z]
  rw [hd1, Polynomial.eq_C_of_natDegree_eq_zero hn, map_one, div_one,
    IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq, coeff_C_zero]

theorem t5c_ht_mobius {K : Type*} [Field K] (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0)
    (z : RatFunc K) (hz : algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ ≠ 0) :
    (max (RatFunc.num ((algebraMap K (RatFunc K) α * z + algebraMap K (RatFunc K) β) / (algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ))).natDegree (RatFunc.denom ((algebraMap K (RatFunc K) α * z + algebraMap K (RatFunc K) β) / (algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ))).natDegree) =
      (max (RatFunc.num (z)).natDegree (RatFunc.denom (z)).natDegree) := by
  have hC : ∀ c : K, algebraMap K[X] (RatFunc K) (C c) = algebraMap K (RatFunc K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
  set A := RatFunc.num z with hA
  set B := RatFunc.denom z with hB
  have hB0 : B ≠ 0 := RatFunc.denom_ne_zero z
  have hBm : algebraMap K[X] (RatFunc K) B ≠ 0 := RatFunc.algebraMap_ne_zero hB0
  have hzAB : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B :=
    (RatFunc.num_div_denom z).symm
  set A' := C α * A + C β * B with hA'
  set B' := C γ * A + C δ * B with hB'
  have hmB' : algebraMap K[X] (RatFunc K) B' =
      (algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ) * algebraMap K[X] (RatFunc K) B := by
    rw [hzAB, hB']
    simp only [map_add, map_mul, hC]
    field_simp
  have hmA' : algebraMap K[X] (RatFunc K) A' =
      (algebraMap K (RatFunc K) α * z + algebraMap K (RatFunc K) β) * algebraMap K[X] (RatFunc K) B := by
    rw [hzAB, hA']
    simp only [map_add, map_mul, hC]
    field_simp
  have hB'0 : B' ≠ 0 := by
    intro h0
    have : algebraMap K[X] (RatFunc K) B' = 0 := by rw [h0, map_zero]
    rw [hmB'] at this
    exact mul_ne_zero hz hBm this
  have hw : (algebraMap K (RatFunc K) α * z + algebraMap K (RatFunc K) β) /
      (algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ) =
      algebraMap K[X] (RatFunc K) A' / algebraMap K[X] (RatFunc K) B' := by
    rw [hmA', hmB', mul_div_mul_right _ _ hBm]
  have hcop : IsCoprime A' B' := by
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    rw [← hA, ← hB] at huv
    set e := α * δ - β * γ with he
    have hinv : C e⁻¹ * C e = 1 := by rw [← C_mul, inv_mul_cancel₀ hdet, C_1]
    refine ⟨(u * C δ - v * C γ) * C e⁻¹, (-(u * C β) + v * C α) * C e⁻¹, ?_⟩
    have hCe : C e = C α * C δ - C β * C γ := by rw [he]; simp [C_mul, C_sub]
    rw [hA', hB']
    linear_combination (C e⁻¹ * C e) * huv + hinv - (C e⁻¹ * (u * A + v * B)) * hCe
  rw [hw, t5cG1_eq _ A' B' hB'0 hcop rfl]
  apply le_antisymm
  · exact max_le (t5cG1_lin α β A B) (t5cG1_lin γ δ A B)
  · set e := α * δ - β * γ with he
    have hinv : C e⁻¹ * C e = 1 := by rw [← C_mul, inv_mul_cancel₀ hdet, C_1]
    have hCe : C e = C α * C δ - C β * C γ := by rw [he]; simp [C_mul, C_sub]
    have hAe : A = C (δ * e⁻¹) * A' + C (-β * e⁻¹) * B' := by
      rw [hA', hB']; simp only [C_mul, C_neg]
      linear_combination (-A) * hinv + (C e⁻¹ * A) * hCe
    have hBe : B = C (-γ * e⁻¹) * A' + C (α * e⁻¹) * B' := by
      rw [hA', hB']; simp only [C_mul, C_neg]
      linear_combination (-B) * hinv + (C e⁻¹ * B) * hCe
    have h1 := t5cG1_lin (δ * e⁻¹) (-β * e⁻¹) A' B'
    have h2 := t5cG1_lin (-γ * e⁻¹) (α * e⁻¹) A' B'
    rw [← hAe] at h1
    rw [← hBe] at h2
    exact max_le h1 h2

end

/-! ===== PC_G10.lean ===== -/
section


open Polynomial

theorem t5cG10_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem t5cG10_Xne {K : Type*} [Field K] : algebraMap K[X] (RatFunc K) X ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr X_ne_zero

theorem t5cG10_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2

theorem t5cG10_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩

theorem t5cG10_tr {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P P' : W.Point)
    {x y x' y' : L} (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some x y h) (e : P = P')
    (hx : x = x') (hy : y = y') : ∃ h', P' = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy e
  exact hP

theorem t5cG10_eqn {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (x g : RatFunc K) :
    W.Equation (F * x) (F ^ 2 * g) ↔
      F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only
  constructor
  · intro h
    have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
        algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))
  · intro h
    linear_combination F ^ 3 * h

theorem t5cG10_tweq {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  obtain ⟨h, -⟩ := hP
  exact (t5cG10_eqn a b F hF0 W hW x g).mp h.1

theorem t5cG10_twneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    ∃ h, -P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * (-g)) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine t5cG10_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring

theorem t5cG10_twunique {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (P : W.Point) (x g x' g' : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h)
    (hP' : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x') (F ^ 2 * g') h) :
    x = x' ∧ g = g' := by
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨h2, h⟩ := hP'
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h
  obtain ⟨e1, e2⟩ := h
  exact ⟨mul_left_cancel₀ hF0 e1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e2⟩

theorem t5cG10_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : ∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * x1) (F ^ 2 * g1) h)
    (hP2 : ∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * x2) (F ^ 2 * g2) h)
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    ∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * x3) (F ^ 2 * g3) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun e => hx (mul_left_cancel₀ hF0 e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    rw [div_eq_iff (sub_ne_zero.mpr hFx)]
    linear_combination F ^ 2 * hlam
  refine t5cG10_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring

theorem t5cG10_refl {K : Type*} [Field K] (b : K) (p : ℕ) (A : K[X]) (hA : A.natDegree ≤ p) :
    algebraMap K[X] (RatFunc K) (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)) =
      algebraMap K[X] (RatFunc K) X ^ p *
        Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) A := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hA), Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hX := t5cG10_Xne (K := K)
  have e : algebraMap K[X] (RatFunc K) X ^ p =
      algebraMap K[X] (RatFunc K) X ^ (p - i) * algebraMap K[X] (RatFunc K) X ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  rw [e, map_mul, map_pow, t5cG10_amC, Algebra.smul_def, map_mul, map_pow, div_pow]
  field_simp

theorem t5cG10_tauinj {K : Type*} [Field K] (τ : RatFunc K →ₐ[K] RatFunc K) :
    Function.Injective τ :=
  (τ : RatFunc K →+* RatFunc K).injective

theorem t5cG10_tauF {K : Type*} [Field K] (a b : K) (τ : RatFunc K →ₐ[K] RatFunc K)
    (hτ : ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) A) :
    τ (algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X)) =
      (-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) ^ 2 *
        algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) := by
  have hX := t5cG10_Xne (K := K)
  rw [hτ]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, t5cG10_amC]
  field_simp
  ring

theorem t5c_tau_exists {K : Type*} [Field K] (b : K) (hb : b ≠ 0) :
    ∃ τ : RatFunc K →ₐ[K] RatFunc K, ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) A := by
  have htr : Transcendental K (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c, hc⟩
    have hX := t5cG10_Xne (K := K)
    rw [div_eq_iff hX, ← RatFunc.algebraMap_eq_C, ← t5cG10_amC, ← t5cG10_amC, ← map_mul] at hc
    have h1 := congrArg (fun q : K[X] => q.coeff 1) (RatFunc.algebraMap_injective K hc)
    have h0 := congrArg (fun q : K[X] => q.coeff 0) (RatFunc.algebraMap_injective K hc)
    simp at h1 h0
    exact hb (by rw [h0])
  have hinj := transcendental_iff_injective.mp htr
  refine ⟨RatFunc.liftAlgHom _ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj), ?_⟩
  intro A
  have := RatFunc.liftAlgHom_apply_div
    (Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj) A 1
  simpa using this

theorem t5c_trans_T0 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P T0 : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) (hT0 : (∃ h, T0 = WeierstrassCurve.Affine.Point.some (F * (0)) (F ^ 2 * (0)) h))
    (hx : x ≠ 0) :
    (∃ h, P + T0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K (RatFunc K) b / x)) (F ^ 2 * (-(algebraMap K (RatFunc K) b * g) / x ^ 2)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG10_Fne a b
  have heq := t5cG10_tweq a b F hF0 W hW P x g hP
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨h2, rfl⟩ := hT0
  have hFx : F * x ≠ F * 0 := by
    rw [mul_zero]; exact mul_ne_zero hF0 hx
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g - F ^ 2 * 0) / (F * x - F * 0) = F * g / x := by
    field_simp
    ring
  have hX3 : F ^ 2 * g ^ 2 / x ^ 2 - algebraMap K (RatFunc K) a * F - F * x - F * 0 =
      F * (algebraMap K (RatFunc K) b / x) := by
    rw [mul_zero, sub_zero, eq_comm, ← sub_eq_zero]
    have hid : F * (algebraMap K (RatFunc K) b / x) -
        (F ^ 2 * g ^ 2 / x ^ 2 - algebraMap K (RatFunc K) a * F - F * x) =
        -(F / x ^ 2) * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
          algebraMap K (RatFunc K) b * x)) := by
      field_simp
      ring
    rw [hid, heq, sub_self, mul_zero]
  refine t5cG10_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      ← hX3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    have hX3' : (F * g / x) ^ 2 + 0 * (F * g / x) - algebraMap K (RatFunc K) a * F - F * x - F * 0 =
        F * (algebraMap K (RatFunc K) b / x) := by
      rw [← hX3]; ring
    rw [hX3']
    field_simp
    ring

theorem t5c_tau_poly {K : Type*} [Field K] (b : K) (hb : b ≠ 0) (τ : RatFunc K →ₐ[K] RatFunc K)
    (hτ : ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) A)
    (p : ℕ) (A B : K[X]) (hB : B ≠ 0) (hA : A.natDegree ≤ p) (hBd : B.natDegree ≤ p)
    (h : τ (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B)) * (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B)) =
      algebraMap K (RatFunc K) b) :
    (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)) * A =
        C b * (∑ i ∈ range (p + 1), C (B.coeff i * b ^ i) * X ^ (p - i)) * B := by
  apply RatFunc.algebraMap_injective K
  have hX := t5cG10_Xne (K := K)
  have hB0 : algebraMap K[X] (RatFunc K) B ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hB
  have hτB : τ (algebraMap K[X] (RatFunc K) B) ≠ 0 :=
    (map_ne_zero_iff _ (t5cG10_tauinj τ)).mpr hB0
  rw [map_div₀, hτ A] at h
  rw [hτ B] at hτB h
  rw [map_mul, map_mul, map_mul, t5cG10_refl b p A hA, t5cG10_refl b p B hBd, t5cG10_amC]
  field_simp at h
  linear_combination algebraMap K[X] (RatFunc K) X ^ p * h

theorem t5cG10_aevalX {K : Type*} [Field K] (A : K[X]) :
    Polynomial.aeval (algebraMap K[X] (RatFunc K) X) A = algebraMap K[X] (RatFunc K) A := by
  have h := aeval_algHom_apply (IsScalarTower.toAlgHom K K[X] (RatFunc K)) X A
  rw [aeval_X_left_apply] at h
  exact h

theorem t5cG10_invol {K : Type*} [Field K] (b : K) (hb : b ≠ 0) (τ : RatFunc K →ₐ[K] RatFunc K)
    (hτ : ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) A)
    (A : K[X]) : τ (τ (algebraMap K[X] (RatFunc K) A)) = algebraMap K[X] (RatFunc K) A := by
  have hX := t5cG10_Xne (K := K)
  have hbl : algebraMap K (RatFunc K) b ≠ 0 := (_root_.map_ne_zero _).mpr hb
  rw [hτ A, ← aeval_algHom_apply, map_div₀, AlgHom.commutes, hτ X, aeval_X,
    div_div_cancel₀ hbl, t5cG10_aevalX]

theorem t5cG10_tau_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (τ : RatFunc K →ₐ[K] RatFunc K)
    (hτ : ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) A)
    (P1 P2 P1' P2' : W.Point) (x1 g1 x2 g2 x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h)) (hx : x1 ≠ x2)
    (hP1' : (∃ h, P1' = WeierstrassCurve.Affine.Point.some (F * (τ x1)) (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g1)) h))
    (hP2' : (∃ h, P2' = WeierstrassCurve.Affine.Point.some (F * (τ x2)) (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g2)) h)) :
    (∃ h, P1' + P2' = WeierstrassCurve.Affine.Point.some (F * (τ x3)) (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g3)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG10_Fne a b
  have hτF : τ F = (-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) ^ 2 * F := by
    rw [hF]; exact t5cG10_tauF a b τ hτ
  have hlam : (g2 - g1) / (x2 - x1) * (x2 - x1) = g2 - g1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hx.symm)
  have h3c := t5cG10_chord a b F hF0 W hW P1 P2 x1 g1 x2 g2 ((g2 - g1) / (x2 - x1))
    (F * ((g2 - g1) / (x2 - x1)) ^ 2 - algebraMap K (RatFunc K) a - x1 - x2)
    (-((g2 - g1) / (x2 - x1) * ((F * ((g2 - g1) / (x2 - x1)) ^ 2 -
      algebraMap K (RatFunc K) a - x1 - x2) - x1) + g1)) hP1 hP2 hx hlam rfl rfl
  obtain ⟨e3, e4⟩ := t5cG10_twunique F hF0 W _ _ _ _ _ hP3 h3c
  have hτx : τ x1 ≠ τ x2 := fun e => hx (t5cG10_tauinj τ e)
  have hlam' := congrArg τ hlam
  simp only [map_mul, map_sub] at hlam'
  refine t5cG10_chord a b F hF0 W hW P1' P2' (τ x1)
    ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g1) (τ x2)
    ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g2)
    ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ ((g2 - g1) / (x2 - x1)))
    _ _ hP1' hP2' hτx ?_ ?_ ?_
  · linear_combination (-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * hlam'
  · rw [e3]
    simp only [map_sub, map_mul, map_pow, AlgHom.commutes, hτF]
    ring
  · rw [e4, e3]
    simp only [map_sub, map_mul, map_pow, map_neg, map_add, AlgHom.commutes, hτF]
    ring

theorem t5cG10_step (S : ℤ × ℤ → Prop)
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w))
    (a b c d : ℤ) (h1 : S (a, b)) (h2 : S (c, d)) (n1 : ¬ (a = 0 ∧ b = 0)) (n2 : ¬ (c = 0 ∧ d = 0))
    (n3 : ¬ (a + c = 0 ∧ b + d = 0)) (n4 : ¬ (a = c ∧ b = d)) (n5 : ¬ (a = -c ∧ b = -d))
    (n6 : ¬ (a + c = -a ∧ b + d = -b)) (n7 : ¬ (a + c = -c ∧ b + d = -d)) :
    S (a + c, b + d) := by
  have := hstep (a, b) (c, d) h1 h2
  simp only [ne_eq, Prod.ext_iff, Prod.mk_add_mk, Prod.neg_mk, Prod.fst_zero, Prod.snd_zero] at this
  exact this (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem t5cG10_chain (S : ℤ × ℤ → Prop) (h0 : S 0) (h10 : S (1, 0)) (h01 : S (0, 1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w)) :
    ∀ v, S v := by
  have st := t5cG10_step S hstep
  have h0m : S (0, -1) := by simpa using hneg _ h01
  have h11 : S (1, 1) := by
    simpa using st 1 0 0 1 h10 h01 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have h1m : S (1, -1) := by
    simpa using st 1 0 0 (-1) h10 h0m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hm11 : S (-1, 1) := by simpa using hneg _ h1m
  have h20 : S (2, 0) := by
    simpa using st 1 1 1 (-1) h11 h1m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have h02 : S (0, 2) := by
    simpa using st 1 1 (-1) 1 h11 hm11 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hnat : ∀ k : ℕ, S ((k : ℤ), 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => exact h0
      | 1, _ => simpa using h10
      | 2, _ => simpa using h20
      | j + 3, ih =>
        have := st ((j + 2 : ℕ) : ℤ) 0 1 0 (ih (j + 2) (by omega)) h10 (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        simpa [add_assoc] using this
  have hrow0 : ∀ m : ℤ, S (m, 0) := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact hnat k
    · simpa using hneg _ (hnat k)
  have hrow1 : ∀ m : ℤ, S (m, 1) := by
    intro m
    by_cases hm : m = 0
    · subst hm; exact h01
    · simpa using st m 0 0 1 (hrow0 m) h01 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
  have hpos : ∀ k : ℕ, ∀ m : ℤ, S (m, (k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => simpa using hrow1
    | succ j ih =>
      intro m
      by_cases hm : m = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hm
        simpa [show ((0 : ℕ) : ℤ) + 1 + 1 = 2 by norm_num] using h02
      · have := st m ((j : ℤ) + 1) 0 1 (ih m) h01 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        simpa [add_assoc] using this
  intro v
  obtain ⟨m, n⟩ := v
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have := hneg _ (hpos (-n - 1).toNat (-m))
    have e : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
    rw [e] at this
    simpa using this
  · subst hn; exact hrow0 m
  · have := hpos (n - 1).toNat m
    have e : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
    rw [e] at this
    simpa using this

theorem t5cG10_twexists {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (P : W.Point) (hP : P ≠ 0) :
    ∃ x g : RatFunc K, ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h := by
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    refine ⟨u / F, v / F ^ 2, t5cG10_of _ h rfl ?_ ?_⟩
    · field_simp
    · field_simp

theorem t5cG10_twxeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K)) (P1 P2 : W.Point) (x g1 g2 : RatFunc K)
    (hP1 : ∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g1) h)
    (hP2 : ∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g2) h) :
    P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl

theorem t5cG10_tw_two_aux {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (T0 : W.Point)
    (hT0 : ∃ h, T0 = WeierstrassCurve.Affine.Point.some (F * 0) (F ^ 2 * 0) h) : T0 + T0 = 0 := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hT0
  refine WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring

theorem t5c_tau_base {K : Type*} [Field K] [DecidableEq (RatFunc K)] {R : Type*} [CommRing R]
    (φ : R →+* K) (k b : R) (hb : φ b ≠ 0) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C 4 * X ^ 2 + C (φ b) * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) 4 * F) 0
      (algebraMap K (RatFunc K) (φ b) * F ^ 2) 0)
    (τ : RatFunc K →ₐ[K] RatFunc K)
    (hτ : ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) (φ b) / algebraMap K[X] (RatFunc K) X) A)
    (N D Wd : R[X]) (hdeg : N.natDegree ≤ 13 ∧ N.coeff 13 = -(3 ^ 12 * 13) ∧ D.natDegree ≤ 6 ∧ D.coeff 6 = 3 ^ 6 * 13 ∧
      Wd.natDegree ≤ 18)
    (hD4 : ∑ i ∈ range 14, C (N.coeff i * b ^ i) * X ^ (13 - i) = -(C (b ^ 7) * D ^ 2))
    (hD5 : (∑ i ∈ range 19, C (Wd.coeff i * b ^ i) * X ^ (18 - i)) * N ^ 2 =
      X ^ 2 * Wd * D * (∑ i ∈ range 7, C (D.coeff i * b ^ i) * X ^ (6 - i)) ^ 3)
    (hNd : (N.map φ).natDegree = 13) (hDd : (D.map φ).natDegree = 6) (hk0 : φ k ≠ 0)
    (P0 P1 T0 : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h))
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2)) (F ^ 2 * (algebraMap K[X] (RatFunc K) (Wd.map φ) / (algebraMap K (RatFunc K) (φ k) * algebraMap K[X] (RatFunc K) (D.map φ) ^ 3))) h))
    (hT0 : (∃ h, T0 = WeierstrassCurve.Affine.Point.some (F * (0)) (F ^ 2 * (0)) h)) :
    (∃ h, P0 + T0 = WeierstrassCurve.Affine.Point.some (F * (τ (algebraMap K[X] (RatFunc K) (X)))) (F ^ 2 * ((-algebraMap K (RatFunc K) (φ b) / algebraMap K[X] (RatFunc K) X ^ 2) * τ 1)) h) ∧
    (∃ h, P1 + T0 = WeierstrassCurve.Affine.Point.some (F * (τ (algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2))) (F ^ 2 * ((-algebraMap K (RatFunc K) (φ b) / algebraMap K[X] (RatFunc K) X ^ 2) * τ (algebraMap K[X] (RatFunc K) (Wd.map φ) / (algebraMap K (RatFunc K) (φ k) * algebraMap K[X] (RatFunc K) (D.map φ) ^ 3)))) h) := by
  have hX := t5cG10_Xne (K := K)
  have hbl : algebraMap K (RatFunc K) (φ b) ≠ 0 := (_root_.map_ne_zero _).mpr hb
  have hkl : algebraMap K (RatFunc K) (φ k) ≠ 0 := (_root_.map_ne_zero _).mpr hk0
  have hτX : τ (algebraMap K[X] (RatFunc K) X) =
      algebraMap K (RatFunc K) (φ b) / algebraMap K[X] (RatFunc K) X := by
    rw [hτ, aeval_X]
  constructor
  · obtain ⟨h, e⟩ := t5c_trans_T0 4 (φ b) F hF W hW P0 T0 _ 1 hP0 hT0 hX
    refine t5cG10_tr _ _ ⟨h, e⟩ rfl ?_ ?_
    · rw [hτX]
    · rw [map_one]; ring
  · have hN0 : N.map φ ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hNd; omega
    have hD0 : D.map φ ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hDd; omega
    have hNl : algebraMap K[X] (RatFunc K) (N.map φ) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hN0
    have hDl : algebraMap K[X] (RatFunc K) (D.map φ) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD0
    have hτD : τ (algebraMap K[X] (RatFunc K) (D.map φ)) ≠ 0 :=
      (map_ne_zero_iff _ (t5cG10_tauinj τ)).mpr hDl
    have hWle : (Wd.map φ).natDegree ≤ 18 := (natDegree_map_le).trans hdeg.2.2.2.2
    have r4 : algebraMap K[X] (RatFunc K)
        (∑ i ∈ range 14, C ((N.map φ).coeff i * φ b ^ i) * X ^ (13 - i)) =
        algebraMap K[X] (RatFunc K) X ^ 13 * τ (algebraMap K[X] (RatFunc K) (N.map φ)) := by
      rw [hτ]; exact t5cG10_refl (φ b) 13 _ hNd.le
    have r6 : algebraMap K[X] (RatFunc K)
        (∑ i ∈ range 7, C ((D.map φ).coeff i * φ b ^ i) * X ^ (6 - i)) =
        algebraMap K[X] (RatFunc K) X ^ 6 * τ (algebraMap K[X] (RatFunc K) (D.map φ)) := by
      rw [hτ]; exact t5cG10_refl (φ b) 6 _ hDd.le
    have r18 : algebraMap K[X] (RatFunc K)
        (∑ i ∈ range 19, C ((Wd.map φ).coeff i * φ b ^ i) * X ^ (18 - i)) =
        algebraMap K[X] (RatFunc K) X ^ 18 * τ (algebraMap K[X] (RatFunc K) (Wd.map φ)) := by
      rw [hτ]; exact t5cG10_refl (φ b) 18 _ hWle
    have m4 : ∑ i ∈ range 14, C ((N.map φ).coeff i * φ b ^ i) * X ^ (13 - i) =
        -(C (φ b ^ 7) * (D.map φ) ^ 2) := by
      have := congrArg (Polynomial.map φ) hD4
      simpa [Polynomial.map_sum, Polynomial.coeff_map] using this
    have m5 : (∑ i ∈ range 19, C ((Wd.map φ).coeff i * φ b ^ i) * X ^ (18 - i)) * (N.map φ) ^ 2 =
        X ^ 2 * (Wd.map φ) * (D.map φ) *
          (∑ i ∈ range 7, C ((D.map φ).coeff i * φ b ^ i) * X ^ (6 - i)) ^ 3 := by
      have := congrArg (Polynomial.map φ) hD5
      simpa [Polynomial.map_sum, Polynomial.coeff_map] using this
    have hN4 : algebraMap K[X] (RatFunc K) X ^ 13 * τ (algebraMap K[X] (RatFunc K) (N.map φ)) =
        -(algebraMap K (RatFunc K) (φ b) ^ 7 * algebraMap K[X] (RatFunc K) (D.map φ) ^ 2) := by
      rw [← r4, m4]
      simp only [map_neg, map_mul, map_pow, t5cG10_amC]
    have m5' : algebraMap K[X] (RatFunc K) X ^ 18 * τ (algebraMap K[X] (RatFunc K) (Wd.map φ)) *
        algebraMap K[X] (RatFunc K) (N.map φ) ^ 2 =
        algebraMap K[X] (RatFunc K) X ^ 2 * algebraMap K[X] (RatFunc K) (Wd.map φ) *
          algebraMap K[X] (RatFunc K) (D.map φ) *
          (algebraMap K[X] (RatFunc K) X ^ 6 * τ (algebraMap K[X] (RatFunc K) (D.map φ))) ^ 3 := by
      rw [← r18, ← r6]
      have := congrArg (algebraMap K[X] (RatFunc K)) m5
      rw [map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, map_pow] at this
      exact this
    have hW5 : τ (algebraMap K[X] (RatFunc K) (Wd.map φ)) * algebraMap K[X] (RatFunc K) (N.map φ) ^ 2 =
        algebraMap K[X] (RatFunc K) X ^ 2 * algebraMap K[X] (RatFunc K) (Wd.map φ) *
          algebraMap K[X] (RatFunc K) (D.map φ) * τ (algebraMap K[X] (RatFunc K) (D.map φ)) ^ 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 18 hX)
      linear_combination m5'
    have t := congrArg τ hN4
    simp only [map_mul, map_pow, map_neg, AlgHom.commutes, hτX,
      t5cG10_invol (φ b) hb τ hτ] at t
    have hq13 : (algebraMap K (RatFunc K) (φ b) / algebraMap K[X] (RatFunc K) X) ^ 13 *
        algebraMap K[X] (RatFunc K) X ^ 13 = algebraMap K (RatFunc K) (φ b) ^ 13 := by
      rw [← mul_pow, div_mul_cancel₀ _ hX]
    have hD2 : algebraMap K[X] (RatFunc K) X ^ 13 * τ (algebraMap K[X] (RatFunc K) (D.map φ)) ^ 2 =
        -(algebraMap K (RatFunc K) (φ b) ^ 6 * algebraMap K[X] (RatFunc K) (N.map φ)) := by
      apply mul_left_cancel₀ (pow_ne_zero 7 hbl)
      linear_combination algebraMap K[X] (RatFunc K) X ^ 13 * t -
        algebraMap K[X] (RatFunc K) (N.map φ) * hq13
    have hτN : τ (algebraMap K[X] (RatFunc K) (N.map φ)) =
        -(algebraMap K (RatFunc K) (φ b) ^ 7 * algebraMap K[X] (RatFunc K) (D.map φ) ^ 2) /
          algebraMap K[X] (RatFunc K) X ^ 13 := by
      rw [eq_div_iff (pow_ne_zero 13 hX), mul_comm]; exact hN4
    have hτD2 : τ (algebraMap K[X] (RatFunc K) (D.map φ)) ^ 2 =
        -(algebraMap K (RatFunc K) (φ b) ^ 6 * algebraMap K[X] (RatFunc K) (N.map φ)) /
          algebraMap K[X] (RatFunc K) X ^ 13 := by
      rw [eq_div_iff (pow_ne_zero 13 hX), mul_comm]; exact hD2
    have hτW : τ (algebraMap K[X] (RatFunc K) (Wd.map φ)) =
        algebraMap K[X] (RatFunc K) X ^ 2 * algebraMap K[X] (RatFunc K) (Wd.map φ) *
          algebraMap K[X] (RatFunc K) (D.map φ) * τ (algebraMap K[X] (RatFunc K) (D.map φ)) ^ 3 /
            algebraMap K[X] (RatFunc K) (N.map φ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hNl)]; exact hW5
    have hx2 : algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2 ≠ 0 :=
      div_ne_zero hNl (pow_ne_zero 2 hDl)
    obtain ⟨h, e⟩ := t5c_trans_T0 4 (φ b) F hF W hW P1 T0 _ _ hP1 hT0 hx2
    refine t5cG10_tr _ _ ⟨h, e⟩ rfl ?_ ?_
    · congr 1
      rw [map_div₀, map_pow, hτN, hτD2]
      field_simp
    · congr 1
      rw [map_div₀, map_mul, map_pow, AlgHom.commutes, hτW]
      field_simp

theorem t5c_tau_chain {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (hb : b ≠ 0) (τ : RatFunc K →ₐ[K] RatFunc K)
    (hτ : ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) A)
    (T0 P0 P1 : W.Point) (hT0 : (∃ h, T0 = WeierstrassCurve.Affine.Point.some (F * (0)) (F ^ 2 * (0)) h))
    (x0 g0 x1 g1 : RatFunc K) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (x0)) (F ^ 2 * (g0)) h))
    (hτ0 : (∃ h, P0 + T0 = WeierstrassCurve.Affine.Point.some (F * (τ x0)) (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g0)) h))
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h))
    (hτ1 : (∃ h, P1 + T0 = WeierstrassCurve.Affine.Point.some (F * (τ x1)) (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g1)) h))
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P0 + v.2 • P1) = (w.1 • P0 + w.2 • P1) → v = w)
    (hQht : ∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = v.1 ^ 2 + 13 * v.2 ^ 2) :
    ∀ v : ℤ × ℤ, v ≠ 0 → Odd (v.1 + v.2) → ∀ x g : RatFunc K, (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      τ x * x = algebraMap K (RatFunc K) b := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG10_Fne a b
  have hQ0 : ∀ v : ℤ × ℤ, (v.1 • P0 + v.2 • P1) = 0 → v = 0 := by
    intro v hv
    apply hQinj v 0
    rw [hv]
    simp
  have hS := t5cG10_chain (fun v => ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) →
      (∃ h, (v.1 • P0 + v.2 • P1) + (v.1 + v.2) • T0 = WeierstrassCurve.Affine.Point.some (F * τ x)
        (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g)) h))
    ?_ ?_ ?_ ?_ ?_
  · intro v hv hodd x g hxg
    have hTT := t5cG10_tw_two_aux a b F W hW T0 hT0
    obtain ⟨m, hm⟩ := hodd
    have e1 : (v.1 + v.2) • T0 = T0 := by
      rw [hm, add_zsmul, mul_zsmul', two_zsmul, hTT, zsmul_zero, zero_add, one_zsmul]
    have h1 := hS v x g hxg
    rw [e1] at h1
    have hx : x ≠ 0 := by
      intro hx0
      have hh := hQht v x g hxg
      rw [hx0] at hh
      simp only [RatFunc.num_zero, RatFunc.denom_zero, natDegree_zero, natDegree_one,
        max_self, Nat.cast_zero] at hh
      apply hv
      have h1' : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have h2' : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      exact Prod.ext h1' h2'
    have h2 := t5c_trans_T0 a b F hF W hW _ T0 x g hxg hT0 hx
    obtain ⟨e3, -⟩ := t5cG10_twunique F hF0 W _ _ _ _ _ h1 h2
    rw [e3, div_mul_cancel₀ _ hx]
  · intro x g hxg
    exfalso
    simp only [Prod.fst_zero, Prod.snd_zero] at hxg
    obtain ⟨h, hh⟩ := hxg
    cases hh
  · intro x g hxg
    have e : ((1, 0) : ℤ × ℤ).1 • P0 + ((1, 0) : ℤ × ℤ).2 • P1 = P0 := by simp
    rw [e] at hxg
    obtain ⟨rfl, rfl⟩ := t5cG10_twunique F hF0 W _ _ _ _ _ hxg hP0
    refine t5cG10_tr _ _ hτ0 ?_ rfl rfl
    simp
  · intro x g hxg
    have e : ((0, 1) : ℤ × ℤ).1 • P0 + ((0, 1) : ℤ × ℤ).2 • P1 = P1 := by simp
    rw [e] at hxg
    obtain ⟨rfl, rfl⟩ := t5cG10_twunique F hF0 W _ _ _ _ _ hxg hP1
    refine t5cG10_tr _ _ hτ1 ?_ rfl rfl
    simp
  · intro v hv x g hxg
    have e : (-v).1 • P0 + (-v).2 • P1 = -(v.1 • P0 + v.2 • P1) := by
      simp only [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_add]
    rw [e] at hxg
    have hn := t5cG10_twneg a b F W hW _ x g hxg
    rw [neg_neg] at hn
    have h1 := hv x (-g) hn
    have h2 := t5cG10_twneg a b F W hW _ _ _ h1
    refine t5cG10_tr _ _ h2 ?_ rfl ?_
    · simp only [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_add, add_zsmul]
    · rw [map_neg]; ring
  · intro v w hv hw hv0 hw0 _ hvw hvnw _ _ _ _ x3 g3 hx3
    obtain ⟨x1', g1', hq1⟩ := t5cG10_twexists F hF0 W _ (fun h => hv0 (hQ0 v h))
    obtain ⟨x2', g2', hq2⟩ := t5cG10_twexists F hF0 W _ (fun h => hw0 (hQ0 w h))
    have hne : x1' ≠ x2' := by
      intro hx12
      subst hx12
      rcases t5cG10_twxeq F W _ _ _ g1' g2' hq1 hq2 with h | h
      · exact hvw (hQinj v w h)
      · apply hvnw
        apply hQinj v (-w)
        rw [h]
        simp only [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_add]
    have eadd : (v + w).1 • P0 + (v + w).2 • P1 = (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) := by
      simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
      abel
    rw [eadd] at hx3
    have hc := t5cG10_tau_chord a b F hF W hW τ hτ _ _ _ _ x1' g1' x2' g2' x3 g3 hq1 hq2 hx3 hne
      (hv x1' g1' hq1) (hw x2' g2' hq2)
    refine t5cG10_tr _ _ hc ?_ rfl rfl
    rw [eadd]
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel

end

/-! ===== PC_G11.lean ===== -/
section

open Polynomial

theorem t5cG11_some_eq {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x y x' y' : R}
    (h : W.Nonsingular x y) (hx : x = x') (hy : y = y') :
    ∃ h', WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩

theorem t5cG11_inj (p : ℕ) [Fact p.Prime] : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) :=
  fun _ _ h => PadicInt.ext h

theorem t5cG11_ht_le {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) ≤
      max A.natDegree B.natDegree := by
  have h1 : (RatFunc.num (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree ≤ A.natDegree := by
    by_cases hA : A = 0
    · subst hA; simp
    · exact Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd A hB) hA
  have h2 : (RatFunc.denom (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree ≤ B.natDegree :=
    Polynomial.natDegree_le_of_dvd ((RatFunc.denom_dvd hB).mpr ⟨A, rfl⟩) hB
  exact max_le_max h1 h2

theorem t5c_O_exists (p : ℕ) [Fact p.Prime] :
    ∃ (O : Type) (_ : CommRing O) (j : ℤ_[p][X] →+* O) (ι : O →+* RatFunc ℚ_[p])
      (red : O →+* RatFunc (ZMod p)),
      (∀ A : ℤ_[p][X], ι (j A) = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A.map (algebraMap ℤ_[p] ℚ_[p]))) ∧
      (∀ A : ℤ_[p][X], red (j A) = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A.map PadicInt.toZMod)) ∧
      (∀ o : O, red o ≠ 0 → IsUnit o) ∧
      (∀ o : O, ∃ A B : ℤ_[p][X], B.map PadicInt.toZMod ≠ 0 ∧ o * j B = j A) := by
  classical
  have hP : (RingHom.ker (Polynomial.mapRingHom (PadicInt.toZMod (p := p)))).IsPrime :=
    RingHom.ker_isPrime _
  set P := RingHom.ker (Polynomial.mapRingHom (PadicInt.toZMod (p := p))) with hPdef
  have hmem : ∀ y : ℤ_[p][X], y ∈ P.primeCompl ↔ y.map PadicInt.toZMod ≠ 0 := by
    intro y
    simp [P, Ideal.primeCompl, RingHom.mem_ker]
  let gQ : ℤ_[p][X] →+* RatFunc ℚ_[p] :=
    (algebraMap ℚ_[p][X] (RatFunc ℚ_[p])).comp (Polynomial.mapRingHom (algebraMap ℤ_[p] ℚ_[p]))
  let gb : ℤ_[p][X] →+* RatFunc (ZMod p) :=
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p))).comp (Polynomial.mapRingHom PadicInt.toZMod)
  have hgQ : ∀ y : P.primeCompl, IsUnit (gQ y) := by
    intro y
    have hy := (hmem y).mp y.2
    have hy0 : (y : ℤ_[p][X]) ≠ 0 := by
      intro h; apply hy; rw [h, Polynomial.map_zero]
    apply isUnit_iff_ne_zero.mpr
    simp only [gQ, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom]
    apply RatFunc.algebraMap_ne_zero
    exact (Polynomial.map_ne_zero_iff (t5cG11_inj p)).mpr hy0
  have hgb : ∀ y : P.primeCompl, IsUnit (gb y) := by
    intro y
    have hy := (hmem y).mp y.2
    apply isUnit_iff_ne_zero.mpr
    simp only [gb, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom]
    exact RatFunc.algebraMap_ne_zero hy
  refine ⟨Localization.AtPrime P, inferInstance, algebraMap _ _,
    IsLocalization.lift (M := P.primeCompl) hgQ, IsLocalization.lift (M := P.primeCompl) hgb,
    ?_, ?_, ?_, ?_⟩
  · intro A
    rw [IsLocalization.lift_eq]
    rfl
  · intro A
    rw [IsLocalization.lift_eq]
    rfl
  · intro o ho
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl o
    have hs := IsLocalization.mk'_spec (Localization.AtPrime P) a s
    have ha : a ∈ P.primeCompl := by
      rw [hmem]
      intro h0
      apply ho
      have := congrArg (IsLocalization.lift (M := P.primeCompl) hgb) hs
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
      have hga : gb a = 0 := by
        simp only [gb, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, h0, map_zero]
      rw [hga] at this
      exact (mul_eq_zero.mp this).resolve_right (hgb s).ne_zero
    have hu : IsUnit (IsLocalization.mk' (Localization.AtPrime P) a s *
        algebraMap ℤ_[p][X] (Localization.AtPrime P) s) := by
      rw [hs]; exact IsLocalization.map_units (Localization.AtPrime P) (⟨a, ha⟩ : P.primeCompl)
    exact isUnit_of_mul_isUnit_left hu
  · intro o
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl o
    exact ⟨a, s, (hmem s).mp s.2, IsLocalization.mk'_spec _ a s⟩

theorem t5c_primitive (p : ℕ) [Fact p.Prime] (A B : ℚ_[p][X]) (hAB : ¬(A = 0 ∧ B = 0)) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ ∃ A' B' : ℤ_[p][X], A'.map (algebraMap ℤ_[p] ℚ_[p]) = C c * A ∧
      B'.map (algebraMap ℤ_[p] ℚ_[p]) = C c * B ∧
      (A'.map PadicInt.toZMod ≠ 0 ∨ B'.map PadicInt.toZMod ≠ 0) := by
  classical
  have hne : (A.support ∪ B.support).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Polynomial.support_eq_empty,
      Polynomial.support_eq_empty] at h
    exact hAB h
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ (fun i => max ‖A.coeff i‖ ‖B.coeff i‖) hne
  have hg0 : 0 ≤ max ‖A.coeff i0‖ ‖B.coeff i0‖ := le_max_of_le_left (norm_nonneg _)
  have hle : ∀ i, ‖A.coeff i‖ ≤ max ‖A.coeff i0‖ ‖B.coeff i0‖ ∧
      ‖B.coeff i‖ ≤ max ‖A.coeff i0‖ ‖B.coeff i0‖ := by
    intro i
    by_cases hi : i ∈ A.support ∪ B.support
    · have := hmax i hi
      exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
    · simp only [Finset.mem_union, Polynomial.mem_support_iff, not_or, not_not] at hi
      rw [hi.1, hi.2, norm_zero]; exact ⟨hg0, hg0⟩
  simp only [Finset.mem_union, Polynomial.mem_support_iff] at hi0
  obtain ⟨z, hz0, hzn, hzc⟩ : ∃ z : ℚ_[p], z ≠ 0 ∧ ‖z‖ = max ‖A.coeff i0‖ ‖B.coeff i0‖ ∧
      (z = A.coeff i0 ∨ z = B.coeff i0) := by
    rcases le_total ‖B.coeff i0‖ ‖A.coeff i0‖ with h | h
    · refine ⟨A.coeff i0, ?_, (max_eq_left h).symm, Or.inl rfl⟩
      intro h0
      rw [h0, norm_zero] at h
      have hb : B.coeff i0 = 0 := norm_le_zero_iff.mp h
      tauto
    · refine ⟨B.coeff i0, ?_, (max_eq_right h).symm, Or.inr rfl⟩
      intro h0
      rw [h0, norm_zero] at h
      have ha : A.coeff i0 = 0 := norm_le_zero_iff.mp h
      tauto
  have hlift : ∀ Q : ℚ_[p][X], (∀ i, ‖Q.coeff i‖ ≤ ‖z‖) →
      ∃ Q' : ℤ_[p][X], Q'.map (algebraMap ℤ_[p] ℚ_[p]) = C z⁻¹ * Q := by
    intro Q hQ
    have : C z⁻¹ * Q ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_C_mul]
      have hn : ‖z⁻¹ * Q.coeff n‖ ≤ 1 := by
        rw [norm_mul, norm_inv]
        exact inv_mul_le_one_of_le₀ (hQ n) (norm_nonneg _)
      exact ⟨⟨_, hn⟩, rfl⟩
    exact (Polynomial.mem_lifts _).mp this
  obtain ⟨A', hA'⟩ := hlift A (fun i => hzn ▸ (hle i).1)
  obtain ⟨B', hB'⟩ := hlift B (fun i => hzn ▸ (hle i).2)
  refine ⟨z⁻¹, inv_ne_zero hz0, A', B', hA', hB', ?_⟩
  have key : ∀ (Q : ℚ_[p][X]) (Q' : ℤ_[p][X]), Q'.map (algebraMap ℤ_[p] ℚ_[p]) = C z⁻¹ * Q →
      z = Q.coeff i0 → Q'.map PadicInt.toZMod ≠ 0 := by
    intro Q Q' hQ' hzQ h0
    have h1 := congrArg (fun R => R.coeff i0) hQ'
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h1
    rw [← hzQ, inv_mul_cancel₀ hz0] at h1
    have h2 : Q'.coeff i0 = 1 := t5cG11_inj p (by rw [h1, map_one])
    have h3 := congrArg (fun R => R.coeff i0) h0
    simp only [Polynomial.coeff_map, h2, map_one, Polynomial.coeff_zero] at h3
    exact one_ne_zero h3
  rcases hzc with h | h
  · exact Or.inl (key A A' hA' h)
  · exact Or.inr (key B B' hB' h)

theorem t5c_red_height (p : ℕ) [Fact p.Prime] (A2 B2 : ℤ_[p][X]) (hB2 : B2.map PadicInt.toZMod ≠ 0) :
    (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree) ≤
      (max (RatFunc.num (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A2.map (algebraMap ℤ_[p] ℚ_[p])) / algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (B2.map (algebraMap ℤ_[p] ℚ_[p])))).natDegree (RatFunc.denom (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A2.map (algebraMap ℤ_[p] ℚ_[p])) / algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (B2.map (algebraMap ℤ_[p] ℚ_[p])))).natDegree) := by
  set z := algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A2.map (algebraMap ℤ_[p] ℚ_[p])) /
    algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (B2.map (algebraMap ℤ_[p] ℚ_[p])) with hz
  have hB2' : B2 ≠ 0 := by intro h; apply hB2; rw [h, Polynomial.map_zero]
  have hB2Q : B2.map (algebraMap ℤ_[p] ℚ_[p]) ≠ 0 := (Polynomial.map_ne_zero_iff (t5cG11_inj p)).mpr hB2'
  have hden : RatFunc.denom z ≠ 0 := RatFunc.denom_ne_zero z
  obtain ⟨c, hc, N', D', hN', hD', hred⟩ := t5c_primitive p (RatFunc.num z) (RatFunc.denom z)
    (fun h => hden h.2)
  -- num z * B2 = A2 * denom z over ℚ_p
  have hcross : RatFunc.num z * B2.map (algebraMap ℤ_[p] ℚ_[p]) =
      A2.map (algebraMap ℤ_[p] ℚ_[p]) * RatFunc.denom z := by
    apply RatFunc.algebraMap_injective ℚ_[p]
    have h3 : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (RatFunc.denom z) ≠ 0 := RatFunc.algebraMap_ne_zero hden
    have h4 : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (B2.map (algebraMap ℤ_[p] ℚ_[p])) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hB2Q
    have h1 := RatFunc.num_div_denom z
    rw [div_eq_iff h3] at h1
    have hzB : z * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (B2.map (algebraMap ℤ_[p] ℚ_[p])) =
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A2.map (algebraMap ℤ_[p] ℚ_[p])) := by
      rw [hz, div_mul_cancel₀ _ h4]
    rw [map_mul, map_mul]
    linear_combination algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (B2.map (algebraMap ℤ_[p] ℚ_[p])) * h1 +
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (RatFunc.denom z) * hzB
  have hcrossZ : N' * B2 = A2 * D' := by
    apply Polynomial.map_injective _ (t5cG11_inj p)
    rw [Polynomial.map_mul, Polynomial.map_mul, hN', hD']
    linear_combination (C c) * hcross
  have hcrossb := congrArg (Polynomial.map PadicInt.toZMod) hcrossZ
  rw [Polynomial.map_mul, Polynomial.map_mul] at hcrossb
  have hDb : D'.map PadicInt.toZMod ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcrossb
    rcases hred with h | h
    · exact h ((mul_eq_zero.mp hcrossb).resolve_right hB2)
    · exact h h0
  have heq : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod) =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (N'.map PadicInt.toZMod) /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (D'.map PadicInt.toZMod) := by
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hB2) (RatFunc.algebraMap_ne_zero hDb),
      ← map_mul, ← map_mul, hcrossb, mul_comm]
  rw [heq]
  refine (t5cG11_ht_le _ _ hDb).trans (max_le_max ?_ ?_)
  · refine (Polynomial.natDegree_map_le).trans ?_
    have := congrArg Polynomial.natDegree hN'
    rw [Polynomial.natDegree_map_eq_of_injective (t5cG11_inj p), Polynomial.natDegree_C_mul hc] at this
    rw [this]
  · refine (Polynomial.natDegree_map_le).trans ?_
    have := congrArg Polynomial.natDegree hD'
    rw [Polynomial.natDegree_map_eq_of_injective (t5cG11_inj p), Polynomial.natDegree_C_mul hc] at this
    rw [this]


theorem t5cG11_cubic_ne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  intro h
  have := congrArg (fun q => q.coeff 3) h
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at this

theorem t5cG11_algC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]

theorem t5cG11_mapQ (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) :
    (X ^ 3 + C 4 * X ^ 2 + C b * X : ℤ_[p][X]).map (algebraMap ℤ_[p] ℚ_[p]) =
      X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X := by
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, map_ofNat, Polynomial.map_ofNat]

theorem t5cG11_mapZ (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) :
    (X ^ 3 + C 4 * X ^ 2 + C b * X : ℤ_[p][X]).map PadicInt.toZMod =
      X ^ 3 + C 4 * X ^ 2 + C (PadicInt.toZMod b) * X := by
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, map_ofNat, Polynomial.map_ofNat]

theorem t5c_red_x (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) (O : Type) [CommRing O] (j : ℤ_[p][X] →+* O) (ι : O →+* RatFunc ℚ_[p])
    (red : O →+* RatFunc (ZMod p))
    (hιj : ∀ A : ℤ_[p][X], ι (j A) = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A.map (algebraMap ℤ_[p] ℚ_[p])))
    (hredj : ∀ A : ℤ_[p][X], red (j A) = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A.map PadicInt.toZMod))
    (hunit : ∀ o : O, red o ≠ 0 → IsUnit o)
    (hrep : ∀ o : O, ∃ A B : ℤ_[p][X], B.map PadicInt.toZMod ≠ 0 ∧ o * j B = j A)
    (FQ : RatFunc ℚ_[p])
    (hFQ : FQ = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X))
    (Fb : RatFunc (ZMod p))
    (hFb : Fb = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (X ^ 3 + C 4 * X ^ 2 + C (PadicInt.toZMod b) * X))
    (u : O) (z : RatFunc ℚ_[p]) (hu : ι u = FQ * z) (A0 B0 : ℚ_[p][X]) (hB0 : B0 ≠ 0)
    (hz : z = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) A0 / algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) B0) :
    ∃ A2 B2 : ℤ_[p][X], B2.map PadicInt.toZMod ≠ 0 ∧
      A2.map (algebraMap ℤ_[p] ℚ_[p]) * B0 = A0 * B2.map (algebraMap ℤ_[p] ℚ_[p]) ∧
      red u = Fb * (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod)) := by
  have hιf : ι (j (X ^ 3 + C 4 * X ^ 2 + C b * X)) = FQ := by rw [hιj, hFQ, t5cG11_mapQ]
  have hredf : red (j (X ^ 3 + C 4 * X ^ 2 + C b * X)) = Fb := by rw [hredj, hFb, t5cG11_mapZ]
  have hFQ0 : FQ ≠ 0 := hFQ ▸ t5cG11_cubic_ne _ _
  have hFb0 : Fb ≠ 0 := hFb ▸ t5cG11_cubic_ne _ _
  obtain ⟨w, hw⟩ := (hunit _ (hredf ▸ hFb0)).exists_right_inv
  obtain ⟨A, B, hB, hAB⟩ := hrep (u * w)
  have hBne : B ≠ 0 := by intro h; apply hB; rw [h, Polynomial.map_zero]
  have hBQ : B.map (algebraMap ℤ_[p] ℚ_[p]) ≠ 0 := (Polynomial.map_ne_zero_iff (t5cG11_inj p)).mpr hBne
  have key : u * j B = j (X ^ 3 + C 4 * X ^ 2 + C b * X) * j A := by
    rw [← hAB]; linear_combination (-(u * j B)) * hw
  refine ⟨A, B, hB, ?_, ?_⟩
  · have h := congrArg ι key
    rw [map_mul, map_mul, hu, hιf, hιj, hιj, hz, mul_assoc] at h
    have h2 := mul_left_cancel₀ hFQ0 h
    rw [div_mul_eq_mul_div, div_eq_iff (RatFunc.algebraMap_ne_zero hB0)] at h2
    apply RatFunc.algebraMap_injective ℚ_[p]
    rw [map_mul, map_mul]
    exact h2.symm
  · have h := congrArg red key
    rw [map_mul, map_mul, hredf, hredj, hredj] at h
    rw [← mul_div_assoc, eq_div_iff (RatFunc.algebraMap_ne_zero hB), h]

theorem t5c_red_neg (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) (O : Type) [CommRing O] (j : ℤ_[p][X] →+* O) (ι : O →+* RatFunc ℚ_[p])
    (red : O →+* RatFunc (ZMod p))
    (hιj : ∀ A : ℤ_[p][X], ι (j A) = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A.map (algebraMap ℤ_[p] ℚ_[p])))
    (hredj : ∀ A : ℤ_[p][X], red (j A) = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A.map PadicInt.toZMod))
    (hunit : ∀ o : O, red o ≠ 0 → IsUnit o)
    (hrep : ∀ o : O, ∃ A B : ℤ_[p][X], B.map PadicInt.toZMod ≠ 0 ∧ o * j B = j A)
    (FQ : RatFunc ℚ_[p])
    (hFQ : FQ = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X))
    (Fb : RatFunc (ZMod p))
    (hFb : Fb = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (X ^ 3 + C 4 * X ^ 2 + C (PadicInt.toZMod b) * X))
    (WQ : WeierstrassCurve.Affine (RatFunc ℚ_[p]))
    (hWQ : WQ = WeierstrassCurve.mk 0 (algebraMap ℚ_[p] (RatFunc ℚ_[p]) 4 * FQ) 0
      (algebraMap ℚ_[p] (RatFunc ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p] b) * FQ ^ 2) 0)
    (Wb : WeierstrassCurve.Affine (RatFunc (ZMod p)))
    (hWb : Wb = WeierstrassCurve.mk 0 (algebraMap (ZMod p) (RatFunc (ZMod p)) 4 * Fb) 0
      (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod b) * Fb ^ 2) 0) :
    ∀ (P : WQ.Point) (Pb : Wb.Point), ((P = 0 ∧ Pb = 0) ∨ ∃ u v : O, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, Pb = WeierstrassCurve.Affine.Point.some (red u) (red v) h) →
      ((-P = 0 ∧ -Pb = 0) ∨ ∃ u v : O, (∃ h, -P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, -Pb = WeierstrassCurve.Affine.Point.some (red u) (red v) h) := by
  have ha1 : WQ.a₁ = 0 := by rw [hWQ]
  have ha3 : WQ.a₃ = 0 := by rw [hWQ]
  have hb1 : Wb.a₁ = 0 := by rw [hWb]
  have hb3 : Wb.a₃ = 0 := by rw [hWb]
  rintro P Pb (⟨rfl, rfl⟩ | ⟨u, v, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨u, -v, ?_, ?_⟩
    · rw [WeierstrassCurve.Affine.Point.neg_some]
      exact t5cG11_some_eq _ rfl (by simp only [WeierstrassCurve.Affine.negY, ha1, ha3, map_neg]; ring)
    · rw [WeierstrassCurve.Affine.Point.neg_some]
      exact t5cG11_some_eq _ rfl (by simp only [WeierstrassCurve.Affine.negY, hb1, hb3, map_neg]; ring)

theorem t5c_red_add (p : ℕ) [Fact p.Prime] [DecidableEq (RatFunc ℚ_[p])]
    [DecidableEq (RatFunc (ZMod p))] (b : ℤ_[p]) (O : Type) [CommRing O] (j : ℤ_[p][X] →+* O) (ι : O →+* RatFunc ℚ_[p])
    (red : O →+* RatFunc (ZMod p))
    (hιj : ∀ A : ℤ_[p][X], ι (j A) = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A.map (algebraMap ℤ_[p] ℚ_[p])))
    (hredj : ∀ A : ℤ_[p][X], red (j A) = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A.map PadicInt.toZMod))
    (hunit : ∀ o : O, red o ≠ 0 → IsUnit o)
    (hrep : ∀ o : O, ∃ A B : ℤ_[p][X], B.map PadicInt.toZMod ≠ 0 ∧ o * j B = j A)
    (FQ : RatFunc ℚ_[p])
    (hFQ : FQ = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X))
    (Fb : RatFunc (ZMod p))
    (hFb : Fb = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (X ^ 3 + C 4 * X ^ 2 + C (PadicInt.toZMod b) * X))
    (WQ : WeierstrassCurve.Affine (RatFunc ℚ_[p]))
    (hWQ : WQ = WeierstrassCurve.mk 0 (algebraMap ℚ_[p] (RatFunc ℚ_[p]) 4 * FQ) 0
      (algebraMap ℚ_[p] (RatFunc ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p] b) * FQ ^ 2) 0)
    (Wb : WeierstrassCurve.Affine (RatFunc (ZMod p)))
    (hWb : Wb = WeierstrassCurve.mk 0 (algebraMap (ZMod p) (RatFunc (ZMod p)) 4 * Fb) 0
      (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod b) * Fb ^ 2) 0) :
    ∀ (P : WQ.Point) (Pb : Wb.Point) (P' : WQ.Point) (Pb' : Wb.Point),
      ((P = 0 ∧ Pb = 0) ∨ ∃ u v : O, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, Pb = WeierstrassCurve.Affine.Point.some (red u) (red v) h) →
      ((P' = 0 ∧ Pb' = 0) ∨ ∃ u v : O, (∃ h, P' = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, Pb' = WeierstrassCurve.Affine.Point.some (red u) (red v) h) →
      Pb ≠ 0 → Pb' ≠ 0 → Pb ≠ Pb' → Pb ≠ -Pb' →
      ((P + P' = 0 ∧ Pb + Pb' = 0) ∨ ∃ u v : O, (∃ h, P + P' = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, Pb + Pb' = WeierstrassCurve.Affine.Point.some (red u) (red v) h) := by
  have ha1 : WQ.a₁ = 0 := by rw [hWQ]
  have ha3 : WQ.a₃ = 0 := by rw [hWQ]
  have hb1 : Wb.a₁ = 0 := by rw [hWb]
  have hb3 : Wb.a₃ = 0 := by rw [hWb]
  have hιf : ι (j (X ^ 3 + C 4 * X ^ 2 + C b * X)) = FQ := by rw [hιj, hFQ, t5cG11_mapQ]
  have hredf : red (j (X ^ 3 + C 4 * X ^ 2 + C b * X)) = Fb := by rw [hredj, hFb, t5cG11_mapZ]
  have hι4 : ι (j (C 4)) = algebraMap ℚ_[p] (RatFunc ℚ_[p]) 4 := by
    rw [hιj, Polynomial.map_C, map_ofNat, t5cG11_algC]
  have hred4 : red (j (C 4)) = algebraMap (ZMod p) (RatFunc (ZMod p)) 4 := by
    rw [hredj, Polynomial.map_C, map_ofNat, t5cG11_algC]
  have ha2 : WQ.a₂ = ι (j (C 4) * j (X ^ 3 + C 4 * X ^ 2 + C b * X)) := by
    rw [map_mul, hι4, hιf, hWQ]
  have hb2 : Wb.a₂ = red (j (C 4) * j (X ^ 3 + C 4 * X ^ 2 + C b * X)) := by
    rw [map_mul, hred4, hredf, hWb]
  intro P Pb P' Pb' hP hP' hn1 hn2 hne hne'
  rcases hP with ⟨-, rfl⟩ | ⟨u1, v1, ⟨h1, rfl⟩, ⟨h1', rfl⟩⟩
  · exact absurd rfl hn1
  rcases hP' with ⟨-, rfl⟩ | ⟨u2, v2, ⟨h2, rfl⟩, ⟨h2', rfl⟩⟩
  · exact absurd rfl hn2
  right
  have hx : red u1 ≠ red u2 := by
    intro h
    rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h1') (h₂ := h2')).mp h with h | h
    · exact hne h
    · exact hne' h
  have hd : red (u1 - u2) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hx
  obtain ⟨w, hw⟩ := (hunit _ hd).exists_right_inv
  have hιw : ι (u1 - u2) * ι w = 1 := by rw [← map_mul, hw, map_one]
  have hredw : red (u1 - u2) * red w = 1 := by rw [← map_mul, hw, map_one]
  have hxQ : ι u1 ≠ ι u2 := by
    intro h; rw [map_sub, h, sub_self, zero_mul] at hιw; exact zero_ne_one hιw
  have hιℓ : ι ((v1 - v2) * w) = (ι v1 - ι v2) / (ι u1 - ι u2) := by
    rw [map_mul, eq_inv_of_mul_eq_one_right hιw, map_sub, map_sub, div_eq_mul_inv]
  have hredℓ : red ((v1 - v2) * w) = (red v1 - red v2) / (red u1 - red u2) := by
    rw [map_mul, eq_inv_of_mul_eq_one_right hredw, map_sub, map_sub, div_eq_mul_inv]
  refine ⟨((v1 - v2) * w) ^ 2 - j (C 4) * j (X ^ 3 + C 4 * X ^ 2 + C b * X) - u1 - u2,
    -(((v1 - v2) * w) * ((((v1 - v2) * w) ^ 2 - j (C 4) * j (X ^ 3 + C 4 * X ^ 2 + C b * X) - u1 - u2)
      - u1) + v1), ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxQ]
    apply t5cG11_some_eq
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ, ← hιℓ]
      simp only [WeierstrassCurve.Affine.addX, ha1, ha2, map_sub, map_pow]
      ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ, ← hιℓ]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, ha1, ha2, ha3,
        map_sub, map_pow, map_neg, map_add, map_mul]
      ring
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    apply t5cG11_some_eq
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← hredℓ]
      simp only [WeierstrassCurve.Affine.addX, hb1, hb2, map_sub, map_pow]
      ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← hredℓ]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, hb1, hb2, hb3,
        map_sub, map_pow, map_neg, map_add, map_mul]
      ring

theorem t5c_red_base (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (k b : ℤ_[p]) (O : Type) [CommRing O] (j : ℤ_[p][X] →+* O) (ι : O →+* RatFunc ℚ_[p])
    (red : O →+* RatFunc (ZMod p))
    (hιj : ∀ A : ℤ_[p][X], ι (j A) = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A.map (algebraMap ℤ_[p] ℚ_[p])))
    (hredj : ∀ A : ℤ_[p][X], red (j A) = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A.map PadicInt.toZMod))
    (hunit : ∀ o : O, red o ≠ 0 → IsUnit o)
    (hrep : ∀ o : O, ∃ A B : ℤ_[p][X], B.map PadicInt.toZMod ≠ 0 ∧ o * j B = j A)
    (FQ : RatFunc ℚ_[p])
    (hFQ : FQ = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X))
    (Fb : RatFunc (ZMod p))
    (hFb : Fb = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (X ^ 3 + C 4 * X ^ 2 + C (PadicInt.toZMod b) * X))
    (WQ : WeierstrassCurve.Affine (RatFunc ℚ_[p]))
    (hWQ : WQ = WeierstrassCurve.mk 0 (algebraMap ℚ_[p] (RatFunc ℚ_[p]) 4 * FQ) 0
      (algebraMap ℚ_[p] (RatFunc ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p] b) * FQ ^ 2) 0)
    (Wb : WeierstrassCurve.Affine (RatFunc (ZMod p)))
    (hWb : Wb = WeierstrassCurve.mk 0 (algebraMap (ZMod p) (RatFunc (ZMod p)) 4 * Fb) 0
      (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod b) * Fb ^ 2) 0)
    (N D Wd : ℤ_[p][X]) (hD0 : D.map PadicInt.toZMod ≠ 0) (hk0 : PadicInt.toZMod k ≠ 0)
    (P0 P1 : WQ.Point) (Pb0 Pb1 : Wb.Point)
    (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (FQ * (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X))) (FQ ^ 2 * (1)) h))
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (FQ * (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (N.map (algebraMap ℤ_[p] ℚ_[p])) / algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (D.map (algebraMap ℤ_[p] ℚ_[p])) ^ 2)) (FQ ^ 2 * (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Wd.map (algebraMap ℤ_[p] ℚ_[p])) / (algebraMap ℚ_[p] (RatFunc ℚ_[p]) ((algebraMap ℤ_[p] ℚ_[p]) k) * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (D.map (algebraMap ℤ_[p] ℚ_[p])) ^ 3))) h))
    (hPb0 : (∃ h, Pb0 = WeierstrassCurve.Affine.Point.some (Fb * (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (X))) (Fb ^ 2 * (1)) h))
    (hPb1 : (∃ h, Pb1 = WeierstrassCurve.Affine.Point.some (Fb * (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (N.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (D.map PadicInt.toZMod) ^ 2)) (Fb ^ 2 * (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Wd.map PadicInt.toZMod) / (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod k) * algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (D.map PadicInt.toZMod) ^ 3))) h)) :
    ((P0 = 0 ∧ Pb0 = 0) ∨ ∃ u v : O, (∃ h, P0 = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, Pb0 = WeierstrassCurve.Affine.Point.some (red u) (red v) h) ∧
    ((P1 = 0 ∧ Pb1 = 0) ∨ ∃ u v : O, (∃ h, P1 = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, Pb1 = WeierstrassCurve.Affine.Point.some (red u) (red v) h) := by
  have hfQ : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((X ^ 3 + C 4 * X ^ 2 + C b * X : ℤ_[p][X]).map
      (algebraMap ℤ_[p] ℚ_[p])) = FQ := by rw [hFQ, t5cG11_mapQ]
  have hfb : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ((X ^ 3 + C 4 * X ^ 2 + C b * X : ℤ_[p][X]).map
      PadicInt.toZMod) = Fb := by rw [hFb, t5cG11_mapZ]
  have hD2 : red (j (D ^ 2)) ≠ 0 := by
    rw [hredj, Polynomial.map_pow]; exact RatFunc.algebraMap_ne_zero (pow_ne_zero _ hD0)
  have hD3 : red (j (C k * D ^ 3)) ≠ 0 := by
    rw [hredj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    exact RatFunc.algebraMap_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hk0) (pow_ne_zero _ hD0))
  obtain ⟨w1, hw1⟩ := (hunit _ hD2).exists_right_inv
  obtain ⟨w2, hw2⟩ := (hunit _ hD3).exists_right_inv
  have hιw1 : ι w1 = (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (D.map (algebraMap ℤ_[p] ℚ_[p])) ^ 2)⁻¹ := by
    have h : ι (j (D ^ 2)) * ι w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj, Polynomial.map_pow, map_pow]
  have hredw1 : red w1 = (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (D.map PadicInt.toZMod) ^ 2)⁻¹ := by
    have h : red (j (D ^ 2)) * red w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hredj, Polynomial.map_pow, map_pow]
  have hιw2 : ι w2 = (algebraMap ℚ_[p] (RatFunc ℚ_[p]) ((algebraMap ℤ_[p] ℚ_[p]) k) *
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (D.map (algebraMap ℤ_[p] ℚ_[p])) ^ 3)⁻¹ := by
    have h : ι (j (C k * D ^ 3)) * ι w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      map_mul, map_pow, t5cG11_algC]
  have hredw2 : red w2 = (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod k) *
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (D.map PadicInt.toZMod) ^ 3)⁻¹ := by
    have h : red (j (C k * D ^ 3)) * red w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hredj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      map_mul, map_pow, t5cG11_algC]
  obtain ⟨h0, rfl⟩ := hP0
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨hb0, rfl⟩ := hPb0
  obtain ⟨hb1, rfl⟩ := hPb1
  refine ⟨Or.inr ⟨j ((X ^ 3 + C 4 * X ^ 2 + C b * X) * X), j ((X ^ 3 + C 4 * X ^ 2 + C b * X) ^ 2),
    t5cG11_some_eq _ ?_ ?_, t5cG11_some_eq _ ?_ ?_⟩,
    Or.inr ⟨j ((X ^ 3 + C 4 * X ^ 2 + C b * X) * N) * w1,
      j ((X ^ 3 + C 4 * X ^ 2 + C b * X) ^ 2 * Wd) * w2,
    t5cG11_some_eq _ ?_ ?_, t5cG11_some_eq _ ?_ ?_⟩⟩
  · rw [hιj, Polynomial.map_mul, map_mul, hfQ, Polynomial.map_X]
  · rw [hιj, Polynomial.map_pow, map_pow, hfQ, mul_one]
  · rw [hredj, Polynomial.map_mul, map_mul, hfb, Polynomial.map_X]
  · rw [hredj, Polynomial.map_pow, map_pow, hfb, mul_one]
  · rw [map_mul, hιw1, hιj, Polynomial.map_mul, map_mul, hfQ, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hιw2, hιj, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, hfQ,
      div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hredw1, hredj, Polynomial.map_mul, map_mul, hfb, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hredw2, hredj, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, hfb,
      div_eq_mul_inv, mul_assoc]

theorem t5c_red_Dp (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) (O : Type) [CommRing O] (j : ℤ_[p][X] →+* O) (ι : O →+* RatFunc ℚ_[p])
    (red : O →+* RatFunc (ZMod p))
    (hιj : ∀ A : ℤ_[p][X], ι (j A) = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A.map (algebraMap ℤ_[p] ℚ_[p])))
    (hredj : ∀ A : ℤ_[p][X], red (j A) = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A.map PadicInt.toZMod))
    (hunit : ∀ o : O, red o ≠ 0 → IsUnit o)
    (hrep : ∀ o : O, ∃ A B : ℤ_[p][X], B.map PadicInt.toZMod ≠ 0 ∧ o * j B = j A)
    (FQ : RatFunc ℚ_[p])
    (hFQ : FQ = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X))
    (Fb : RatFunc (ZMod p))
    (hFb : Fb = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (X ^ 3 + C 4 * X ^ 2 + C (PadicInt.toZMod b) * X))
    (WQ : WeierstrassCurve.Affine (RatFunc ℚ_[p]))
    (hWQ : WQ = WeierstrassCurve.mk 0 (algebraMap ℚ_[p] (RatFunc ℚ_[p]) 4 * FQ) 0
      (algebraMap ℚ_[p] (RatFunc ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p] b) * FQ ^ 2) 0)
    (Wb : WeierstrassCurve.Affine (RatFunc (ZMod p)))
    (hWb : Wb = WeierstrassCurve.mk 0 (algebraMap (ZMod p) (RatFunc (ZMod p)) 4 * Fb) 0
      (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod b) * Fb ^ 2) 0)
    (Dp : WQ.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / FQ)).natDegree (RatFunc.denom (u / FQ)).natDegree))
    (Dpb : Wb.Point → ℕ) (hDpb0 : Dpb 0 = 0)
    (hDpbs : ∀ u v h, Dpb (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / Fb)).natDegree (RatFunc.denom (u / Fb)).natDegree)) :
    ∀ (P : WQ.Point) (Pb : Wb.Point), ((P = 0 ∧ Pb = 0) ∨ ∃ u v : O, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, Pb = WeierstrassCurve.Affine.Point.some (red u) (red v) h) → Dpb Pb ≤ Dp P := by
  have hFQ0 : FQ ≠ 0 := hFQ ▸ t5cG11_cubic_ne _ _
  have hFb0 : Fb ≠ 0 := hFb ▸ t5cG11_cubic_ne _ _
  rintro P Pb (⟨rfl, rfl⟩ | ⟨u, v, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩)
  · rw [hDpb0]; exact Nat.zero_le _
  · rw [hDpbs, hDps]
    have hu : ι u = FQ * (ι u / FQ) := by rw [mul_div_cancel₀ _ hFQ0]
    obtain ⟨A2, B2, hB2, hcross, hred⟩ := t5c_red_x p b O j ι red hιj hredj hunit hrep FQ hFQ Fb hFb
      u (ι u / FQ) hu (RatFunc.num (ι u / FQ)) (RatFunc.denom (ι u / FQ))
      (RatFunc.denom_ne_zero _) (RatFunc.num_div_denom _).symm
    have hB2' : B2 ≠ 0 := by intro h; apply hB2; rw [h, Polynomial.map_zero]
    have hB2Q : B2.map (algebraMap ℤ_[p] ℚ_[p]) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (t5cG11_inj p)).mpr hB2'
    have e1 : red u / Fb = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod) := by
      rw [hred, mul_div_cancel_left₀ _ hFb0]
    have e2 : ι u / FQ = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (A2.map (algebraMap ℤ_[p] ℚ_[p])) /
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (B2.map (algebraMap ℤ_[p] ℚ_[p])) := by
      conv_lhs => rw [← RatFunc.num_div_denom (ι u / FQ)]
      rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        (RatFunc.algebraMap_ne_zero hB2Q), ← map_mul, ← map_mul, hcross]
    rw [e1, e2]
    exact t5c_red_height p A2 B2 hB2

end

/-! ===== PC_G12.lean ===== -/
section


open Polynomial

theorem t5c_wronski (p : ℕ) [Fact p.Prime] (A B : (ZMod p)[X]) (hB : B ≠ 0)
    (hW : derivative A * B = A * derivative B) (hAd : A.natDegree ≤ p) (hBd : B.natDegree ≤ p)
    (hH : (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B))).natDegree) = p) :
    ∀ i, 0 < i → i < p → A.coeff i = 0 ∧ B.coeff i = 0 := by
  have hpp : p.Prime := Fact.out
  set x := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A /
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B with hx
  have hnd : x.num * B = A * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hB).2 rfl
  have hn : x.num ∣ A := RatFunc.num_div_dvd A hB
  have hd : x.denom ∣ B := RatFunc.denom_div_dvd A B
  have hd0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  obtain ⟨k, hAk, hBk, hk0⟩ : ∃ k : (ZMod p)[X], A = x.num * k ∧ B = x.denom * k ∧
      k.natDegree = 0 := by
    rcases max_choice x.num.natDegree x.denom.natDegree with h | h
    · rw [h] at hH
      obtain ⟨k, hk⟩ := hn
      have hn0 : x.num ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hH; exact hpp.ne_zero hH.symm
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hk
        rw [hk, zero_mul] at hnd
        exact hn0 ((mul_eq_zero.1 hnd).resolve_right hB)
      have hdeg := congrArg natDegree hk
      rw [natDegree_mul hn0 hk0] at hdeg
      refine ⟨k, hk, ?_, by omega⟩
      rw [hk] at hnd
      apply mul_left_cancel₀ hn0
      rw [hnd]; ring
    · rw [h] at hH
      obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hB hk
      have hdeg := congrArg natDegree hk
      rw [natDegree_mul hd0 hk0] at hdeg
      refine ⟨k, ?_, hk, by omega⟩
      rw [hk] at hnd
      apply mul_right_cancel₀ hd0
      rw [← hnd]; ring
  have hkne : k ≠ 0 := by rintro rfl; rw [mul_zero] at hBk; exact hB hBk
  have hku : IsUnit k := isUnit_iff_degree_eq_zero.2 ((degree_eq_iff_natDegree_eq hkne).2 hk0)
  have hcop : IsCoprime A B := by
    rw [hAk, hBk]; exact (isCoprime_mul_unit_right hku _ _).2 (RatFunc.isCoprime_num_denom x)
  have hder : ∀ P : (ZMod p)[X], P ∣ derivative P → derivative P = 0 := by
    intro P hP
    by_cases h0 : P.natDegree = 0
    · exact derivative_of_natDegree_zero h0
    · exact eq_zero_of_dvd_of_natDegree_lt hP (natDegree_derivative_lt h0)
  have hA' : derivative A = 0 :=
    hder A (hcop.dvd_of_dvd_mul_right ⟨derivative B, hW⟩)
  have hB' : derivative B = 0 :=
    hder B (hcop.symm.dvd_of_dvd_mul_right ⟨derivative A, by rw [mul_comm, ← hW, mul_comm]⟩)
  intro i hi0 hip
  have hc : ∀ P : (ZMod p)[X], derivative P = 0 → P.coeff i = 0 := by
    intro P hP
    have := congrArg (fun Q => coeff Q (i - 1)) hP
    simp only [coeff_derivative, coeff_zero] at this
    have e : i - 1 + 1 = i := by omega
    have hi : ((i - 1 : ℕ) : ZMod p) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, e, Ne, ZMod.natCast_eq_zero_iff]
      intro hdv
      exact absurd (Nat.le_of_dvd hi0 hdv) (by omega)
    rw [e] at this
    exact (mul_eq_zero.1 this).resolve_right hi
  exact ⟨hc A hA', hc B hB'⟩

theorem t5c_nonsquare (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a b e : ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (he : e ≠ 0) (E : (ZMod p)[X]) :
    (X ^ 3 + C a * X ^ 2 + C b * X) * E ^ 2 ≠
      C (e ^ 2) * ((-X ^ p) ^ 3 + C a * (-X ^ p) ^ 2 + C b * (-X ^ p)) := by
  intro hEq
  have hpp : p.Prime := Fact.out
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  obtain ⟨m, hm⟩ := hpp.odd_of_ne_two (by omega)
  have hfrob : (X ^ 3 - C a * X ^ 2 + C b * X : (ZMod p)[X]) ^ p =
      (X ^ p) ^ 3 - C a * (X ^ p) ^ 2 + C b * X ^ p := by
    rw [← ZMod.expand_card]
    simp [map_sub, map_add, map_mul, map_pow, expand_X, expand_C]
  have hR : ((-X ^ p) ^ 3 + C a * (-X ^ p) ^ 2 + C b * (-X ^ p) : (ZMod p)[X]) =
      -((X ^ 3 - C a * X ^ 2 + C b * X) * ((X ^ 3 - C a * X ^ 2 + C b * X) ^ m) ^ 2) := by
    have hpm : (X ^ 3 - C a * X ^ 2 + C b * X : (ZMod p)[X]) ^ p =
        (X ^ 3 - C a * X ^ 2 + C b * X) * ((X ^ 3 - C a * X ^ 2 + C b * X) ^ m) ^ 2 := by
      have aux : ∀ (Y : (ZMod p)[X]) (n : ℕ), n = 2 * m + 1 → Y ^ n = Y * (Y ^ m) ^ 2 := by
        intro Y n hn; subst hn; ring
      exact aux _ p hm
    rw [← hpm, hfrob]; ring
  rw [hR, C_pow] at hEq
  set h : (ZMod p)[X] := X ^ 3 - C a * X ^ 2 + C b * X with hh
  set c : (ZMod p)[X] := X ^ 3 + C a * X ^ 2 + C b * X with hc
  have h0 : h ≠ 0 := by
    intro H
    have := congrArg (fun P => coeff P 3) H
    simp [hh, coeff_X_pow] at this
  have hW0 : C e * h ^ m ≠ 0 := mul_ne_zero (by simpa using he) (pow_ne_zero _ h0)
  have key : (c * E) ^ 2 = (-(c * h)) * (C e * h ^ m) ^ 2 := by
    linear_combination c * hEq
  obtain ⟨T, hT⟩ : C e * h ^ m ∣ c * E :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 ⟨-(c * h), by rw [key]; ring⟩
  have hT2 : T ^ 2 = C (-1) * X ^ 6 + C (a ^ 2 - 2 * b) * X ^ 4 + C (-b ^ 2) * X ^ 2 := by
    have h1 : T ^ 2 * (C e * h ^ m) ^ 2 = (-(c * h)) * (C e * h ^ m) ^ 2 := by
      rw [← key, hT]; ring
    have h2 := mul_right_cancel₀ (pow_ne_zero 2 hW0) h1
    rw [h2, hc, hh]
    simp only [map_neg, map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  have hdeg : T.natDegree < 4 := by
    have h1 : (T ^ 2).natDegree ≤ 6 := by
      rw [hT2]; compute_degree
    rw [natDegree_pow] at h1
    omega
  have hTe : T = C (T.coeff 0) + C (T.coeff 1) * X + C (T.coeff 2) * X ^ 2 +
      C (T.coeff 3) * X ^ 3 := by
    conv_lhs => rw [T.as_sum_range' 4 hdeg]
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]
  set t0 := T.coeff 0
  set t1 := T.coeff 1
  set t2 := T.coeff 2
  set t3 := T.coeff 3
  have hsq : T ^ 2 = C (t0 ^ 2) + C (2 * t0 * t1) * X + C (t1 ^ 2 + 2 * t0 * t2) * X ^ 2 +
      C (2 * t1 * t2 + 2 * t0 * t3) * X ^ 3 + C (t2 ^ 2 + 2 * t1 * t3) * X ^ 4 +
      C (2 * t2 * t3) * X ^ 5 + C (t3 ^ 2) * X ^ 6 := by
    rw [hTe]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hsq] at hT2
  have cf : ∀ k : ℕ, coeff (C (t0 ^ 2) + C (2 * t0 * t1) * X + C (t1 ^ 2 + 2 * t0 * t2) * X ^ 2 +
      C (2 * t1 * t2 + 2 * t0 * t3) * X ^ 3 + C (t2 ^ 2 + 2 * t1 * t3) * X ^ 4 +
      C (2 * t2 * t3) * X ^ 5 + C (t3 ^ 2) * X ^ 6) k =
      coeff (C (-1) * X ^ 6 + C (a ^ 2 - 2 * b) * X ^ 4 + C (-b ^ 2) * X ^ 2) k := by
    intro k; rw [hT2]
  have e0 := cf 0
  have e2 := cf 2
  have e3 := cf 3
  have e4 := cf 4
  have e6 := cf 6
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at e0 e2 e3 e4 e6
  simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at e0 e2 e3 e4 e6
  have ht0 : t0 = 0 := (pow_eq_zero_iff two_ne_zero).1 e0
  rw [ht0] at e2 e3
  have ht1 : t1 ≠ 0 := by
    intro h1
    rw [h1] at e2
    have : b ^ 2 = 0 := by linear_combination e2
    exact hb ((pow_eq_zero_iff two_ne_zero).1 this)
  have ht2 : t2 = 0 := by
    have : 2 * t1 * t2 = 0 := by linear_combination e3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero hp2 ht1)
    · exact h
  rw [ht2] at e4
  have hfin : a ^ 2 * (a ^ 2 - 4 * b) = 0 := by
    linear_combination (-(a ^ 2 - 2 * b) - 2 * t1 * t3) * e4 + 4 * t3 ^ 2 * e2 - 4 * b ^ 2 * e6
  exact mul_ne_zero (pow_ne_zero 2 ha) hab hfin

end

/-! ===== PC_G13.lean ===== -/
section


open Polynomial

theorem t5cG13_rcoeff {R : Type*} [CommRing R] (p : ℕ) (c : ℕ → R) (j : ℕ) :
    (∑ i ∈ range (p + 1), C (c i) * X ^ (p - i)).coeff j = if j ≤ p then c (p - j) else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single (p - j)]
    · rw [if_pos (by omega)]
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      rw [if_neg (by omega)]
    · intro h
      simp only [Finset.mem_range] at h
      omega
  · apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [if_neg (by omega)]

theorem t5c_s3 {K : Type*} [Field K] (p : ℕ) (hp : 1 ≤ p) (b : K) (hb : b ≠ 0) (A B : K[X])
    (hB : B ≠ 0) (hAB : IsCoprime A B) (hdeg : max A.natDegree B.natDegree = p) (hA0 : A.coeff 0 = 0)
    (hsym : (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)) * A =
        C b * (∑ i ∈ range (p + 1), C (B.coeff i * b ^ i) * X ^ (p - i)) * B) :
    A.natDegree = p ∧ B.natDegree < p ∧ ∃ κ : K, κ ≠ 0 ∧
      (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)) = C κ * B ∧ κ ^ 2 = b ^ (p + 1) := by
  have cRA : ∀ j, (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)).coeff j =
      if j ≤ p then A.coeff (p - j) * b ^ (p - j) else 0 :=
    fun j => t5cG13_rcoeff p (fun i => A.coeff i * b ^ i) j
  have cRB : ∀ j, (∑ i ∈ range (p + 1), C (B.coeff i * b ^ i) * X ^ (p - i)).coeff j =
      if j ≤ p then B.coeff (p - j) * b ^ (p - j) else 0 :=
    fun j => t5cG13_rcoeff p (fun i => B.coeff i * b ^ i) j
  set RA := (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)) with hRA
  set RB := (∑ i ∈ range (p + 1), C (B.coeff i * b ^ i) * X ^ (p - i)) with hRB
  have hB0 : B.coeff 0 ≠ 0 := by
    intro h
    have h1 : X ∣ A := X_dvd_iff.mpr hA0
    have h2 : X ∣ B := X_dvd_iff.mpr h
    exact not_isUnit_X (hAB.isUnit_of_dvd' h1 h2)
  have hRBp : RB.coeff p = B.coeff 0 := by
    rw [cRB, if_pos le_rfl, Nat.sub_self, pow_zero, mul_one]
  have hRB0 : RB ≠ 0 := fun h => hB0 (by rw [← hRBp, h, coeff_zero])
  have hRBd : RB.natDegree = p := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [cRB, if_neg (by omega)]
    · exact le_natDegree_of_ne_zero (by rw [hRBp]; exact hB0)
  have hRAd : RA.natDegree < p := by
    have : RA.natDegree ≤ p - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [cRA]
      split_ifs with h
      · rw [show p - N = 0 by omega, hA0, zero_mul]
      · rfl
    omega
  have hA : A ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsym
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hb) hRB0) hB hsym.symm
  obtain ⟨h, hh⟩ : A ∣ C b * RB := hAB.dvd_of_dvd_mul_right ⟨RA, by rw [← hsym]; ring⟩
  have hRAh : RA = h * B := by
    apply mul_left_cancel₀ hA
    calc A * RA = RA * A := by ring
      _ = C b * RB * B := hsym
      _ = A * h * B := by rw [hh]
      _ = A * (h * B) := by ring
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hh
    exact mul_ne_zero (C_ne_zero.mpr hb) hRB0 hh
  have hBd : B.natDegree < p := by
    by_contra hc
    have hBp : B.natDegree = p := by
      have := le_max_right A.natDegree B.natDegree
      omega
    have := natDegree_mul hh0 hB
    rw [← hRAh] at this
    omega
  have hAd : A.natDegree = p := by omega
  have hhd : h.natDegree = 0 := by
    have := natDegree_mul hA hh0
    rw [← hh, natDegree_C_mul hb, hRBd] at this
    omega
  set κ := h.coeff 0 with hκ
  have hhC : h = C κ := eq_C_of_natDegree_eq_zero hhd
  have hκ0 : κ ≠ 0 := by
    intro h0
    apply hh0
    rw [hhC, h0, C_0]
  refine ⟨hAd, hBd, κ, hκ0, by rw [hRAh, hhC], ?_⟩
  have e1 : A.coeff p * b ^ p = κ * B.coeff 0 := by
    have := congrArg (fun q => q.coeff 0) hRAh
    rw [cRA, if_pos (Nat.zero_le _), Nat.sub_zero, hhC, coeff_C_mul] at this
    exact this
  have e2 : b * B.coeff 0 = A.coeff p * κ := by
    have := congrArg (fun q => q.coeff p) hh
    rw [coeff_C_mul, hRBp, hhC, coeff_mul_C] at this
    exact this
  have e3 : (κ ^ 2 - b ^ (p + 1)) * B.coeff 0 = 0 := by
    linear_combination (-κ) * e1 - b ^ p * e2
  rcases mul_eq_zero.mp e3 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 hB0


theorem t5cG13_nonsquare (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a b e : ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (he : e ≠ 0) (E : (ZMod p)[X]) :
    (X ^ 3 + C a * X ^ 2 + C b * X) * E ^ 2 ≠
      C (e ^ 2) * ((-X ^ p) ^ 3 + C a * (-X ^ p) ^ 2 + C b * (-X ^ p)) := by
  intro hEq
  have hpp : p.Prime := Fact.out
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  obtain ⟨m, hm⟩ := hpp.odd_of_ne_two (by omega)
  have hfrob : (X ^ 3 - C a * X ^ 2 + C b * X : (ZMod p)[X]) ^ p =
      (X ^ p) ^ 3 - C a * (X ^ p) ^ 2 + C b * X ^ p := by
    rw [← ZMod.expand_card]
    simp [map_sub, map_add, map_mul, map_pow, expand_X, expand_C]
  have hR : ((-X ^ p) ^ 3 + C a * (-X ^ p) ^ 2 + C b * (-X ^ p) : (ZMod p)[X]) =
      -((X ^ 3 - C a * X ^ 2 + C b * X) * ((X ^ 3 - C a * X ^ 2 + C b * X) ^ m) ^ 2) := by
    have hpm : (X ^ 3 - C a * X ^ 2 + C b * X : (ZMod p)[X]) ^ p =
        (X ^ 3 - C a * X ^ 2 + C b * X) * ((X ^ 3 - C a * X ^ 2 + C b * X) ^ m) ^ 2 := by
      have aux : ∀ (Y : (ZMod p)[X]) (n : ℕ), n = 2 * m + 1 → Y ^ n = Y * (Y ^ m) ^ 2 := by
        intro Y n hn; subst hn; ring
      exact aux _ p hm
    rw [← hpm, hfrob]; ring
  rw [hR, C_pow] at hEq
  set h : (ZMod p)[X] := X ^ 3 - C a * X ^ 2 + C b * X with hh
  set c : (ZMod p)[X] := X ^ 3 + C a * X ^ 2 + C b * X with hc
  have h0 : h ≠ 0 := by
    intro H
    have := congrArg (fun P => coeff P 3) H
    simp [hh, coeff_X_pow] at this
  have hW0 : C e * h ^ m ≠ 0 := mul_ne_zero (by simpa using he) (pow_ne_zero _ h0)
  have key : (c * E) ^ 2 = (-(c * h)) * (C e * h ^ m) ^ 2 := by
    linear_combination c * hEq
  obtain ⟨T, hT⟩ : C e * h ^ m ∣ c * E :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 ⟨-(c * h), by rw [key]; ring⟩
  have hT2 : T ^ 2 = C (-1) * X ^ 6 + C (a ^ 2 - 2 * b) * X ^ 4 + C (-b ^ 2) * X ^ 2 := by
    have h1 : T ^ 2 * (C e * h ^ m) ^ 2 = (-(c * h)) * (C e * h ^ m) ^ 2 := by
      rw [← key, hT]; ring
    have h2 := mul_right_cancel₀ (pow_ne_zero 2 hW0) h1
    rw [h2, hc, hh]
    simp only [map_neg, map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  have hdeg : T.natDegree < 4 := by
    have h1 : (T ^ 2).natDegree ≤ 6 := by
      rw [hT2]; compute_degree
    rw [natDegree_pow] at h1
    omega
  have hTe : T = C (T.coeff 0) + C (T.coeff 1) * X + C (T.coeff 2) * X ^ 2 +
      C (T.coeff 3) * X ^ 3 := by
    conv_lhs => rw [T.as_sum_range' 4 hdeg]
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]
  set t0 := T.coeff 0
  set t1 := T.coeff 1
  set t2 := T.coeff 2
  set t3 := T.coeff 3
  have hsq : T ^ 2 = C (t0 ^ 2) + C (2 * t0 * t1) * X + C (t1 ^ 2 + 2 * t0 * t2) * X ^ 2 +
      C (2 * t1 * t2 + 2 * t0 * t3) * X ^ 3 + C (t2 ^ 2 + 2 * t1 * t3) * X ^ 4 +
      C (2 * t2 * t3) * X ^ 5 + C (t3 ^ 2) * X ^ 6 := by
    rw [hTe]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hsq] at hT2
  have cf : ∀ k : ℕ, coeff (C (t0 ^ 2) + C (2 * t0 * t1) * X + C (t1 ^ 2 + 2 * t0 * t2) * X ^ 2 +
      C (2 * t1 * t2 + 2 * t0 * t3) * X ^ 3 + C (t2 ^ 2 + 2 * t1 * t3) * X ^ 4 +
      C (2 * t2 * t3) * X ^ 5 + C (t3 ^ 2) * X ^ 6) k =
      coeff (C (-1) * X ^ 6 + C (a ^ 2 - 2 * b) * X ^ 4 + C (-b ^ 2) * X ^ 2) k := by
    intro k; rw [hT2]
  have e0 := cf 0
  have e2 := cf 2
  have e3 := cf 3
  have e4 := cf 4
  have e6 := cf 6
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at e0 e2 e3 e4 e6
  simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at e0 e2 e3 e4 e6
  have ht0 : t0 = 0 := (pow_eq_zero_iff two_ne_zero).1 e0
  rw [ht0] at e2 e3
  have ht1 : t1 ≠ 0 := by
    intro h1
    rw [h1] at e2
    have : b ^ 2 = 0 := by linear_combination e2
    exact hb ((pow_eq_zero_iff two_ne_zero).1 this)
  have ht2 : t2 = 0 := by
    have : 2 * t1 * t2 = 0 := by linear_combination e3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero hp2 ht1)
    · exact h
  rw [ht2] at e4
  have hfin : a ^ 2 * (a ^ 2 - 4 * b) = 0 := by
    linear_combination (-(a ^ 2 - 2 * b) - 2 * t1 * t3) * e4 + 4 * t3 ^ 2 * e2 - 4 * b ^ 2 * e6
  exact mul_ne_zero (pow_ne_zero 2 ha) hab hfin

theorem t5cG13_dvd (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem t5cG13_unit (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]

theorem t5cG13_four (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) : (4 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem t5c_s5 (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (b : ℤ_[p]) (hb : IsUnit b)
    (h16 : IsUnit (4 ^ 2 - 4 * b)) (πZ : ℤ_[p]) (hπ0 : πZ ≠ 0) (hπp : πZ ∣ (p : ℤ_[p]))
    (A B : ℤ_[p][X]) (κ : ℤ_[p]) (hAd : A.natDegree ≤ p) (hA0 : A.coeff 0 = 0)
    (hAp : IsUnit (A.coeff p)) (hAi : ∀ i, 0 < i → i < p → (p : ℤ_[p]) ∣ A.coeff i)
    (hκB : C κ * B = (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)))
    (hκ2 : κ ^ 2 = b ^ (p + 1)) (hκu : IsUnit κ) (hB0 : IsUnit (B.coeff 0))
    (hBi : ∀ i, 0 < i → (p : ℤ_[p]) ∣ B.coeff i)
    (hdgl : (derivative A * B - A * derivative B) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C b * X) =
        C (πZ ^ 2) * A * B * (A ^ 2 + C 4 * A * B + C b * B ^ 2)) :
    (p : ℤ_[p]) ∣ κ - b ^ p := by
  have cRA : ∀ j, (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)).coeff j =
      if j ≤ p then A.coeff (p - j) * b ^ (p - j) else 0 :=
    fun j => t5cG13_rcoeff p (fun i => A.coeff i * b ^ i) j
  have hAbar : A.map PadicInt.toZMod = C (PadicInt.toZMod (A.coeff p)) * X ^ p := by
    ext n
    rw [coeff_map, coeff_C_mul_X_pow]
    split_ifs with hn
    · rw [hn]
    · rcases Nat.lt_or_gt_of_ne hn with h | h
      · rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0, hA0, map_zero]
        · exact (t5cG13_dvd p _).mp (hAi n h0 h)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hBbar : B.map PadicInt.toZMod = C (PadicInt.toZMod (B.coeff 0)) := by
    ext n
    rw [coeff_map, coeff_C]
    split_ifs with hn
    · rw [hn]
    · exact (t5cG13_dvd p _).mp (hBi n (by omega))
  have hW0 : (derivative A * B - A * derivative B).map PadicInt.toZMod = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map,
      ← derivative_map, hAbar, hBbar, derivative_C_mul_X_pow, derivative_C]
    simp
  obtain ⟨E, hE⟩ : C (p : ℤ_[p]) ∣ (derivative A * B - A * derivative B) :=
    (C_dvd_iff_dvd_coeff _ _).mpr fun i =>
      (t5cG13_dvd p _).mpr (by rw [← coeff_map, hW0, coeff_zero])
  obtain ⟨t, ht⟩ := hπp
  have hZ : (C t * E) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C b * X) =
      A * B * (A ^ 2 + C 4 * A * B + C b * B ^ 2) := by
    have hWE : derivative A * B - A * derivative B = C πZ * (C t * E) := by
      rw [hE, ht, C_mul]; ring
    rw [hWE, C_pow] at hdgl
    have h1 : (C πZ) ^ 2 * ((C t * E) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C b * X) -
        A * B * (A ^ 2 + C 4 * A * B + C b * B ^ 2)) = 0 := by
      linear_combination hdgl
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (pow_ne_zero 2 (C_ne_zero.mpr hπ0))
    · exact sub_eq_zero.mp h
  have hmap := congrArg (Polynomial.map PadicInt.toZMod) hZ
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, map_ofNat, Polynomial.map_ofNat, hAbar, hBbar] at hmap
  set φ := (PadicInt.toZMod : ℤ_[p] →+* ZMod p) with hφ
  have hb' : φ b ≠ 0 := (t5cG13_unit p b).mp hb
  have hB0' : φ (B.coeff 0) ≠ 0 := (t5cG13_unit p _).mp hB0
  have hcoef : φ κ * φ (B.coeff 0) = φ (A.coeff p) * φ b := by
    have := congrArg (fun q => q.coeff 0) hκB
    simp only [coeff_C_mul, cRA, if_pos (Nat.zero_le p), Nat.sub_zero] at this
    have := congrArg φ this
    rw [map_mul, map_mul, map_pow, ZMod.pow_card] at this
    exact this
  rw [t5cG13_dvd, map_sub, map_pow, sub_eq_zero, ZMod.pow_card]
  have hκsq : φ κ ^ 2 = φ b ^ 2 := by
    have := congrArg φ hκ2
    rw [map_pow, map_pow, pow_succ (φ b) p, ZMod.pow_card] at this
    linear_combination this
  have hfac : (φ κ - φ b) * (φ κ + φ b) = 0 := by linear_combination hκsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  exfalso
  have h2 : φ b * (φ (A.coeff p) + φ (B.coeff 0)) = 0 := by
    linear_combination -hcoef + φ (B.coeff 0) * h
  have hap : φ (A.coeff p) = -φ (B.coeff 0) := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hb'
    · linear_combination h3
  have h16' : (4 : ZMod p) ^ 2 - 4 * φ b ≠ 0 := by
    have := (t5cG13_unit p _).mp h16
    simpa [map_sub, map_pow, map_mul, map_ofNat] using this
  apply t5cG13_nonsquare p (by omega) 4 (φ b) (φ (B.coeff 0) ^ 2) (t5cG13_four p hp) hb' h16'
    (pow_ne_zero 2 hB0') ((C t * E).map φ)
  rw [hap] at hmap
  simp only [map_neg, map_pow, Polynomial.map_mul, Polynomial.map_C, map_ofNat] at hmap ⊢
  linear_combination hmap


theorem t5cG13_inj (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := fun x y h =>
  PadicInt.ext (by simpa only [PadicInt.algebraMap_apply] using h)

theorem t5cG13_primitive (p : ℕ) [Fact p.Prime] (A B : ℚ_[p][X]) (hAB : ¬(A = 0 ∧ B = 0)) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ ∃ A' B' : ℤ_[p][X], A'.map (algebraMap ℤ_[p] ℚ_[p]) = C c * A ∧
      B'.map (algebraMap ℤ_[p] ℚ_[p]) = C c * B ∧
      (A'.map PadicInt.toZMod ≠ 0 ∨ B'.map PadicInt.toZMod ≠ 0) := by
  classical
  have hne : (A.support ∪ B.support).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Polynomial.support_eq_empty,
      Polynomial.support_eq_empty] at h
    exact hAB h
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ (fun i => max ‖A.coeff i‖ ‖B.coeff i‖) hne
  have hg0 : 0 ≤ max ‖A.coeff i0‖ ‖B.coeff i0‖ := le_max_of_le_left (norm_nonneg _)
  have hle : ∀ i, ‖A.coeff i‖ ≤ max ‖A.coeff i0‖ ‖B.coeff i0‖ ∧
      ‖B.coeff i‖ ≤ max ‖A.coeff i0‖ ‖B.coeff i0‖ := by
    intro i
    by_cases hi : i ∈ A.support ∪ B.support
    · have := hmax i hi
      exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
    · simp only [Finset.mem_union, Polynomial.mem_support_iff, not_or, not_not] at hi
      rw [hi.1, hi.2, norm_zero]; exact ⟨hg0, hg0⟩
  simp only [Finset.mem_union, Polynomial.mem_support_iff] at hi0
  obtain ⟨z, hz0, hzn, hzc⟩ : ∃ z : ℚ_[p], z ≠ 0 ∧ ‖z‖ = max ‖A.coeff i0‖ ‖B.coeff i0‖ ∧
      (z = A.coeff i0 ∨ z = B.coeff i0) := by
    rcases le_total ‖B.coeff i0‖ ‖A.coeff i0‖ with h | h
    · refine ⟨A.coeff i0, ?_, (max_eq_left h).symm, Or.inl rfl⟩
      intro h0
      rw [h0, norm_zero] at h
      have hb : B.coeff i0 = 0 := norm_le_zero_iff.mp h
      tauto
    · refine ⟨B.coeff i0, ?_, (max_eq_right h).symm, Or.inr rfl⟩
      intro h0
      rw [h0, norm_zero] at h
      have ha : A.coeff i0 = 0 := norm_le_zero_iff.mp h
      tauto
  have hlift : ∀ Q : ℚ_[p][X], (∀ i, ‖Q.coeff i‖ ≤ ‖z‖) →
      ∃ Q' : ℤ_[p][X], Q'.map (algebraMap ℤ_[p] ℚ_[p]) = C z⁻¹ * Q := by
    intro Q hQ
    have : C z⁻¹ * Q ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_C_mul]
      have hn : ‖z⁻¹ * Q.coeff n‖ ≤ 1 := by
        rw [norm_mul, norm_inv]
        exact inv_mul_le_one_of_le₀ (hQ n) (norm_nonneg _)
      exact ⟨⟨_, hn⟩, rfl⟩
    exact (Polynomial.mem_lifts _).mp this
  obtain ⟨A', hA'⟩ := hlift A (fun i => hzn ▸ (hle i).1)
  obtain ⟨B', hB'⟩ := hlift B (fun i => hzn ▸ (hle i).2)
  refine ⟨z⁻¹, inv_ne_zero hz0, A', B', hA', hB', ?_⟩
  have key : ∀ (Q : ℚ_[p][X]) (Q' : ℤ_[p][X]), Q'.map (algebraMap ℤ_[p] ℚ_[p]) = C z⁻¹ * Q →
      z = Q.coeff i0 → Q'.map PadicInt.toZMod ≠ 0 := by
    intro Q Q' hQ' hzQ h0
    have h1 := congrArg (fun R => R.coeff i0) hQ'
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h1
    rw [← hzQ, inv_mul_cancel₀ hz0] at h1
    have h2 : Q'.coeff i0 = 1 := t5cG13_inj p (by rw [h1, map_one])
    have h3 := congrArg (fun R => R.coeff i0) h0
    simp only [Polynomial.coeff_map, h2, map_one, Polynomial.coeff_zero] at h3
    exact one_ne_zero h3
  rcases hzc with h | h
  · exact Or.inl (key A A' hA' h)
  · exact Or.inr (key B B' hB' h)

theorem t5cG13_wronski (p : ℕ) [Fact p.Prime] (A B : (ZMod p)[X]) (hB : B ≠ 0)
    (hW : derivative A * B = A * derivative B) (hAd : A.natDegree ≤ p) (hBd : B.natDegree ≤ p)
    (hH : (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B))).natDegree) = p) :
    ∀ i, 0 < i → i < p → A.coeff i = 0 ∧ B.coeff i = 0 := by
  have hpp : p.Prime := Fact.out
  set x := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A /
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B with hx
  have hnd : x.num * B = A * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hB).2 rfl
  have hn : x.num ∣ A := RatFunc.num_div_dvd A hB
  have hd : x.denom ∣ B := RatFunc.denom_div_dvd A B
  have hd0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  obtain ⟨k, hAk, hBk, hk0⟩ : ∃ k : (ZMod p)[X], A = x.num * k ∧ B = x.denom * k ∧
      k.natDegree = 0 := by
    rcases max_choice x.num.natDegree x.denom.natDegree with h | h
    · rw [h] at hH
      obtain ⟨k, hk⟩ := hn
      have hn0 : x.num ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hH; exact hpp.ne_zero hH.symm
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hk
        rw [hk, zero_mul] at hnd
        exact hn0 ((mul_eq_zero.1 hnd).resolve_right hB)
      have hdeg := congrArg natDegree hk
      rw [natDegree_mul hn0 hk0] at hdeg
      refine ⟨k, hk, ?_, by omega⟩
      rw [hk] at hnd
      apply mul_left_cancel₀ hn0
      rw [hnd]; ring
    · rw [h] at hH
      obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hB hk
      have hdeg := congrArg natDegree hk
      rw [natDegree_mul hd0 hk0] at hdeg
      refine ⟨k, ?_, hk, by omega⟩
      rw [hk] at hnd
      apply mul_right_cancel₀ hd0
      rw [← hnd]; ring
  have hkne : k ≠ 0 := by rintro rfl; rw [mul_zero] at hBk; exact hB hBk
  have hku : IsUnit k := isUnit_iff_degree_eq_zero.2 ((degree_eq_iff_natDegree_eq hkne).2 hk0)
  have hcop : IsCoprime A B := by
    rw [hAk, hBk]; exact (isCoprime_mul_unit_right hku _ _).2 (RatFunc.isCoprime_num_denom x)
  have hder : ∀ P : (ZMod p)[X], P ∣ derivative P → derivative P = 0 := by
    intro P hP
    by_cases h0 : P.natDegree = 0
    · exact derivative_of_natDegree_zero h0
    · exact eq_zero_of_dvd_of_natDegree_lt hP (natDegree_derivative_lt h0)
  have hA' : derivative A = 0 :=
    hder A (hcop.dvd_of_dvd_mul_right ⟨derivative B, hW⟩)
  have hB' : derivative B = 0 :=
    hder B (hcop.symm.dvd_of_dvd_mul_right ⟨derivative A, by rw [mul_comm, ← hW, mul_comm]⟩)
  intro i hi0 hip
  have hc : ∀ P : (ZMod p)[X], derivative P = 0 → P.coeff i = 0 := by
    intro P hP
    have := congrArg (fun Q => coeff Q (i - 1)) hP
    simp only [coeff_derivative, coeff_zero] at this
    have e : i - 1 + 1 = i := by omega
    have hi : ((i - 1 : ℕ) : ZMod p) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, e, Ne, ZMod.natCast_eq_zero_iff]
      intro hdv
      exact absurd (Nat.le_of_dvd hi0 hdv) (by omega)
    rw [e] at this
    exact (mul_eq_zero.1 this).resolve_right hi
  exact ⟨hc A hA', hc B hB'⟩

theorem t5cG13_rmap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (b : R) (A : R[X]) :
    (∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)).map f =
      ∑ i ∈ range (p + 1), C ((A.map f).coeff i * (f b) ^ i) * X ^ (p - i) := by
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, coeff_map, map_mul, map_pow]

theorem t5cG13_rsmul {R : Type*} [CommRing R] (p : ℕ) (b c : R) (A : R[X]) :
    ∑ i ∈ range (p + 1), C ((C c * A).coeff i * b ^ i) * X ^ (p - i) =
      C c * ∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff_C_mul, map_mul]
  ring

theorem t5cG13_fne (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    (X ^ 3 + C 4 * X ^ 2 + C b * X : (ZMod p)[X]) ≠ 0 := by
  intro h
  have := congrArg (fun q => q.coeff 3) h
  simp [coeff_C_mul, coeff_X_pow] at this

theorem t5c_s4 (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (b : ℤ_[p]) (hb : IsUnit b) (πZ : ℤ_[p])
    (hπ : (p : ℤ_[p]) ∣ πZ) (A B : ℚ_[p][X]) (κ : ℚ_[p]) (hAB : IsCoprime A B) (hB : B ≠ 0)
    (hAd : A.natDegree = p) (hBd : B.natDegree < p) (hA0 : A.coeff 0 = 0) (hκ : κ ≠ 0)
    (hκB : (∑ i ∈ range (p + 1), C (A.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) = C κ * B)
    (hκ2 : κ ^ 2 = (algebraMap ℤ_[p] ℚ_[p] b) ^ (p + 1))
    (hdgl : (derivative A * B - A * derivative B) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X) =
        C ((algebraMap ℤ_[p] ℚ_[p] πZ) ^ 2) * A * B * (A ^ 2 + C 4 * A * B + C (algebraMap ℤ_[p] ℚ_[p] b) * B ^ 2))
    (hiv : ∃ A2 B2 : ℤ_[p][X], B2.map PadicInt.toZMod ≠ 0 ∧
      A2.map (algebraMap ℤ_[p] ℚ_[p]) * B = A * B2.map (algebraMap ℤ_[p] ℚ_[p]) ∧
      (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree) = p) :
    ∃ (A' B' : ℤ_[p][X]) (κ' : ℤ_[p]), A'.natDegree ≤ p ∧ A'.coeff 0 = 0 ∧ IsUnit (A'.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : ℤ_[p]) ∣ A'.coeff i) ∧
      C κ' * B' = (∑ i ∈ range (p + 1), C (A'.coeff i * b ^ i) * X ^ (p - i)) ∧
      κ' ^ 2 = b ^ (p + 1) ∧ IsUnit κ' ∧ IsUnit (B'.coeff 0) ∧ (∀ i, 0 < i → (p : ℤ_[p]) ∣ B'.coeff i) ∧
      (derivative A' * B' - A' * derivative B') ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C b * X) =
        C (πZ ^ 2) * A' * B' * (A' ^ 2 + C 4 * A' * B' + C b * B' ^ 2) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinj := t5cG13_inj p
  have hinjP : Function.Injective (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) :=
    Polynomial.map_injective _ hinj
  obtain ⟨c, hc, A', B', hA', hB', hprim⟩ :=
    t5cG13_primitive p A B (fun h => hB h.2)
  -- the constant κ is a p-adic unit
  have hbn : ‖algebraMap ℤ_[p] ℚ_[p] b‖ = 1 := by
    rw [PadicInt.algebraMap_apply, ← PadicInt.norm_def]
    exact PadicInt.isUnit_iff.mp hb
  have hκn : ‖κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by rw [← norm_pow, hκ2, norm_pow, hbn, one_pow]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h1
  set κZ : ℤ_[p] := ⟨κ, le_of_eq hκn⟩ with hκZdef
  have hκZ : algebraMap ℤ_[p] ℚ_[p] κZ = κ := by rw [PadicInt.algebraMap_apply]
  -- degrees
  have hA'd : A'.natDegree = p := by
    rw [← natDegree_map_eq_of_injective hinj A', hA', natDegree_C_mul hc, hAd]
  have hB'd : B'.natDegree < p := by
    rw [← natDegree_map_eq_of_injective hinj B', hB', natDegree_C_mul hc]
    exact hBd
  have hA'0 : A'.coeff 0 = 0 := by
    apply hinj
    rw [← coeff_map, hA', coeff_C_mul, hA0, mul_zero, map_zero]
  -- symmetry relation over Z_p
  have hsymZ : C κZ * B' = (∑ i ∈ range (p + 1), C (A'.coeff i * b ^ i) * X ^ (p - i)) := by
    apply hinjP
    rw [t5cG13_rmap, Polynomial.map_mul, Polynomial.map_C, hB', hA', t5cG13_rsmul, hκB, hκZ]
    ring
  have hκZ2 : κZ ^ 2 = b ^ (p + 1) := by
    apply hinj
    rw [map_pow, map_pow, hκZ, hκ2]
  have hκZu : IsUnit κZ := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    exact hκn
  -- differential equation over Z_p
  have hdglZ : (derivative A' * B' - A' * derivative B') ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C b * X) =
      C (πZ ^ 2) * A' * B' * (A' ^ 2 + C 4 * A' * B' + C b * B' ^ 2) := by
    apply hinjP
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, ← Polynomial.derivative_map, hA', hB', derivative_C_mul,
      map_pow, map_ofNat, Polynomial.map_ofNat]
    simp only [map_pow, map_ofNat] at hdgl
    linear_combination (C c) ^ 4 * hdgl
  -- reduction mod p
  obtain ⟨A2, B2, hB2, hcross, hH⟩ := hiv
  have hcrossZ : A2 * B' = A' * B2 := by
    apply hinjP
    rw [Polynomial.map_mul, Polynomial.map_mul, hA', hB']
    linear_combination C c * hcross
  have hcrossF := congrArg (Polynomial.map PadicInt.toZMod) hcrossZ
  rw [Polynomial.map_mul, Polynomial.map_mul] at hcrossF
  have hB'b : B'.map PadicInt.toZMod ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcrossF
    rcases mul_eq_zero.mp hcrossF.symm with h | h
    · rcases hprim with h' | h'
      · exact h' h
      · exact h' h0
    · exact hB2 h
  have hz : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A'.map PadicInt.toZMod) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B'.map PadicInt.toZMod) =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod) := by
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hB'b) (RatFunc.algebraMap_ne_zero hB2),
      ← map_mul, ← map_mul, hcrossF]
  have hH' := hH
  rw [← hz] at hH'
  have hdglF := congrArg (Polynomial.map PadicInt.toZMod) hdglZ
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, ← Polynomial.derivative_map, map_pow,
    (t5cG13_dvd p πZ).mp hπ] at hdglF
  have hWF : derivative (A'.map PadicInt.toZMod) * B'.map PadicInt.toZMod =
      A'.map PadicInt.toZMod * derivative (B'.map PadicInt.toZMod) := by
    have h1 : (derivative (A'.map PadicInt.toZMod) * B'.map PadicInt.toZMod -
        A'.map PadicInt.toZMod * derivative (B'.map PadicInt.toZMod)) ^ 2 *
        (X ^ 3 + C (PadicInt.toZMod 4) * X ^ 2 + C (PadicInt.toZMod b) * X) = 0 := by
      rw [hdglF]; simp
    rw [map_ofNat] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
    · exact absurd h (t5cG13_fne p _)
  have hw := t5cG13_wronski p _ _ hB'b hWF
    (natDegree_map_le.trans (le_of_eq hA'd)) (natDegree_map_le.trans hB'd.le) hH'
  have hAi : ∀ i, 0 < i → i < p → (p : ℤ_[p]) ∣ A'.coeff i := fun i h0 h1 =>
    (t5cG13_dvd p _).mpr (by rw [← coeff_map]; exact (hw i h0 h1).1)
  have hBi : ∀ i, 0 < i → (p : ℤ_[p]) ∣ B'.coeff i := by
    intro i h0
    rcases lt_or_ge i p with h1 | h1
    · exact (t5cG13_dvd p _).mpr (by rw [← coeff_map]; exact (hw i h0 h1).2)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
  have hB0 : IsUnit (B'.coeff 0) := by
    rw [t5cG13_unit]
    intro h0
    apply hB'b
    ext n
    rw [coeff_map, coeff_zero]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, h0]
    · exact (t5cG13_dvd p _).mp (hBi n hn)
  have hAp : IsUnit (A'.coeff p) := by
    rw [t5cG13_unit]
    intro h0
    have hA'z : A'.map PadicInt.toZMod = 0 := by
      ext n
      rw [coeff_map, coeff_zero]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, hA'0, map_zero]
      · rcases lt_trichotomy n p with h1 | h1 | h1
        · exact (t5cG13_dvd p _).mp (hAi n hn h1)
        · rw [h1, h0]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    rw [hA'z, map_zero, zero_div] at hH'
    simp at hH'
    exact hp0 hH'.symm
  exact ⟨A', B', κZ, le_of_eq hA'd, hA'0, hAp, hAi, hsymZ, hκZ2, hκZu, hB0, hBi, hdglZ⟩

theorem t5cG13_hdvd {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    RatFunc.num z * B = A * RatFunc.denom z :=
  (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hz

theorem t5cG13_hle {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree ≤ max A.natDegree B.natDegree := by
  have h := t5cG13_hdvd z A B hB hz
  have hc := RatFunc.isCoprime_num_denom z
  have hd : RatFunc.denom z ∣ B := by
    have : RatFunc.denom z ∣ RatFunc.num z * B := ⟨A, by rw [h]; ring⟩
    exact hc.symm.dvd_of_dvd_mul_left this
  have hdB : (RatFunc.denom z).natDegree ≤ B.natDegree := Polynomial.natDegree_le_of_dvd hd hB
  by_cases hA : A = 0
  · have : z = 0 := by rw [hz, hA]; simp
    subst this
    simp
  · have hn : RatFunc.num z ∣ A := by
      have : RatFunc.num z ∣ A * RatFunc.denom z := ⟨B, by rw [← h]⟩
      exact hc.dvd_of_dvd_mul_right this
    have := Polynomial.natDegree_le_of_dvd hn hA
    omega

theorem t5cG13_heq {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hAB : IsCoprime A B)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree = max A.natDegree B.natDegree := by
  apply le_antisymm (t5cG13_hle z A B hB hz)
  have h := t5cG13_hdvd z A B hB hz
  by_cases hA : A = 0
  · subst hA
    have hu : IsUnit B := isCoprime_zero_left.mp hAB
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp [this]
  · have hz0 : z ≠ 0 := by
      rw [hz]
      exact div_ne_zero ((RatFunc.algebraMap_ne_zero hA)) (RatFunc.algebraMap_ne_zero hB)
    have hn0 : RatFunc.num z ≠ 0 := RatFunc.num_ne_zero hz0
    have h1 : A ∣ RatFunc.num z := by
      have : A ∣ RatFunc.num z * B := ⟨RatFunc.denom z, h⟩
      exact hAB.dvd_of_dvd_mul_right this
    have h2 : B ∣ RatFunc.denom z := by
      have : B ∣ A * RatFunc.denom z := ⟨RatFunc.num z, by rw [← h]; ring⟩
      exact hAB.symm.dvd_of_dvd_mul_left this
    have := Polynomial.natDegree_le_of_dvd h1 hn0
    have := Polynomial.natDegree_le_of_dvd h2 (RatFunc.denom_ne_zero z)
    omega

theorem t5cG13_lin {K : Type*} [Field K] (a b : K) (P Q : K[X]) :
    (C a * P + C b * Q).natDegree ≤ max P.natDegree Q.natDegree := by
  have h1 := Polynomial.natDegree_C_mul_le a P
  have h2 := Polynomial.natDegree_C_mul_le b Q
  have h3 := Polynomial.natDegree_add_le (C a * P) (C b * Q)
  omega

theorem t5cG13_ht_mobius {K : Type*} [Field K] (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0)
    (z : RatFunc K) (hz : algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ ≠ 0) :
    (max (RatFunc.num ((algebraMap K (RatFunc K) α * z + algebraMap K (RatFunc K) β) / (algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ))).natDegree (RatFunc.denom ((algebraMap K (RatFunc K) α * z + algebraMap K (RatFunc K) β) / (algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ))).natDegree) =
      (max (RatFunc.num (z)).natDegree (RatFunc.denom (z)).natDegree) := by
  have hC : ∀ c : K, algebraMap K[X] (RatFunc K) (C c) = algebraMap K (RatFunc K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
  set A := RatFunc.num z with hA
  set B := RatFunc.denom z with hB
  have hB0 : B ≠ 0 := RatFunc.denom_ne_zero z
  have hBm : algebraMap K[X] (RatFunc K) B ≠ 0 := RatFunc.algebraMap_ne_zero hB0
  have hzAB : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B :=
    (RatFunc.num_div_denom z).symm
  set A' := C α * A + C β * B with hA'
  set B' := C γ * A + C δ * B with hB'
  have hmB' : algebraMap K[X] (RatFunc K) B' =
      (algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ) * algebraMap K[X] (RatFunc K) B := by
    rw [hzAB, hB']
    simp only [map_add, map_mul, hC]
    field_simp
  have hmA' : algebraMap K[X] (RatFunc K) A' =
      (algebraMap K (RatFunc K) α * z + algebraMap K (RatFunc K) β) * algebraMap K[X] (RatFunc K) B := by
    rw [hzAB, hA']
    simp only [map_add, map_mul, hC]
    field_simp
  have hB'0 : B' ≠ 0 := by
    intro h0
    have : algebraMap K[X] (RatFunc K) B' = 0 := by rw [h0, map_zero]
    rw [hmB'] at this
    exact mul_ne_zero hz hBm this
  have hw : (algebraMap K (RatFunc K) α * z + algebraMap K (RatFunc K) β) /
      (algebraMap K (RatFunc K) γ * z + algebraMap K (RatFunc K) δ) =
      algebraMap K[X] (RatFunc K) A' / algebraMap K[X] (RatFunc K) B' := by
    rw [hmA', hmB', mul_div_mul_right _ _ hBm]
  have hcop : IsCoprime A' B' := by
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    rw [← hA, ← hB] at huv
    set e := α * δ - β * γ with he
    have hinv : C e⁻¹ * C e = 1 := by rw [← C_mul, inv_mul_cancel₀ hdet, C_1]
    refine ⟨(u * C δ - v * C γ) * C e⁻¹, (-(u * C β) + v * C α) * C e⁻¹, ?_⟩
    have hCe : C e = C α * C δ - C β * C γ := by rw [he]; simp [C_mul, C_sub]
    rw [hA', hB']
    linear_combination (C e⁻¹ * C e) * huv + hinv - (C e⁻¹ * (u * A + v * B)) * hCe
  rw [hw, t5cG13_heq _ A' B' hB'0 hcop rfl]
  apply le_antisymm
  · exact max_le (t5cG13_lin α β A B) (t5cG13_lin γ δ A B)
  · set e := α * δ - β * γ with he
    have hinv : C e⁻¹ * C e = 1 := by rw [← C_mul, inv_mul_cancel₀ hdet, C_1]
    have hCe : C e = C α * C δ - C β * C γ := by rw [he]; simp [C_mul, C_sub]
    have hAe : A = C (δ * e⁻¹) * A' + C (-β * e⁻¹) * B' := by
      rw [hA', hB']; simp only [C_mul, C_neg]
      linear_combination (-A) * hinv + (C e⁻¹ * A) * hCe
    have hBe : B = C (-γ * e⁻¹) * A' + C (α * e⁻¹) * B' := by
      rw [hA', hB']; simp only [C_mul, C_neg]
      linear_combination (-B) * hinv + (C e⁻¹ * B) * hCe
    have h1 := t5cG13_lin (δ * e⁻¹) (-β * e⁻¹) A' B'
    have h2 := t5cG13_lin (-γ * e⁻¹) (α * e⁻¹) A' B'
    rw [← hAe] at h1
    rw [← hBe] at h2
    exact max_le h1 h2


theorem t5cG13_cop {K : Type*} [Field K] (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0) (A B : K[X])
    (hAB : IsCoprime A B) : IsCoprime (C α * A + C β * B) (C γ * A + C δ * B) := by
  obtain ⟨u, v, huv⟩ := hAB
  set e := α * δ - β * γ with he
  have hinv : C e⁻¹ * C e = 1 := by rw [← C_mul, inv_mul_cancel₀ hdet, C_1]
  refine ⟨(u * C δ - v * C γ) * C e⁻¹, (-(u * C β) + v * C α) * C e⁻¹, ?_⟩
  have hCe : C e = C α * C δ - C β * C γ := by rw [he]; simp [C_mul, C_sub]
  linear_combination (C e⁻¹ * C e) * huv + hinv - (C e⁻¹ * (u * A + v * B)) * hCe

theorem t5cG13_rlin {R : Type*} [CommRing R] (p : ℕ) (b α β : R) (A B : R[X]) :
    ∑ i ∈ range (p + 1), C ((C α * A + C β * B).coeff i * b ^ i) * X ^ (p - i) =
      C α * ∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i) +
        C β * ∑ i ∈ range (p + 1), C (B.coeff i * b ^ i) * X ^ (p - i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff_add, coeff_C_mul, map_mul, map_add]
  ring

theorem t5cG13_fneK {K : Type*} [Field K] (b : K) :
    (X ^ 3 + C 4 * X ^ 2 + C b * X : K[X]) ≠ 0 := by
  intro h
  have := congrArg (fun q => q.coeff 3) h
  simp [coeff_C_mul, coeff_X_pow] at this

theorem t5cG13_mob (p : ℕ) [Fact p.Prime] (b πZ α β γ δ : ℤ_[p]) (a' b' c' d' : ℚ_[p])
    (ha : algebraMap ℤ_[p] ℚ_[p] α = a') (hb' : algebraMap ℤ_[p] ℚ_[p] β = b')
    (hc : algebraMap ℤ_[p] ℚ_[p] γ = c') (hd : algebraMap ℤ_[p] ℚ_[p] δ = d')
    (hdet : IsUnit (α * δ - β * γ)) (A0 B0 A1 B1 : ℚ_[p][X])
    (hA1 : A1 = C a' * A0 + C b' * B0) (hB1 : B1 = C c' * A0 + C d' * B0)
    (hcop : IsCoprime A0 B0) (hdeg : max A0.natDegree B0.natDegree = p)
    (hdgl : (derivative A0 * B0 - A0 * derivative B0) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X) =
        C ((algebraMap ℤ_[p] ℚ_[p] (πZ)) ^ 2) * A0 * B0 * (A0 ^ 2 + C 4 * A0 * B0 + C (algebraMap ℤ_[p] ℚ_[p] b) * B0 ^ 2))
    (hF : A1 * B1 * (A1 ^ 2 + C 4 * A1 * B1 + C (algebraMap ℤ_[p] ℚ_[p] b) * B1 ^ 2) =
        C (a' * d' - b' * c') ^ 2 * (A0 * B0 * (A0 ^ 2 + C 4 * A0 * B0 + C (algebraMap ℤ_[p] ℚ_[p] b) * B0 ^ 2)))
    (hS : (∑ i ∈ range (p + 1), C (A1.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * A1 =
        C (algebraMap ℤ_[p] ℚ_[p] b) * (∑ i ∈ range (p + 1), C (B1.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * B1)
    (hiv : ∃ A2 B2 : ℤ_[p][X], B2.map PadicInt.toZMod ≠ 0 ∧
        A2.map (algebraMap ℤ_[p] ℚ_[p]) * B0 = A0 * B2.map (algebraMap ℤ_[p] ℚ_[p]) ∧
        (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree) = p) :
    (B1 ≠ 0 ∧ IsCoprime A1 B1 ∧ max A1.natDegree B1.natDegree = p ∧
      (derivative A1 * B1 - A1 * derivative B1) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X) =
        C ((algebraMap ℤ_[p] ℚ_[p] (πZ)) ^ 2) * A1 * B1 * (A1 ^ 2 + C 4 * A1 * B1 + C (algebraMap ℤ_[p] ℚ_[p] b) * B1 ^ 2) ∧
      (∑ i ∈ range (p + 1), C (A1.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * A1 =
        C (algebraMap ℤ_[p] ℚ_[p] b) * (∑ i ∈ range (p + 1), C (B1.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * B1 ∧
      ∃ A2 B2 : ℤ_[p][X], B2.map PadicInt.toZMod ≠ 0 ∧
        A2.map (algebraMap ℤ_[p] ℚ_[p]) * B1 = A1 * B2.map (algebraMap ℤ_[p] ℚ_[p]) ∧
        (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree) = p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hD : a' * d' - b' * c' ≠ 0 := by
    rw [← ha, ← hb', ← hc, ← hd, ← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero_iff _ (t5cG13_inj p)).mpr hdet.ne_zero
  have hcop1 : IsCoprime A1 B1 := by
    rw [hA1, hB1]; exact t5cG13_cop a' b' c' d' hD A0 B0 hcop
  have hdeg1 : max A1.natDegree B1.natDegree = p := by
    refine Eq.trans ?_ hdeg
    apply le_antisymm
    · rw [hA1, hB1]; exact max_le (t5cG13_lin a' b' A0 B0) (t5cG13_lin c' d' A0 B0)
    · set e := a' * d' - b' * c' with he
      have hinv : C e⁻¹ * C e = 1 := by rw [← C_mul, inv_mul_cancel₀ hD, C_1]
      have hCe : C e = C a' * C d' - C b' * C c' := by rw [he]; simp [C_mul, C_sub]
      have hAe : A0 = C (d' * e⁻¹) * A1 + C (-b' * e⁻¹) * B1 := by
        rw [hA1, hB1]; simp only [C_mul, C_neg]
        linear_combination (-A0) * hinv + (C e⁻¹ * A0) * hCe
      have hBe : B0 = C (-c' * e⁻¹) * A1 + C (a' * e⁻¹) * B1 := by
        rw [hA1, hB1]; simp only [C_mul, C_neg]
        linear_combination (-B0) * hinv + (C e⁻¹ * B0) * hCe
      have h1 := t5cG13_lin (d' * e⁻¹) (-b' * e⁻¹) A1 B1
      have h2 := t5cG13_lin (-c' * e⁻¹) (a' * e⁻¹) A1 B1
      rw [← hAe] at h1
      rw [← hBe] at h2
      exact max_le h1 h2
  have hB10 : B1 ≠ 0 := by
    intro h
    rw [h] at hcop1 hdeg1
    have := natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hcop1)
    rw [this, natDegree_zero, max_self] at hdeg1
    exact hp0 hdeg1.symm
  have hW : derivative A1 * B1 - A1 * derivative B1 =
      C (a' * d' - b' * c') * (derivative A0 * B0 - A0 * derivative B0) := by
    rw [hA1, hB1]
    simp only [derivative_add, derivative_C_mul, map_sub, map_mul]
    ring
  refine ⟨hB10, hcop1, hdeg1, ?_, hS, ?_⟩
  · rw [hW]
    linear_combination (C (a' * d' - b' * c')) ^ 2 * hdgl - C ((algebraMap ℤ_[p] ℚ_[p] (πZ)) ^ 2) * hF
  obtain ⟨A2, B2, hB2, hcross, hH⟩ := hiv
  refine ⟨C α * A2 + C β * B2, C γ * A2 + C δ * B2, ?_⟩
  have hmA : (C α * A2 + C β * B2).map PadicInt.toZMod =
      C (PadicInt.toZMod α) * A2.map PadicInt.toZMod + C (PadicInt.toZMod β) * B2.map PadicInt.toZMod := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  have hmB : (C γ * A2 + C δ * B2).map PadicInt.toZMod =
      C (PadicInt.toZMod γ) * A2.map PadicInt.toZMod + C (PadicInt.toZMod δ) * B2.map PadicInt.toZMod := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  have hdetb : PadicInt.toZMod α * PadicInt.toZMod δ - PadicInt.toZMod β * PadicInt.toZMod γ ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (t5cG13_unit p _).mp hdet
  have hC : ∀ c : ZMod p, algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C c) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) c := fun c => by
    rw [IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (RatFunc (ZMod p)), Polynomial.algebraMap_eq]
  have hB2a : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hB2
  set z := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) /
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod) with hzdef
  have hz : algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod γ) * z +
      algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod δ) ≠ 0 := by
    intro h
    by_cases hg : PadicInt.toZMod γ = 0
    · rw [hg, map_zero, zero_mul, zero_add] at h
      have hd0 : PadicInt.toZMod δ = 0 :=
        (map_eq_zero_iff _ (algebraMap (ZMod p) (RatFunc (ZMod p))).injective).mp h
      apply hdetb
      rw [hg, hd0]
      ring
    · have hg' : algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod γ) ≠ 0 :=
        (_root_.map_ne_zero _).mpr hg
      have e : algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod γ) * z =
          -algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod δ) := eq_neg_of_add_eq_zero_left h
      have hzc : z = algebraMap (ZMod p) (RatFunc (ZMod p))
          (-(PadicInt.toZMod δ) * (PadicInt.toZMod γ)⁻¹) := by
        rw [map_mul, map_neg, map_inv₀, ← e]
        field_simp
      rw [hzc, ← hC, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_C, natDegree_one,
        max_self] at hH
      exact hp0 hH.symm
  have hBa : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ((C γ * A2 + C δ * B2).map PadicInt.toZMod) =
      (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod γ) * z +
        algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod δ)) *
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod) := by
    rw [hmB, map_add, map_mul, map_mul, hC, hC, hzdef]
    field_simp
  have hAa : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ((C α * A2 + C β * B2).map PadicInt.toZMod) =
      (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod α) * z +
        algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod β)) *
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod) := by
    rw [hmA, map_add, map_mul, map_mul, hC, hC, hzdef]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ((C γ * A2 + C δ * B2).map PadicInt.toZMod) = 0 := by
      rw [h0, map_zero]
    rw [hBa] at h1
    exact mul_ne_zero hz hB2a h1
  · rw [hA1, hB1]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb', hc, hd]
    linear_combination (C a' * C d' - C b' * C c') * hcross
  · rw [hAa, hBa, mul_div_mul_right _ _ hB2a,
      t5cG13_ht_mobius _ _ _ _ hdetb z hz]
    exact hH

theorem t5c_s12 (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (b : ℤ_[p]) (hb : IsUnit b)
    (h16 : IsUnit (4 ^ 2 - 4 * b)) (πZ : ℤ_[p]) (A0 B0 : ℚ_[p][X])
    (hcore : B0 ≠ 0 ∧ IsCoprime A0 B0 ∧ max A0.natDegree B0.natDegree = p ∧
      (derivative A0 * B0 - A0 * derivative B0) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X) =
        C ((algebraMap ℤ_[p] ℚ_[p] (πZ)) ^ 2) * A0 * B0 * (A0 ^ 2 + C 4 * A0 * B0 + C (algebraMap ℤ_[p] ℚ_[p] b) * B0 ^ 2) ∧
      (∑ i ∈ range (p + 1), C (A0.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * A0 =
        C (algebraMap ℤ_[p] ℚ_[p] b) * (∑ i ∈ range (p + 1), C (B0.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * B0 ∧
      ∃ A2 B2 : ℤ_[p][X], B2.map PadicInt.toZMod ≠ 0 ∧
        A2.map (algebraMap ℤ_[p] ℚ_[p]) * B0 = A0 * B2.map (algebraMap ℤ_[p] ℚ_[p]) ∧
        (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree) = p) :
    ∃ A1 B1 : ℚ_[p][X], (B1 ≠ 0 ∧ IsCoprime A1 B1 ∧ max A1.natDegree B1.natDegree = p ∧
      (derivative A1 * B1 - A1 * derivative B1) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X) =
        C ((algebraMap ℤ_[p] ℚ_[p] (πZ)) ^ 2) * A1 * B1 * (A1 ^ 2 + C 4 * A1 * B1 + C (algebraMap ℤ_[p] ℚ_[p] b) * B1 ^ 2) ∧
      (∑ i ∈ range (p + 1), C (A1.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * A1 =
        C (algebraMap ℤ_[p] ℚ_[p] b) * (∑ i ∈ range (p + 1), C (B1.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * B1 ∧
      ∃ A2 B2 : ℤ_[p][X], B2.map PadicInt.toZMod ≠ 0 ∧
        A2.map (algebraMap ℤ_[p] ℚ_[p]) * B1 = A1 * B2.map (algebraMap ℤ_[p] ℚ_[p]) ∧
        (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree) = p) ∧ A1.coeff 0 = 0 := by
  obtain ⟨hB0, hcop, hdeg, hdgl, hsym, hiv⟩ := hcore
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  -- π ≠ 0 (otherwise A0, B0 would be constant)
  have hπ : algebraMap ℤ_[p] ℚ_[p] πZ ≠ 0 := by
    intro h0
    have h1 : (derivative A0 * B0 - A0 * derivative B0) ^ 2 *
        (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X) = 0 := by
      rw [hdgl, h0]; simp
    have hW : derivative A0 * B0 = A0 * derivative B0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact absurd h (t5cG13_fneK _)
    have hdA : A0 ∣ derivative A0 := hcop.dvd_of_dvd_mul_right ⟨derivative B0, hW⟩
    have hdB : B0 ∣ derivative B0 := hcop.symm.dvd_of_dvd_mul_left ⟨derivative A0, by rw [← hW]; ring⟩
    have hA : A0.natDegree = 0 := by
      by_contra hne
      have hd : derivative A0 ≠ 0 := fun h => hne (derivative_eq_zero.mp h)
      have h2 := natDegree_le_of_dvd hdA hd
      have h3 := natDegree_derivative_lt hne
      omega
    have hB : B0.natDegree = 0 := by
      by_contra hne
      have hd : derivative B0 ≠ 0 := fun h => hne (derivative_eq_zero.mp h)
      have h2 := natDegree_le_of_dvd hdB hd
      have h3 := natDegree_derivative_lt hne
      omega
    rw [hA, hB, max_self] at hdeg
    exact hp0 hdeg.symm
  -- the differential equation at X = 0
  have h0 : A0.coeff 0 * B0.coeff 0 * (A0.coeff 0 ^ 2 + 4 * A0.coeff 0 * B0.coeff 0 +
      algebraMap ℤ_[p] ℚ_[p] b * B0.coeff 0 ^ 2) = 0 := by
    have := congrArg (Polynomial.eval 0) hdgl
    simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_C, ← coeff_zero_eq_eval_zero] at this
    have h3 : (algebraMap ℤ_[p] ℚ_[p] πZ) ^ 2 * (A0.coeff 0 * B0.coeff 0 * (A0.coeff 0 ^ 2 +
        4 * A0.coeff 0 * B0.coeff 0 + algebraMap ℤ_[p] ℚ_[p] b * B0.coeff 0 ^ 2)) = 0 := by
      linear_combination -this
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h (pow_ne_zero 2 hπ)
    · exact h
  by_cases ha0 : A0.coeff 0 = 0
  · exact ⟨A0, B0, ⟨hB0, hcop, hdeg, hdgl, hsym, hiv⟩, ha0⟩
  by_cases hb0 : B0.coeff 0 = 0
  · -- case (β): R1 = b / R
    refine ⟨C 0 * A0 + C (algebraMap ℤ_[p] ℚ_[p] b) * B0, C 1 * A0 + C 0 * B0, ?_, ?_⟩
    · refine t5cG13_mob p b πZ 0 b 1 0 0 (algebraMap ℤ_[p] ℚ_[p] b) 1 0 (map_zero _) rfl (map_one _)
        (map_zero _) (by rw [show (0 : ℤ_[p]) * 0 - b * 1 = -b by ring]; exact hb.neg)
        A0 B0 _ _ rfl rfl hcop hdeg hdgl ?_ ?_ hiv
      · simp only [map_zero, map_one, zero_mul, zero_add, one_mul, add_zero, mul_zero, mul_one, zero_sub,
          map_neg]
        ring
      · rw [t5cG13_rlin, t5cG13_rlin]
        simp only [map_zero, map_one, zero_mul, zero_add, one_mul, add_zero]
        linear_combination (-C (algebraMap ℤ_[p] ℚ_[p] b)) * hsym
    · rw [coeff_add, coeff_C_mul, coeff_C_mul, hb0]
      ring
  -- case (γ): r = A0(0)/B0(0) is a root of t^2 + 4t + b
  set a0 := A0.coeff 0 with ha0def
  set b0 := B0.coeff 0 with hb0def
  have hq : a0 ^ 2 + 4 * a0 * b0 + algebraMap ℤ_[p] ℚ_[p] b * b0 ^ 2 = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (mul_ne_zero ha0 hb0)
    · exact h
  set r := a0 / b0 with hrdef
  have hrb : a0 = r * b0 := by rw [hrdef, div_mul_cancel₀ _ hb0]
  have hr : r ^ 2 + 4 * r + algebraMap ℤ_[p] ℚ_[p] b = 0 := by
    have h2 : b0 ^ 2 * (r ^ 2 + 4 * r + algebraMap ℤ_[p] ℚ_[p] b) = 0 := by
      rw [← hq, hrb]; ring
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hb0
    · exact h
  have hbn : ‖algebraMap ℤ_[p] ℚ_[p] b‖ = 1 := by
    rw [PadicInt.algebraMap_apply, ← PadicInt.norm_def]
    exact PadicInt.isUnit_iff.mp hb
  have h4n : ‖(4 : ℚ_[p])‖ ≤ 1 := by
    have := PadicInt.norm_le_one (4 : ℤ_[p])
    rwa [PadicInt.norm_def, ← PadicInt.algebraMap_apply, map_ofNat] at this
  have hr1 : ‖r‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have e2 : ‖r ^ 2‖ ≤ max ‖4 * r‖ ‖algebraMap ℤ_[p] ℚ_[p] b‖ := by
      have : r ^ 2 = -(4 * r) + -(algebraMap ℤ_[p] ℚ_[p] b) := by linear_combination hr
      rw [this]
      have := Padic.nonarchimedean (-(4 * r)) (-(algebraMap ℤ_[p] ℚ_[p] b))
      rwa [norm_neg, norm_neg] at this
    rw [norm_pow, norm_mul, hbn] at e2
    have h5 : ‖(4 : ℚ_[p])‖ * ‖r‖ ≤ ‖r‖ := by
      have := mul_le_mul_of_nonneg_right h4n (norm_nonneg r)
      linarith
    have h6 : ‖r‖ ^ 2 ≤ ‖r‖ := by
      rcases le_total (‖(4 : ℚ_[p])‖ * ‖r‖) 1 with h | h
      · rw [max_eq_right h] at e2; linarith
      · rw [max_eq_left h] at e2; linarith
    nlinarith
  obtain ⟨rZ, hrZ'⟩ : ∃ rZ : ℤ_[p], (rZ : ℚ_[p]) = r := ⟨⟨r, hr1⟩, rfl⟩
  have hrZ : algebraMap ℤ_[p] ℚ_[p] rZ = r := by rw [PadicInt.algebraMap_apply]; exact hrZ'
  have hbZ : b = rZ * (-4 - rZ) := by
    apply t5cG13_inj p
    rw [map_mul, map_sub, map_neg, map_ofNat, hrZ]
    linear_combination hr
  have hbQ : algebraMap ℤ_[p] ℚ_[p] b = r * (-4 - r) := by
    rw [hbZ, map_mul, map_sub, map_neg, map_ofNat, hrZ]
  have hr'u : IsUnit (-4 - rZ) := by
    rw [hbZ] at hb
    exact isUnit_of_mul_isUnit_right hb
  have h2r : IsUnit (2 * rZ + 4) := by
    have e : (2 * rZ + 4) ^ 2 = 4 ^ 2 - 4 * b := by rw [hbZ]; ring
    rw [← e] at h16
    exact (isUnit_pow_iff (by norm_num)).mp h16
  refine ⟨C (-4 - r) * A0 + C (-(r * (-4 - r))) * B0, C 1 * A0 + C (-(-4 - r)) * B0, ?_, ?_⟩
  · refine t5cG13_mob p b πZ (-4 - rZ) (-(rZ * (-4 - rZ))) 1 (-(-4 - rZ))
      (-4 - r) (-(r * (-4 - r))) 1 (-(-4 - r))
      (by rw [map_sub, map_neg, map_ofNat, hrZ])
      (by rw [map_neg, map_mul, map_sub, map_neg, map_ofNat, hrZ])
      (map_one _)
      (by rw [map_neg, map_sub, map_neg, map_ofNat, hrZ])
      (by
        rw [show (-4 - rZ) * -(-4 - rZ) - -(rZ * (-4 - rZ)) * 1 = (-4 - rZ) * (2 * rZ + 4) by ring]
        exact hr'u.mul h2r)
      A0 B0 _ _ rfl rfl hcop hdeg hdgl ?_ ?_ hiv
    · rw [hbQ]
      simp only [map_sub, map_neg, map_mul, map_one, map_ofNat]
      ring
    · rw [t5cG13_rlin, t5cG13_rlin]
      rw [hbQ] at hsym ⊢
      simp only [map_sub, map_neg, map_mul, map_one, map_ofNat] at hsym ⊢
      linear_combination ((-4 - C r) ^ 2 - C r * (-4 - C r)) * hsym
  · rw [coeff_add, coeff_C_mul, coeff_C_mul, ← ha0def, ← hb0def, hrb]
    ring

end

/-! ===== PC_G14.lean ===== -/
section


open Polynomial

theorem t5cG14_unit (p : ℕ) [Fact p.Prime] (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) :
    IsUnit (q : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes (Fact.out : p.Prime) hq).mpr (Ne.symm hqp)

theorem t5c_consts (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (s b : ℤ_[p]) (hs : s ^ 2 = 13)
    (hb : 9 * b = 18 - 5 * s) :
    IsUnit (2 : ℤ_[p]) ∧ IsUnit (3 : ℤ_[p]) ∧ IsUnit (13 : ℤ_[p]) ∧ IsUnit b ∧
      IsUnit (4 ^ 2 - 4 * b) := by
  have u2 : IsUnit (2 : ℤ_[p]) := by
    have := t5cG14_unit p 2 Nat.prime_two (by omega)
    exact_mod_cast this
  have u3 : IsUnit (3 : ℤ_[p]) := by
    have := t5cG14_unit p 3 Nat.prime_three (by omega)
    exact_mod_cast this
  have u13 : IsUnit (13 : ℤ_[p]) := by
    have := t5cG14_unit p 13 (by norm_num) (by omega)
    exact_mod_cast this
  have ub : IsUnit b := by
    refine IsUnit.of_mul_eq_one (-(9 * (18 + 5 * s))) ?_
    linear_combination (-(18 + 5 * s)) * hb + 25 * hs
  have us : IsUnit (18 + 5 * s) := by
    refine IsUnit.of_mul_eq_one (-(9 * b)) ?_
    linear_combination (-(18 + 5 * s)) * hb + 25 * hs
  have u4 : IsUnit (4 * (18 + 5 * s)) := by
    have h4 : (4 : ℤ_[p]) = 2 * 2 := by norm_num
    rw [h4]
    exact (u2.mul u2).mul us
  have h9 : 4 * (18 + 5 * s) = 9 * (4 ^ 2 - 4 * b) := by
    linear_combination 4 * hb
  rw [h9] at u4
  exact ⟨u2, u3, u13, ub, isUnit_of_mul_isUnit_right u4⟩

end

/-! ===== PC_G2.lean ===== -/
section


theorem t5cG2_lin (f : ℤ → ℤ) (hf : ∀ k, f (k + 1) + f (k - 1) = 2 * f k) (h0 : f 0 = 0)
    (h1 : f 1 = 0) : ∀ k, f k = 0 := by
  have key : ∀ k : ℤ, f k = 0 ∧ f (k + 1) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have := hf ((i : ℤ) + 1)
      simp only [add_sub_cancel_right] at this
      linarith [ih.1, ih.2]
    | pred i ih =>
      have := hf (-(i : ℤ))
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      simpa using ih.1
  exact fun k => (key k).1

theorem t5c_lattice (q : ℤ → ℤ → ℤ)
    (hq : ∀ m n m' n' : ℤ, q (m + m') (n + n') + q (m - m') (n - n') = 2 * q m n + 2 * q m' n')
    (h10 : q 1 0 = 1) (h01 : q 0 1 = 13) (h11 : q 1 1 ≤ 14) (h1m : q 1 (-1) ≤ 14) :
    ∀ m n : ℤ, q m n = m ^ 2 + 13 * n ^ 2 := by
  have h00 : q 0 0 = 0 := by have := hq 0 0 0 0; simp at this; linarith
  have hsum := hq 1 0 0 1
  simp only [add_zero, zero_add, sub_zero, zero_sub] at hsum
  have e11 : q 1 1 = 14 := by linarith
  have hm : ∀ n : ℤ, ∀ m : ℤ, (fun k => q k n - (k ^ 2 + 13 * n ^ 2)) (m + 1) +
      (fun k => q k n - (k ^ 2 + 13 * n ^ 2)) (m - 1) =
      2 * (fun k => q k n - (k ^ 2 + 13 * n ^ 2)) m := by
    intro n m
    have := hq m n 1 0
    simp only [add_zero, sub_zero] at this
    simp only
    linear_combination this + 2 * h10
  have r0 := t5cG2_lin (fun k => q k 0 - (k ^ 2 + 13 * (0:ℤ) ^ 2)) (hm 0) (by simp [h00]) (by simp [h10])
  have r1 := t5cG2_lin (fun k => q k 1 - (k ^ 2 + 13 * (1:ℤ) ^ 2)) (hm 1) (by simp [h01]) (by simp [e11])
  intro m n
  have hn : ∀ k : ℤ, (fun k => q m k - (m ^ 2 + 13 * k ^ 2)) (k + 1) +
      (fun k => q m k - (m ^ 2 + 13 * k ^ 2)) (k - 1) =
      2 * (fun k => q m k - (m ^ 2 + 13 * k ^ 2)) k := by
    intro k
    have := hq m k 0 1
    simp only [add_zero, sub_zero] at this
    simp only
    linear_combination this + 2 * h01
  have r := t5cG2_lin (fun k => q m k - (m ^ 2 + 13 * k ^ 2)) hn (by simpa using r0 m) (by simpa using r1 m) n
  beta_reduce at r
  linarith

theorem t5cG2_step (S : ℤ × ℤ → Prop)
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w))
    (a b c d : ℤ) (h1 : S (a, b)) (h2 : S (c, d)) (n1 : ¬ (a = 0 ∧ b = 0)) (n2 : ¬ (c = 0 ∧ d = 0))
    (n3 : ¬ (a + c = 0 ∧ b + d = 0)) (n4 : ¬ (a = c ∧ b = d)) (n5 : ¬ (a = -c ∧ b = -d))
    (n6 : ¬ (a + c = -a ∧ b + d = -b)) (n7 : ¬ (a + c = -c ∧ b + d = -d)) :
    S (a + c, b + d) := by
  have := hstep (a, b) (c, d) h1 h2
  simp only [ne_eq, Prod.ext_iff, Prod.mk_add_mk, Prod.neg_mk, Prod.fst_zero, Prod.snd_zero] at this
  exact this (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem t5c_chain (S : ℤ × ℤ → Prop) (h0 : S 0) (h10 : S (1, 0)) (h01 : S (0, 1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w)) :
    ∀ v, S v := by
  have st := t5cG2_step S hstep
  have h0m : S (0, -1) := by simpa using hneg _ h01
  have h11 : S (1, 1) := by
    simpa using st 1 0 0 1 h10 h01 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have h1m : S (1, -1) := by
    simpa using st 1 0 0 (-1) h10 h0m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hm11 : S (-1, 1) := by simpa using hneg _ h1m
  have h20 : S (2, 0) := by
    simpa using st 1 1 1 (-1) h11 h1m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have h02 : S (0, 2) := by
    simpa using st 1 1 (-1) 1 h11 hm11 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hnat : ∀ k : ℕ, S ((k : ℤ), 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => exact h0
      | 1, _ => simpa using h10
      | 2, _ => simpa using h20
      | j + 3, ih =>
        have := st ((j + 2 : ℕ) : ℤ) 0 1 0 (ih (j + 2) (by omega)) h10 (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        simpa [add_assoc] using this
  have hrow0 : ∀ m : ℤ, S (m, 0) := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact hnat k
    · simpa using hneg _ (hnat k)
  have hrow1 : ∀ m : ℤ, S (m, 1) := by
    intro m
    by_cases hm : m = 0
    · subst hm; exact h01
    · simpa using st m 0 0 1 (hrow0 m) h01 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
  have hpos : ∀ k : ℕ, ∀ m : ℤ, S (m, (k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => simpa using hrow1
    | succ j ih =>
      intro m
      by_cases hm : m = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hm
        simpa [show ((0 : ℕ) : ℤ) + 1 + 1 = 2 by norm_num] using h02
      · have := st m ((j : ℤ) + 1) 0 1 (ih m) h01 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        simpa [add_assoc] using this
  intro v
  obtain ⟨m, n⟩ := v
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have := hneg _ (hpos (-n - 1).toNat (-m))
    have e : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
    rw [e] at this
    simpa using this
  · subst hn; exact hrow0 m
  · have := hpos (n - 1).toNat m
    have e : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
    rw [e] at this
    simpa using this

end

/-! ===== PC_G3.lean ===== -/
section


open Polynomial

theorem t5cG3_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem t5cG3_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2

theorem t5cG3_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩

theorem t5cG3_eqn {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (x g : RatFunc K) :
    W.Equation (F * x) (F ^ 2 * g) ↔
      F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only
  constructor
  · intro h
    have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
        algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))
  · intro h
    linear_combination F ^ 3 * h

theorem t5cG3_Delta {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) : W.Δ ≠ 0 := by
  have e : W.Δ = algebraMap K (RatFunc K) (16 * b ^ 2 * (a ^ 2 - 4 * b)) * F ^ 6 := by
    subst hW
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_mul, map_pow, map_sub, map_ofNat]
    ring
  rw [e]
  refine mul_ne_zero ?_ (pow_ne_zero _ hF0)
  refine (map_ne_zero (algebraMap K (RatFunc K))).mpr ?_
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hb)) hab
  have h16 : (16 : K) = 2 ^ 4 := by norm_num
  rw [h16]
  exact pow_ne_zero _ h2

theorem t5c_F_ne {K : Type*} [Field K] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X)) : F ≠ 0 := by
  subst hF
  exact t5cG3_Fne a b

theorem t5c_tw_mk {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (x g : RatFunc K)
    (hxg : F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x) :
    ∃ P : W.Point, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG3_Fne a b
  have hE := (t5cG3_eqn a b F hF0 W hW x g).mpr hxg
  have hN := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (t5cG3_Delta a b F hF0 W hW h2 hb hab)).mp hE
  exact ⟨_, hN, rfl⟩

theorem t5c_tw_eq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG3_Fne a b
  obtain ⟨h, -⟩ := hP
  exact (t5cG3_eqn a b F hF0 W hW x g).mp h.1

theorem t5c_tw_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG3_Fne a b
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    refine ⟨u / F, v / F ^ 2, t5cG3_of _ h rfl ?_ ?_⟩
    · field_simp
    · field_simp

theorem t5c_tw_neg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (∃ h, -P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (-g)) h) := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine t5cG3_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring

theorem t5c_tw_unique {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g x' g' : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h))
    (hP' : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x')) (F ^ 2 * (g')) h)) : x = x' ∧ g = g' := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG3_Fne a b
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨h2, h⟩ := hP'
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h
  obtain ⟨e1, e2⟩ := h
  exact ⟨mul_left_cancel₀ hF0 e1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e2⟩

theorem t5c_tw_xeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x g1 g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g1)) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g2)) h)) : P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl

theorem t5c_tw_two {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (0)) h)) : P + P = 0 := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  refine WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring

end

/-! ===== PC_G4.lean ===== -/
section


open Polynomial

theorem t5cG4_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem t5cG4_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2

theorem t5cG4_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩

theorem t5cG4_tweq {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  obtain ⟨h, -⟩ := hP
  have h1 := h.1
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  dsimp only at h1
  have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
      algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))

theorem t5cG4_twneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    ∃ h, -P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * (-g)) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine t5cG4_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring

theorem t5cG4_twunique {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (P : W.Point) (x g x' g' : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h)
    (hP' : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x') (F ^ 2 * g') h) :
    x = x' ∧ g = g' := by
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨h2, h⟩ := hP'
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h
  obtain ⟨e1, e2⟩ := h
  exact ⟨mul_left_cancel₀ hF0 e1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e2⟩

theorem t5cG4_const {K : Type*} [Field K] (a b : K) (x : RatFunc K)
    (hcub : x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x = 0) :
    ∃ c : K, x = algebraMap K (RatFunc K) c := by
  have hd0 : algebraMap K[X] (RatFunc K) (RatFunc.denom x) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (RatFunc.denom_ne_zero x)
  have hN : algebraMap K[X] (RatFunc K) (RatFunc.num x) =
      x * algebraMap K[X] (RatFunc K) (RatFunc.denom x) :=
    (div_eq_iff hd0).mp (RatFunc.num_div_denom x)
  have hP : RatFunc.num x ^ 3 + C a * RatFunc.num x ^ 2 * RatFunc.denom x +
      C b * RatFunc.num x * RatFunc.denom x ^ 2 = 0 := by
    apply RatFunc.algebraMap_injective K
    simp only [map_add, map_mul, map_pow, map_zero, t5cG4_amC]
    rw [hN]
    linear_combination (algebraMap K[X] (RatFunc K) (RatFunc.denom x)) ^ 3 * hcub
  have hdvd : RatFunc.denom x ∣ RatFunc.num x ^ 3 :=
    ⟨-(C a * RatFunc.num x ^ 2 + C b * RatFunc.num x * RatFunc.denom x), by linear_combination hP⟩
  have hu : IsUnit (RatFunc.denom x) :=
    ((RatFunc.isCoprime_num_denom x).pow_left (m := 3)).isUnit_of_dvd' hdvd dvd_rfl
  have hd1 : RatFunc.denom x = 1 := (RatFunc.monic_denom x).eq_one_of_isUnit hu
  rw [hd1] at hP hN
  rw [map_one, mul_one] at hN
  have key : ∃ c : K, RatFunc.num x = C c := by
    by_cases hn : RatFunc.num x = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    by_cases hna : RatFunc.num x + C a = 0
    · exact ⟨-a, by rw [eq_neg_of_add_eq_zero_left hna, map_neg]⟩
    have h2 : RatFunc.num x * (RatFunc.num x * (RatFunc.num x + C a) + C b) = 0 := by
      linear_combination hP
    have q := (mul_eq_zero.mp h2).resolve_left hn
    have hm : RatFunc.num x * (RatFunc.num x + C a) = -C b := by linear_combination q
    have hdeg := congrArg natDegree hm
    rw [natDegree_mul hn hna, natDegree_neg, natDegree_C] at hdeg
    exact ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  obtain ⟨c, hc⟩ := key
  exact ⟨c, by rw [← hN, hc, t5cG4_amC]⟩

theorem t5c_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG4_Fne a b
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun e => hx (mul_left_cancel₀ hF0 e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    rw [div_eq_iff (sub_ne_zero.mpr hFx)]
    linear_combination F ^ 2 * hlam
  refine t5cG4_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring

theorem t5c_chord_sumprod {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 x3 g3 x4 g4 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h)) (hx : x1 ≠ x2)
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h)) (hP4 : (∃ h, P1 - P2 = WeierstrassCurve.Affine.Point.some (F * (x4)) (F ^ 2 * (g4)) h)) :
    (x1 - x2) ^ 2 * (x3 + x4) = 2 * ((x1 * x2 + algebraMap K (RatFunc K) b) * (x1 + x2) +
        2 * algebraMap K (RatFunc K) a * x1 * x2) ∧
      (x1 - x2) ^ 2 * (x3 * x4) = (x1 * x2 - algebraMap K (RatFunc K) b) ^ 2 := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG4_Fne a b
  have e1 := t5cG4_tweq a b F hF0 W hW P1 x1 g1 hP1
  have e2 := t5cG4_tweq a b F hF0 W hW P2 x2 g2 hP2
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hd' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hS := t5c_chord a b F hF W hW P1 P2 x1 g1 x2 g2 ((g2 - g1) / (x2 - x1)) _ _ hP1 hP2 hx
    (div_mul_cancel₀ _ hd) rfl rfl
  have hD := t5c_chord a b F hF W hW P1 (-P2) x1 g1 x2 (-g2) ((-g2 - g1) / (x2 - x1)) _ _ hP1
    (t5cG4_twneg a b F W hW P2 x2 g2 hP2) hx (div_mul_cancel₀ _ hd) rfl rfl
  rw [← sub_eq_add_neg] at hD
  have u3 := (t5cG4_twunique F hF0 W (P1 + P2) x3 g3 _ _ hP3 hS).1
  have u4 := (t5cG4_twunique F hF0 W (P1 - P2) x4 g4 _ _ hP4 hD).1
  have k3 : (x1 - x2) ^ 2 * x3 = F * (g2 - g1) ^ 2 -
      (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [u3]
    field_simp
    ring
  have k4 : (x1 - x2) ^ 2 * x4 = F * (g2 + g1) ^ 2 -
      (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [u4]
    field_simp
    ring
  constructor
  · linear_combination k3 + k4 + 2 * e1 + 2 * e2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    linear_combination ((x1 - x2) ^ 2 * x4) * k3 +
      (F * (g2 - g1) ^ 2 - (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * k4 +
      (-(F * g2 ^ 2 - F * g1 ^ 2 +
        (x2 ^ 3 + algebraMap K (RatFunc K) a * x2 ^ 2 + algebraMap K (RatFunc K) b * x2) -
        (x1 ^ 3 + algebraMap K (RatFunc K) a * x1 ^ 2 + algebraMap K (RatFunc K) b * x1)) -
        2 * (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * e1 +
      ((F * g2 ^ 2 - F * g1 ^ 2 +
        (x2 ^ 3 + algebraMap K (RatFunc K) a * x2 ^ 2 + algebraMap K (RatFunc K) b * x2) -
        (x1 ^ 3 + algebraMap K (RatFunc K) a * x1 ^ 2 + algebraMap K (RatFunc K) b * x1)) -
        2 * (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * e2

theorem t5c_dbl {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (g = 0 → P + P = 0 ∧ ∃ c : K, x = algebraMap K (RatFunc K) c) ∧
    (g ≠ 0 → x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x ≠ 0 ∧
      ∃ g' : RatFunc K, (∃ h, P + P = WeierstrassCurve.Affine.Point.some (F * ((x ^ 2 - algebraMap K (RatFunc K) b) ^ 2 / (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x)))) (F ^ 2 * (g')) h)) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG4_Fne a b
  have he := t5cG4_tweq a b F hF0 W hW P x g hP
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  have ha4 : W.a₄ = algebraMap K (RatFunc K) b * F ^ 2 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · subst hg
    refine ⟨WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_, ?_⟩
    · simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
      ring
    · refine t5cG4_const a b x ?_
      rw [← he]
      ring
  · have hc : x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x ≠ 0 := by
      rw [← he]
      exact mul_ne_zero hF0 (pow_ne_zero 2 hg)
    refine ⟨hc, ?_⟩
    have h2' : (2 : RatFunc K) ≠ 0 := by
      have := (map_ne_zero (algebraMap K (RatFunc K))).mpr h2
      rwa [map_ofNat] at this
    have h4 : (4 : RatFunc K) ≠ 0 := by
      rw [show (4 : RatFunc K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2' h2'
    have hy : F ^ 2 * g ≠ W.negY (F * x) (F ^ 2 * g) := by
      intro e
      simp only [WeierstrassCurve.Affine.negY, ha1, ha3] at e
      have e' : (2 * F ^ 2) * g = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with e'' | e''
      · exact mul_ne_zero h2' (pow_ne_zero 2 hF0) e''
      · exact hg e''
    have hden : F ^ 2 * g - W.negY (F * x) (F ^ 2 * g) ≠ 0 := sub_ne_zero.mpr hy
    have hsl : W.slope (F * x) (F * x) (F ^ 2 * g) (F ^ 2 * g) =
        (3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) / (2 * g) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_eq_div_iff hden (mul_ne_zero h2' hg)]
      simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3, ha4]
      ring
    have hl2 : ((3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) /
        (2 * g)) ^ 2 * (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
          algebraMap K (RatFunc K) b * x)) =
        F * (3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) ^ 2 := by
      rw [← he, div_pow]
      field_simp
      ring
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    refine ⟨W.addY (F * x) (F * x) (F ^ 2 * g) (W.slope (F * x) (F * x) (F ^ 2 * g) (F ^ 2 * g)) /
      F ^ 2, t5cG4_of _ _ rfl ?_ ?_⟩
    · rw [WeierstrassCurve.Affine.addX, hsl, ha1, ha2, zero_mul, add_zero, mul_div_assoc',
        eq_div_iff (mul_ne_zero h4 hc)]
      linear_combination hl2
    · field_simp

end

/-! ===== PC_G5.lean ===== -/
section


open Polynomial

theorem t5cG5_numden {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (RatFunc.num (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree = A.natDegree ∧
    (RatFunc.denom (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree = B.natDegree := by
  set x := algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B with hxdef
  have hx : x.num * B = A * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr rfl
  have hc := RatFunc.isCoprime_num_denom x
  have h1 : x.num ∣ A := hc.dvd_of_dvd_mul_right ⟨B, by rw [← hx]⟩
  have h2 : A ∣ x.num := hAB.dvd_of_dvd_mul_right ⟨x.denom, by rw [hx]⟩
  have h3 : x.denom ∣ B := hc.symm.dvd_of_dvd_mul_left ⟨A, by rw [hx, mul_comm]⟩
  have h4 : B ∣ x.denom := hAB.symm.dvd_of_dvd_mul_left ⟨x.num, by rw [← hx, mul_comm]⟩
  exact ⟨natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h1 h2)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h3 h4))⟩

theorem t5cG5_ht_coprime {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) =
      max A.natDegree B.natDegree := by
  obtain ⟨h1, h2⟩ := t5cG5_numden A B hB hAB
  rw [h1, h2]

theorem t5cG5_le_mul {K : Type*} [Field K] (h T : K[X]) (hh : h ≠ 0) :
    T.natDegree ≤ (h * T).natDegree := by
  by_cases hT : T = 0
  · simp [hT]
  · rw [natDegree_mul hh hT]; omega

theorem t5cG5_cert {K : Type*} [Field K] (A1 B1 A2 B2 : K[X]) (h1 : IsCoprime A1 B1)
    (h2 : IsCoprime A2 B2) : ∃ e e' e'' : K[X],
      e * (A1 * A2) + e' * (B1 * B2) + e'' * (A1 * B2 + A2 * B1) = 1 := by
  obtain ⟨u, v, hu⟩ := h1
  obtain ⟨u', v', hu'⟩ := h2
  refine ⟨u * u' * ((u * u' * (A1 * A2) + v * v' * (B1 * B2)) + 2 * (u * v' * (A1 * B2) + v * u' * (A2 * B1)))
      + B1 * B2 * (2 * u * u' * v * v' - (u * v') ^ 2 - (v * u') ^ 2),
    v * v' * ((u * u' * (A1 * A2) + v * v' * (B1 * B2)) + 2 * (u * v' * (A1 * B2) + v * u' * (A2 * B1))),
    (u * v') ^ 2 * (A1 * B2) + (v * u') ^ 2 * (A2 * B1), ?_⟩
  linear_combination ((u * A1 + v * B1) * (u' * A2 + v' * B2) + 1) * (u' * A2 + v' * B2) * hu
    + ((u * A1 + v * B1) * (u' * A2 + v' * B2) + 1) * hu'

theorem t5cG5_unit_deg {K : Type*} [Field K] (B : K[X]) (h : IsCoprime 0 B) : B.natDegree = 0 :=
  natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)

theorem t5cG5_degkey {K : Type*} [Field K] (A1 B1 A2 B2 : K[X]) (h1 : IsCoprime A1 B1)
    (h2 : IsCoprime A2 B2) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (A1 * A2).natDegree ∨
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (B1 * B2).natDegree ∨
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (A1 * B2 + A2 * B1).natDegree := by
  by_cases hA1 : A1 = 0
  · subst hA1
    have hb1 := t5cG5_unit_deg B1 h1
    simp only [zero_mul, zero_add]
    rcases le_or_gt B2.natDegree A2.natDegree with c2 | c2
    · right; right
      by_cases hA2 : A2 = 0
      · subst hA2; simp only [natDegree_zero] at c2 ⊢; omega
      · rw [natDegree_mul hA2 hB1]; simp only [natDegree_zero]; omega
    · right; left
      rw [natDegree_mul hB1 hB2]; simp only [natDegree_zero]; omega
  by_cases hA2 : A2 = 0
  · subst hA2
    have hb2 := t5cG5_unit_deg B2 h2
    simp only [zero_mul, mul_zero, add_zero]
    rcases le_or_gt B1.natDegree A1.natDegree with c1 | c1
    · right; right
      rw [natDegree_mul hA1 hB2]; simp only [natDegree_zero]; omega
    · right; left
      rw [natDegree_mul hB1 hB2]; simp only [natDegree_zero]; omega
  rcases le_or_gt B1.natDegree A1.natDegree with c1 | c1 <;>
    rcases le_or_gt B2.natDegree A2.natDegree with c2 | c2
  · left; rw [natDegree_mul hA1 hA2]; omega
  · right; right
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_mul hA1 hB2]
    · omega
    · rw [natDegree_mul hA2 hB1]; omega
  · right; right
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_mul hA2 hB1]
    · omega
    · rw [natDegree_mul hA1 hB2]; omega
  · right; left; rw [natDegree_mul hB1 hB2]; omega

theorem t5c_pair {K : Type*} [Field K] (z1 z2 : RatFunc K) (W0 W1 W2 : K[X]) (hW0 : W0 ≠ 0)
    (h1 : algebraMap K[X] (RatFunc K) W0 * (z1 + z2) = algebraMap K[X] (RatFunc K) W1)
    (h2 : algebraMap K[X] (RatFunc K) W0 * (z1 * z2) = algebraMap K[X] (RatFunc K) W2) (d : ℕ)
    (hd0 : W0.natDegree ≤ d) (hd1 : W1.natDegree ≤ d) (hd2 : W2.natDegree ≤ d) :
    (max (RatFunc.num (z1)).natDegree (RatFunc.denom (z1)).natDegree) + (max (RatFunc.num (z2)).natDegree (RatFunc.denom (z2)).natDegree) ≤ d := by
  set A1 := RatFunc.num z1
  set B1 := RatFunc.denom z1
  set A2 := RatFunc.num z2
  set B2 := RatFunc.denom z2
  have hB1 : B1 ≠ 0 := RatFunc.denom_ne_zero z1
  have hB2 : B2 ≠ 0 := RatFunc.denom_ne_zero z2
  have hc1 : IsCoprime A1 B1 := RatFunc.isCoprime_num_denom z1
  have hc2 : IsCoprime A2 B2 := RatFunc.isCoprime_num_denom z2
  have e1 : z1 = algebraMap K[X] (RatFunc K) A1 / algebraMap K[X] (RatFunc K) B1 :=
    (RatFunc.num_div_denom z1).symm
  have e2 : z2 = algebraMap K[X] (RatFunc K) A2 / algebraMap K[X] (RatFunc K) B2 :=
    (RatFunc.num_div_denom z2).symm
  have hb1 : algebraMap K[X] (RatFunc K) B1 ≠ 0 := RatFunc.algebraMap_ne_zero hB1
  have hb2 : algebraMap K[X] (RatFunc K) B2 ≠ 0 := RatFunc.algebraMap_ne_zero hB2
  have k1 : W0 * (A1 * B2 + A2 * B1) = W1 * (B1 * B2) := by
    apply RatFunc.algebraMap_injective K
    rw [e1, e2] at h1
    simp only [map_mul, map_add]
    rw [← h1]; field_simp
  have k2 : W0 * (A1 * A2) = W2 * (B1 * B2) := by
    apply RatFunc.algebraMap_injective K
    rw [e1, e2] at h2
    simp only [map_mul]
    rw [← h2]; field_simp
  obtain ⟨e, e', e'', he⟩ := t5cG5_cert A1 B1 A2 B2 hc1 hc2
  set h := e' * W0 + e * W2 + e'' * W1 with hh
  have hQ : B1 * B2 ≠ 0 := mul_ne_zero hB1 hB2
  have hW0' : W0 = B1 * B2 * h := by
    linear_combination (-W0) * he + e * k2 + e'' * k1
  have hh0 : h ≠ 0 := by rintro hz; rw [hz, mul_zero] at hW0'; exact hW0 hW0'
  have hW2' : W2 = h * (A1 * A2) := by
    apply mul_left_cancel₀ hQ
    linear_combination (-1 : K[X]) * k2 + (A1 * A2) * hW0'
  have hW1' : W1 = h * (A1 * B2 + A2 * B1) := by
    apply mul_left_cancel₀ hQ
    linear_combination (-1 : K[X]) * k1 + (A1 * B2 + A2 * B1) * hW0'
  rcases t5cG5_degkey A1 B1 A2 B2 hc1 hc2 hB1 hB2 with k | k | k
  · have := t5cG5_le_mul h (A1 * A2) hh0; rw [← hW2'] at this; omega
  · have := t5cG5_le_mul h (B1 * B2) hh0; rw [show h * (B1 * B2) = B1 * B2 * h by ring, ← hW0'] at this; omega
  · have := t5cG5_le_mul h (A1 * B2 + A2 * B1) hh0; rw [← hW1'] at this; omega

theorem t5cG5_hm {K : Type*} [Field K] (p q : K[X]) (m n : ℕ) (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n ∧ (p * q).coeff (m + n) = p.coeff m * q.coeff n :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp hq), coeff_mul_add_eq_of_natDegree_le hp hq⟩

theorem t5cG5_Cm {K : Type*} [Field K] (c : K) (p : K[X]) (m : ℕ) (hp : p.natDegree ≤ m) :
    (C c * p).natDegree ≤ m ∧ (C c * p).coeff m = c * p.coeff m :=
  ⟨(natDegree_C_mul_le c p).trans hp, coeff_C_mul p⟩

theorem t5cG5_alg {K : Type*} [Field K] (a b α β : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0)
    (hab : a ^ 2 - 4 * b ≠ 0) (hne : ¬(α = 0 ∧ β = 0))
    (e1 : (α * α - b * (β * β)) * (α * α - b * (β * β)) = 0)
    (e2 : 4 * α * β * (α * α + a * α * β + b * (β * β)) = 0) : False := by
  have f1 : α * α - b * (β * β) = 0 := mul_self_eq_zero.mp e1
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun h => hne ⟨hα, h⟩
    rw [hα] at f1
    have : b * (β * β) = 0 := by linear_combination -f1
    rcases mul_eq_zero.mp this with h | h
    · exact hb h
    · exact hβ (mul_self_eq_zero.mp h)
  by_cases hβ : β = 0
  · rw [hβ] at f1
    exact hα (mul_self_eq_zero.mp (by linear_combination f1))
  have f2 : α * α + a * α * β + b * (β * β) = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h4
        · exact absurd h hα
      · exact absurd h hβ
    · exact h
  have f3 : β * (a * α + 2 * b * β) = 0 := by linear_combination f2 - f1
  have f4 : a * α + 2 * b * β = 0 := by
    rcases mul_eq_zero.mp f3 with h | h
    · exact absurd h hβ
    · exact h
  have f5 : (b * (β * β)) * (a ^ 2 - 4 * b) = 0 := by
    linear_combination (-a ^ 2) * f1 + (a * α - 2 * b * β) * f4
  rcases mul_eq_zero.mp f5 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hb h
    · exact hβ (mul_self_eq_zero.mp h)
  · exact hab h

theorem t5cG5_cop {K : Type*} [Field K] (a b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) (hA : A ≠ 0)
    (hc : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0) :
    IsCoprime ((A ^ 2 - C b * B ^ 2) ^ 2) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hC4 : IsUnit (C (4 : K)) := isUnit_C.mpr (Ne.isUnit h4)
  have hCb : IsUnit (C b) := isUnit_C.mpr (Ne.isUnit hb)
  have hCd : IsUnit (C (b * (4 * b - a ^ 2))) := by
    refine isUnit_C.mpr (Ne.isUnit (mul_ne_zero hb ?_))
    intro h; apply hab; linear_combination -h
  have hF2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hC4.ne_zero hA) hB) hc
  apply isCoprime_of_prime_dvd (fun h => hF2 h.2)
  intro z hz hz1 hz2
  have hE : z ∣ A ^ 2 - C b * B ^ 2 := hz.dvd_of_dvd_pow hz1
  have noB : ¬ z ∣ B := by
    intro hzB
    have : z ∣ A ^ 2 := by
      have := dvd_add hE (dvd_mul_of_dvd_right (dvd_pow hzB two_ne_zero) (C b))
      rwa [sub_add_cancel] at this
    exact hz.not_isUnit (hAB.isUnit_of_dvd' (hz.dvd_of_dvd_pow this) hzB)
  have noA : ¬ z ∣ A := by
    intro hzA
    have : z ∣ C b * B ^ 2 := by
      have := dvd_sub (dvd_pow hzA two_ne_zero) hE
      rwa [sub_sub_cancel] at this
    exact noB (hz.dvd_of_dvd_pow ((hCb.dvd_mul_left).mp this))
  rcases hz.dvd_or_dvd hz2 with h | h
  · rcases hz.dvd_or_dvd h with h | h
    · rcases hz.dvd_or_dvd h with h | h
      · exact hz.not_isUnit (isUnit_of_dvd_unit h hC4)
      · exact noA h
    · exact noB h
  · have hd : z ∣ B * (C a * A + 2 * C b * B) := by
      have := dvd_sub h hE
      rwa [show A ^ 2 + C a * A * B + C b * B ^ 2 - (A ^ 2 - C b * B ^ 2) =
        B * (C a * A + 2 * C b * B) by ring] at this
    rcases hz.dvd_or_dvd hd with h' | h'
    · exact noB h'
    · have := dvd_sub (dvd_mul_of_dvd_right hE (C a ^ 2)) (dvd_mul_of_dvd_right h' (C a * A - 2 * C b * B))
      rw [show C a ^ 2 * (A ^ 2 - C b * B ^ 2) - (C a * A - 2 * C b * B) * (C a * A + 2 * C b * B) =
        C (b * (4 * b - a ^ 2)) * B ^ 2 by
          simp only [map_mul, map_sub, map_pow, map_ofNat]; ring] at this
      exact noB (hz.dvd_of_dvd_pow ((hCd.dvd_mul_left).mp this))

theorem t5c_dbl_deg {K : Type*} [Field K] (a b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) (hA : A ≠ 0)
    (hc : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) / algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) / algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)))).natDegree) =
      4 * max A.natDegree B.natDegree := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hF2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by rwa [Ne, C_eq_zero]) hA) hB) hc
  rw [t5cG5_ht_coprime _ _ hF2 (t5cG5_cop a b h2 hb hab A B hB hAB hA hc)]
  set d := max A.natDegree B.natDegree with hd
  have hAd : A.natDegree ≤ d := le_max_left _ _
  have hBd : B.natDegree ≤ d := le_max_right _ _
  set α := A.coeff d
  set β := B.coeff d
  have hne : ¬(α = 0 ∧ β = 0) := by
    rintro ⟨h1, h1'⟩
    rcases le_total B.natDegree A.natDegree with c | c
    · have : d = A.natDegree := by omega
      have h1 : A.coeff d = 0 := h1
      rw [this] at h1; exact hA (leadingCoeff_eq_zero.mp h1)
    · have : d = B.natDegree := by omega
      have h1' : B.coeff d = 0 := h1'
      rw [this] at h1'; exact hB (leadingCoeff_eq_zero.mp h1')
  obtain ⟨dAA, cAA⟩ := t5cG5_hm A A d d hAd hAd
  obtain ⟨dBB, cBB⟩ := t5cG5_hm B B d d hBd hBd
  obtain ⟨dbBB, cbBB⟩ := t5cG5_Cm b (B * B) (d + d) dBB
  obtain ⟨daA, caA⟩ := t5cG5_Cm a A d hAd
  obtain ⟨daAB, caAB⟩ := t5cG5_hm (C a * A) B d d daA hBd
  obtain ⟨d4A, c4A⟩ := t5cG5_Cm 4 A d hAd
  obtain ⟨d4AB, c4AB⟩ := t5cG5_hm (C 4 * A) B d d d4A hBd
  have dE : (A * A - C b * (B * B)).natDegree ≤ d + d :=
    (natDegree_sub_le _ _).trans (max_le dAA dbBB)
  have cE : (A * A - C b * (B * B)).coeff (d + d) = α * α - b * (β * β) := by
    rw [coeff_sub, cAA, cbBB, cBB]
  have dG : (A * A + C a * A * B + C b * (B * B)).natDegree ≤ d + d :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dAA daAB)) dbBB)
  have cG : (A * A + C a * A * B + C b * (B * B)).coeff (d + d) = α * α + a * α * β + b * (β * β) := by
    rw [coeff_add, coeff_add, cAA, caAB, caA, cbBB, cBB]
  obtain ⟨dF1, cF1⟩ := t5cG5_hm _ _ _ _ dE dE
  obtain ⟨dF2, cF2⟩ := t5cG5_hm _ _ _ _ d4AB dG
  rw [cE] at cF1
  rw [cG, c4AB, c4A] at cF2
  have e1 : (A ^ 2 - C b * B ^ 2) ^ 2 = (A * A - C b * (B * B)) * (A * A - C b * (B * B)) := by ring
  have e2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) =
      C 4 * A * B * (A * A + C a * A * B + C b * (B * B)) := by ring
  have e4 : 4 * d = d + d + (d + d) := by omega
  rw [e1, e2, e4]
  apply le_antisymm (max_le dF1 dF2)
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have z1 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  have z2 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  rw [cF1] at z1
  rw [cF2] at z2
  exact t5cG5_alg a b α β h2 hb hab hne z1 (by linear_combination z2)
end

/-! ===== PC_G6.lean ===== -/
section


open Polynomial


theorem t5cG6_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem t5cG6_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2

theorem t5cG6_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩

theorem t5cG6_tweq {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  obtain ⟨h, -⟩ := hP
  have h1 := h.1
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  dsimp only at h1
  have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
      algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))

theorem t5cG6_twneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    ∃ h, -P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * (-g)) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine t5cG6_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring

theorem t5cG6_twunique {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (P : W.Point) (x g x' g' : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h)
    (hP' : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x') (F ^ 2 * g') h) :
    x = x' ∧ g = g' := by
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨h2, h⟩ := hP'
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h
  obtain ⟨e1, e2⟩ := h
  exact ⟨mul_left_cancel₀ hF0 e1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e2⟩

theorem t5cG6_const {K : Type*} [Field K] (a b : K) (x : RatFunc K)
    (hcub : x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x = 0) :
    ∃ c : K, x = algebraMap K (RatFunc K) c := by
  have hd0 : algebraMap K[X] (RatFunc K) (RatFunc.denom x) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (RatFunc.denom_ne_zero x)
  have hN : algebraMap K[X] (RatFunc K) (RatFunc.num x) =
      x * algebraMap K[X] (RatFunc K) (RatFunc.denom x) :=
    (div_eq_iff hd0).mp (RatFunc.num_div_denom x)
  have hP : RatFunc.num x ^ 3 + C a * RatFunc.num x ^ 2 * RatFunc.denom x +
      C b * RatFunc.num x * RatFunc.denom x ^ 2 = 0 := by
    apply RatFunc.algebraMap_injective K
    simp only [map_add, map_mul, map_pow, map_zero, t5cG6_amC]
    rw [hN]
    linear_combination (algebraMap K[X] (RatFunc K) (RatFunc.denom x)) ^ 3 * hcub
  have hdvd : RatFunc.denom x ∣ RatFunc.num x ^ 3 :=
    ⟨-(C a * RatFunc.num x ^ 2 + C b * RatFunc.num x * RatFunc.denom x), by linear_combination hP⟩
  have hu : IsUnit (RatFunc.denom x) :=
    ((RatFunc.isCoprime_num_denom x).pow_left (m := 3)).isUnit_of_dvd' hdvd dvd_rfl
  have hd1 : RatFunc.denom x = 1 := (RatFunc.monic_denom x).eq_one_of_isUnit hu
  rw [hd1] at hP hN
  rw [map_one, mul_one] at hN
  have key : ∃ c : K, RatFunc.num x = C c := by
    by_cases hn : RatFunc.num x = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    by_cases hna : RatFunc.num x + C a = 0
    · exact ⟨-a, by rw [eq_neg_of_add_eq_zero_left hna, map_neg]⟩
    have h2 : RatFunc.num x * (RatFunc.num x * (RatFunc.num x + C a) + C b) = 0 := by
      linear_combination hP
    have q := (mul_eq_zero.mp h2).resolve_left hn
    have hm : RatFunc.num x * (RatFunc.num x + C a) = -C b := by linear_combination q
    have hdeg := congrArg natDegree hm
    rw [natDegree_mul hn hna, natDegree_neg, natDegree_C] at hdeg
    exact ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  obtain ⟨c, hc⟩ := key
  exact ⟨c, by rw [← hN, hc, t5cG6_amC]⟩

theorem t5cG6_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG6_Fne a b
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun e => hx (mul_left_cancel₀ hF0 e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    rw [div_eq_iff (sub_ne_zero.mpr hFx)]
    linear_combination F ^ 2 * hlam
  refine t5cG6_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring

theorem t5cG6_chord_sumprod {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 x3 g3 x4 g4 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h)) (hx : x1 ≠ x2)
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h)) (hP4 : (∃ h, P1 - P2 = WeierstrassCurve.Affine.Point.some (F * (x4)) (F ^ 2 * (g4)) h)) :
    (x1 - x2) ^ 2 * (x3 + x4) = 2 * ((x1 * x2 + algebraMap K (RatFunc K) b) * (x1 + x2) +
        2 * algebraMap K (RatFunc K) a * x1 * x2) ∧
      (x1 - x2) ^ 2 * (x3 * x4) = (x1 * x2 - algebraMap K (RatFunc K) b) ^ 2 := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG6_Fne a b
  have e1 := t5cG6_tweq a b F hF0 W hW P1 x1 g1 hP1
  have e2 := t5cG6_tweq a b F hF0 W hW P2 x2 g2 hP2
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hd' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hS := t5cG6_chord a b F hF W hW P1 P2 x1 g1 x2 g2 ((g2 - g1) / (x2 - x1)) _ _ hP1 hP2 hx
    (div_mul_cancel₀ _ hd) rfl rfl
  have hD := t5cG6_chord a b F hF W hW P1 (-P2) x1 g1 x2 (-g2) ((-g2 - g1) / (x2 - x1)) _ _ hP1
    (t5cG6_twneg a b F W hW P2 x2 g2 hP2) hx (div_mul_cancel₀ _ hd) rfl rfl
  rw [← sub_eq_add_neg] at hD
  have u3 := (t5cG6_twunique F hF0 W (P1 + P2) x3 g3 _ _ hP3 hS).1
  have u4 := (t5cG6_twunique F hF0 W (P1 - P2) x4 g4 _ _ hP4 hD).1
  have k3 : (x1 - x2) ^ 2 * x3 = F * (g2 - g1) ^ 2 -
      (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [u3]
    field_simp
    ring
  have k4 : (x1 - x2) ^ 2 * x4 = F * (g2 + g1) ^ 2 -
      (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [u4]
    field_simp
    ring
  constructor
  · linear_combination k3 + k4 + 2 * e1 + 2 * e2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    linear_combination ((x1 - x2) ^ 2 * x4) * k3 +
      (F * (g2 - g1) ^ 2 - (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * k4 +
      (-(F * g2 ^ 2 - F * g1 ^ 2 +
        (x2 ^ 3 + algebraMap K (RatFunc K) a * x2 ^ 2 + algebraMap K (RatFunc K) b * x2) -
        (x1 ^ 3 + algebraMap K (RatFunc K) a * x1 ^ 2 + algebraMap K (RatFunc K) b * x1)) -
        2 * (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * e1 +
      ((F * g2 ^ 2 - F * g1 ^ 2 +
        (x2 ^ 3 + algebraMap K (RatFunc K) a * x2 ^ 2 + algebraMap K (RatFunc K) b * x2) -
        (x1 ^ 3 + algebraMap K (RatFunc K) a * x1 ^ 2 + algebraMap K (RatFunc K) b * x1)) -
        2 * (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * e2

theorem t5cG6_dbl {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (g = 0 → P + P = 0 ∧ ∃ c : K, x = algebraMap K (RatFunc K) c) ∧
    (g ≠ 0 → x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x ≠ 0 ∧
      ∃ g' : RatFunc K, (∃ h, P + P = WeierstrassCurve.Affine.Point.some (F * ((x ^ 2 - algebraMap K (RatFunc K) b) ^ 2 / (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x)))) (F ^ 2 * (g')) h)) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG6_Fne a b
  have he := t5cG6_tweq a b F hF0 W hW P x g hP
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  have ha4 : W.a₄ = algebraMap K (RatFunc K) b * F ^ 2 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · subst hg
    refine ⟨WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_, ?_⟩
    · simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
      ring
    · refine t5cG6_const a b x ?_
      rw [← he]
      ring
  · have hc : x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x ≠ 0 := by
      rw [← he]
      exact mul_ne_zero hF0 (pow_ne_zero 2 hg)
    refine ⟨hc, ?_⟩
    have h2' : (2 : RatFunc K) ≠ 0 := by
      have := (map_ne_zero (algebraMap K (RatFunc K))).mpr h2
      rwa [map_ofNat] at this
    have h4 : (4 : RatFunc K) ≠ 0 := by
      rw [show (4 : RatFunc K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2' h2'
    have hy : F ^ 2 * g ≠ W.negY (F * x) (F ^ 2 * g) := by
      intro e
      simp only [WeierstrassCurve.Affine.negY, ha1, ha3] at e
      have e' : (2 * F ^ 2) * g = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with e'' | e''
      · exact mul_ne_zero h2' (pow_ne_zero 2 hF0) e''
      · exact hg e''
    have hden : F ^ 2 * g - W.negY (F * x) (F ^ 2 * g) ≠ 0 := sub_ne_zero.mpr hy
    have hsl : W.slope (F * x) (F * x) (F ^ 2 * g) (F ^ 2 * g) =
        (3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) / (2 * g) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_eq_div_iff hden (mul_ne_zero h2' hg)]
      simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3, ha4]
      ring
    have hl2 : ((3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) /
        (2 * g)) ^ 2 * (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
          algebraMap K (RatFunc K) b * x)) =
        F * (3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) ^ 2 := by
      rw [← he, div_pow]
      field_simp
      ring
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    refine ⟨W.addY (F * x) (F * x) (F ^ 2 * g) (W.slope (F * x) (F * x) (F ^ 2 * g) (F ^ 2 * g)) /
      F ^ 2, t5cG6_of _ _ rfl ?_ ?_⟩
    · rw [WeierstrassCurve.Affine.addX, hsl, ha1, ha2, zero_mul, add_zero, mul_div_assoc',
        eq_div_iff (mul_ne_zero h4 hc)]
      linear_combination hl2
    · field_simp



theorem t5cG6_numden {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (RatFunc.num (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree = A.natDegree ∧
    (RatFunc.denom (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree = B.natDegree := by
  set x := algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B with hxdef
  have hx : x.num * B = A * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr rfl
  have hc := RatFunc.isCoprime_num_denom x
  have h1 : x.num ∣ A := hc.dvd_of_dvd_mul_right ⟨B, by rw [← hx]⟩
  have h2 : A ∣ x.num := hAB.dvd_of_dvd_mul_right ⟨x.denom, by rw [hx]⟩
  have h3 : x.denom ∣ B := hc.symm.dvd_of_dvd_mul_left ⟨A, by rw [hx, mul_comm]⟩
  have h4 : B ∣ x.denom := hAB.symm.dvd_of_dvd_mul_left ⟨x.num, by rw [← hx, mul_comm]⟩
  exact ⟨natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h1 h2)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h3 h4))⟩

theorem t5cG6_ht_coprime {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) =
      max A.natDegree B.natDegree := by
  obtain ⟨h1, h2⟩ := t5cG6_numden A B hB hAB
  rw [h1, h2]

theorem t5cG6_le_mul {K : Type*} [Field K] (h T : K[X]) (hh : h ≠ 0) :
    T.natDegree ≤ (h * T).natDegree := by
  by_cases hT : T = 0
  · simp [hT]
  · rw [natDegree_mul hh hT]; omega

theorem t5cG6_cert {K : Type*} [Field K] (A1 B1 A2 B2 : K[X]) (h1 : IsCoprime A1 B1)
    (h2 : IsCoprime A2 B2) : ∃ e e' e'' : K[X],
      e * (A1 * A2) + e' * (B1 * B2) + e'' * (A1 * B2 + A2 * B1) = 1 := by
  obtain ⟨u, v, hu⟩ := h1
  obtain ⟨u', v', hu'⟩ := h2
  refine ⟨u * u' * ((u * u' * (A1 * A2) + v * v' * (B1 * B2)) + 2 * (u * v' * (A1 * B2) + v * u' * (A2 * B1)))
      + B1 * B2 * (2 * u * u' * v * v' - (u * v') ^ 2 - (v * u') ^ 2),
    v * v' * ((u * u' * (A1 * A2) + v * v' * (B1 * B2)) + 2 * (u * v' * (A1 * B2) + v * u' * (A2 * B1))),
    (u * v') ^ 2 * (A1 * B2) + (v * u') ^ 2 * (A2 * B1), ?_⟩
  linear_combination ((u * A1 + v * B1) * (u' * A2 + v' * B2) + 1) * (u' * A2 + v' * B2) * hu
    + ((u * A1 + v * B1) * (u' * A2 + v' * B2) + 1) * hu'

theorem t5cG6_unit_deg {K : Type*} [Field K] (B : K[X]) (h : IsCoprime 0 B) : B.natDegree = 0 :=
  natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)

theorem t5cG6_degkey {K : Type*} [Field K] (A1 B1 A2 B2 : K[X]) (h1 : IsCoprime A1 B1)
    (h2 : IsCoprime A2 B2) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (A1 * A2).natDegree ∨
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (B1 * B2).natDegree ∨
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (A1 * B2 + A2 * B1).natDegree := by
  by_cases hA1 : A1 = 0
  · subst hA1
    have hb1 := t5cG6_unit_deg B1 h1
    simp only [zero_mul, zero_add]
    rcases le_or_gt B2.natDegree A2.natDegree with c2 | c2
    · right; right
      by_cases hA2 : A2 = 0
      · subst hA2; simp only [natDegree_zero] at c2 ⊢; omega
      · rw [natDegree_mul hA2 hB1]; simp only [natDegree_zero]; omega
    · right; left
      rw [natDegree_mul hB1 hB2]; simp only [natDegree_zero]; omega
  by_cases hA2 : A2 = 0
  · subst hA2
    have hb2 := t5cG6_unit_deg B2 h2
    simp only [zero_mul, mul_zero, add_zero]
    rcases le_or_gt B1.natDegree A1.natDegree with c1 | c1
    · right; right
      rw [natDegree_mul hA1 hB2]; simp only [natDegree_zero]; omega
    · right; left
      rw [natDegree_mul hB1 hB2]; simp only [natDegree_zero]; omega
  rcases le_or_gt B1.natDegree A1.natDegree with c1 | c1 <;>
    rcases le_or_gt B2.natDegree A2.natDegree with c2 | c2
  · left; rw [natDegree_mul hA1 hA2]; omega
  · right; right
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_mul hA1 hB2]
    · omega
    · rw [natDegree_mul hA2 hB1]; omega
  · right; right
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_mul hA2 hB1]
    · omega
    · rw [natDegree_mul hA1 hB2]; omega
  · right; left; rw [natDegree_mul hB1 hB2]; omega

theorem t5cG6_pair {K : Type*} [Field K] (z1 z2 : RatFunc K) (W0 W1 W2 : K[X]) (hW0 : W0 ≠ 0)
    (h1 : algebraMap K[X] (RatFunc K) W0 * (z1 + z2) = algebraMap K[X] (RatFunc K) W1)
    (h2 : algebraMap K[X] (RatFunc K) W0 * (z1 * z2) = algebraMap K[X] (RatFunc K) W2) (d : ℕ)
    (hd0 : W0.natDegree ≤ d) (hd1 : W1.natDegree ≤ d) (hd2 : W2.natDegree ≤ d) :
    (max (RatFunc.num (z1)).natDegree (RatFunc.denom (z1)).natDegree) + (max (RatFunc.num (z2)).natDegree (RatFunc.denom (z2)).natDegree) ≤ d := by
  set A1 := RatFunc.num z1
  set B1 := RatFunc.denom z1
  set A2 := RatFunc.num z2
  set B2 := RatFunc.denom z2
  have hB1 : B1 ≠ 0 := RatFunc.denom_ne_zero z1
  have hB2 : B2 ≠ 0 := RatFunc.denom_ne_zero z2
  have hc1 : IsCoprime A1 B1 := RatFunc.isCoprime_num_denom z1
  have hc2 : IsCoprime A2 B2 := RatFunc.isCoprime_num_denom z2
  have e1 : z1 = algebraMap K[X] (RatFunc K) A1 / algebraMap K[X] (RatFunc K) B1 :=
    (RatFunc.num_div_denom z1).symm
  have e2 : z2 = algebraMap K[X] (RatFunc K) A2 / algebraMap K[X] (RatFunc K) B2 :=
    (RatFunc.num_div_denom z2).symm
  have hb1 : algebraMap K[X] (RatFunc K) B1 ≠ 0 := RatFunc.algebraMap_ne_zero hB1
  have hb2 : algebraMap K[X] (RatFunc K) B2 ≠ 0 := RatFunc.algebraMap_ne_zero hB2
  have k1 : W0 * (A1 * B2 + A2 * B1) = W1 * (B1 * B2) := by
    apply RatFunc.algebraMap_injective K
    rw [e1, e2] at h1
    simp only [map_mul, map_add]
    rw [← h1]; field_simp
  have k2 : W0 * (A1 * A2) = W2 * (B1 * B2) := by
    apply RatFunc.algebraMap_injective K
    rw [e1, e2] at h2
    simp only [map_mul]
    rw [← h2]; field_simp
  obtain ⟨e, e', e'', he⟩ := t5cG6_cert A1 B1 A2 B2 hc1 hc2
  set h := e' * W0 + e * W2 + e'' * W1 with hh
  have hQ : B1 * B2 ≠ 0 := mul_ne_zero hB1 hB2
  have hW0' : W0 = B1 * B2 * h := by
    linear_combination (-W0) * he + e * k2 + e'' * k1
  have hh0 : h ≠ 0 := by rintro hz; rw [hz, mul_zero] at hW0'; exact hW0 hW0'
  have hW2' : W2 = h * (A1 * A2) := by
    apply mul_left_cancel₀ hQ
    linear_combination (-1 : K[X]) * k2 + (A1 * A2) * hW0'
  have hW1' : W1 = h * (A1 * B2 + A2 * B1) := by
    apply mul_left_cancel₀ hQ
    linear_combination (-1 : K[X]) * k1 + (A1 * B2 + A2 * B1) * hW0'
  rcases t5cG6_degkey A1 B1 A2 B2 hc1 hc2 hB1 hB2 with k | k | k
  · have := t5cG6_le_mul h (A1 * A2) hh0; rw [← hW2'] at this; omega
  · have := t5cG6_le_mul h (B1 * B2) hh0; rw [show h * (B1 * B2) = B1 * B2 * h by ring, ← hW0'] at this; omega
  · have := t5cG6_le_mul h (A1 * B2 + A2 * B1) hh0; rw [← hW1'] at this; omega

theorem t5cG6_hm {K : Type*} [Field K] (p q : K[X]) (m n : ℕ) (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n ∧ (p * q).coeff (m + n) = p.coeff m * q.coeff n :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp hq), coeff_mul_add_eq_of_natDegree_le hp hq⟩

theorem t5cG6_Cm {K : Type*} [Field K] (c : K) (p : K[X]) (m : ℕ) (hp : p.natDegree ≤ m) :
    (C c * p).natDegree ≤ m ∧ (C c * p).coeff m = c * p.coeff m :=
  ⟨(natDegree_C_mul_le c p).trans hp, coeff_C_mul p⟩

theorem t5cG6_alg {K : Type*} [Field K] (a b α β : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0)
    (hab : a ^ 2 - 4 * b ≠ 0) (hne : ¬(α = 0 ∧ β = 0))
    (e1 : (α * α - b * (β * β)) * (α * α - b * (β * β)) = 0)
    (e2 : 4 * α * β * (α * α + a * α * β + b * (β * β)) = 0) : False := by
  have f1 : α * α - b * (β * β) = 0 := mul_self_eq_zero.mp e1
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun h => hne ⟨hα, h⟩
    rw [hα] at f1
    have : b * (β * β) = 0 := by linear_combination -f1
    rcases mul_eq_zero.mp this with h | h
    · exact hb h
    · exact hβ (mul_self_eq_zero.mp h)
  by_cases hβ : β = 0
  · rw [hβ] at f1
    exact hα (mul_self_eq_zero.mp (by linear_combination f1))
  have f2 : α * α + a * α * β + b * (β * β) = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h4
        · exact absurd h hα
      · exact absurd h hβ
    · exact h
  have f3 : β * (a * α + 2 * b * β) = 0 := by linear_combination f2 - f1
  have f4 : a * α + 2 * b * β = 0 := by
    rcases mul_eq_zero.mp f3 with h | h
    · exact absurd h hβ
    · exact h
  have f5 : (b * (β * β)) * (a ^ 2 - 4 * b) = 0 := by
    linear_combination (-a ^ 2) * f1 + (a * α - 2 * b * β) * f4
  rcases mul_eq_zero.mp f5 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hb h
    · exact hβ (mul_self_eq_zero.mp h)
  · exact hab h

theorem t5cG6_cop {K : Type*} [Field K] (a b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) (hA : A ≠ 0)
    (hc : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0) :
    IsCoprime ((A ^ 2 - C b * B ^ 2) ^ 2) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hC4 : IsUnit (C (4 : K)) := isUnit_C.mpr (Ne.isUnit h4)
  have hCb : IsUnit (C b) := isUnit_C.mpr (Ne.isUnit hb)
  have hCd : IsUnit (C (b * (4 * b - a ^ 2))) := by
    refine isUnit_C.mpr (Ne.isUnit (mul_ne_zero hb ?_))
    intro h; apply hab; linear_combination -h
  have hF2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hC4.ne_zero hA) hB) hc
  apply isCoprime_of_prime_dvd (fun h => hF2 h.2)
  intro z hz hz1 hz2
  have hE : z ∣ A ^ 2 - C b * B ^ 2 := hz.dvd_of_dvd_pow hz1
  have noB : ¬ z ∣ B := by
    intro hzB
    have : z ∣ A ^ 2 := by
      have := dvd_add hE (dvd_mul_of_dvd_right (dvd_pow hzB two_ne_zero) (C b))
      rwa [sub_add_cancel] at this
    exact hz.not_isUnit (hAB.isUnit_of_dvd' (hz.dvd_of_dvd_pow this) hzB)
  have noA : ¬ z ∣ A := by
    intro hzA
    have : z ∣ C b * B ^ 2 := by
      have := dvd_sub (dvd_pow hzA two_ne_zero) hE
      rwa [sub_sub_cancel] at this
    exact noB (hz.dvd_of_dvd_pow ((hCb.dvd_mul_left).mp this))
  rcases hz.dvd_or_dvd hz2 with h | h
  · rcases hz.dvd_or_dvd h with h | h
    · rcases hz.dvd_or_dvd h with h | h
      · exact hz.not_isUnit (isUnit_of_dvd_unit h hC4)
      · exact noA h
    · exact noB h
  · have hd : z ∣ B * (C a * A + 2 * C b * B) := by
      have := dvd_sub h hE
      rwa [show A ^ 2 + C a * A * B + C b * B ^ 2 - (A ^ 2 - C b * B ^ 2) =
        B * (C a * A + 2 * C b * B) by ring] at this
    rcases hz.dvd_or_dvd hd with h' | h'
    · exact noB h'
    · have := dvd_sub (dvd_mul_of_dvd_right hE (C a ^ 2)) (dvd_mul_of_dvd_right h' (C a * A - 2 * C b * B))
      rw [show C a ^ 2 * (A ^ 2 - C b * B ^ 2) - (C a * A - 2 * C b * B) * (C a * A + 2 * C b * B) =
        C (b * (4 * b - a ^ 2)) * B ^ 2 by
          simp only [map_mul, map_sub, map_pow, map_ofNat]; ring] at this
      exact noB (hz.dvd_of_dvd_pow ((hCd.dvd_mul_left).mp this))

theorem t5cG6_dbl_deg {K : Type*} [Field K] (a b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) (hA : A ≠ 0)
    (hc : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) / algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) / algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)))).natDegree) =
      4 * max A.natDegree B.natDegree := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hF2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by rwa [Ne, C_eq_zero]) hA) hB) hc
  rw [t5cG6_ht_coprime _ _ hF2 (t5cG6_cop a b h2 hb hab A B hB hAB hA hc)]
  set d := max A.natDegree B.natDegree with hd
  have hAd : A.natDegree ≤ d := le_max_left _ _
  have hBd : B.natDegree ≤ d := le_max_right _ _
  set α := A.coeff d
  set β := B.coeff d
  have hne : ¬(α = 0 ∧ β = 0) := by
    rintro ⟨h1, h1'⟩
    rcases le_total B.natDegree A.natDegree with c | c
    · have : d = A.natDegree := by omega
      have h1 : A.coeff d = 0 := h1
      rw [this] at h1; exact hA (leadingCoeff_eq_zero.mp h1)
    · have : d = B.natDegree := by omega
      have h1' : B.coeff d = 0 := h1'
      rw [this] at h1'; exact hB (leadingCoeff_eq_zero.mp h1')
  obtain ⟨dAA, cAA⟩ := t5cG6_hm A A d d hAd hAd
  obtain ⟨dBB, cBB⟩ := t5cG6_hm B B d d hBd hBd
  obtain ⟨dbBB, cbBB⟩ := t5cG6_Cm b (B * B) (d + d) dBB
  obtain ⟨daA, caA⟩ := t5cG6_Cm a A d hAd
  obtain ⟨daAB, caAB⟩ := t5cG6_hm (C a * A) B d d daA hBd
  obtain ⟨d4A, c4A⟩ := t5cG6_Cm 4 A d hAd
  obtain ⟨d4AB, c4AB⟩ := t5cG6_hm (C 4 * A) B d d d4A hBd
  have dE : (A * A - C b * (B * B)).natDegree ≤ d + d :=
    (natDegree_sub_le _ _).trans (max_le dAA dbBB)
  have cE : (A * A - C b * (B * B)).coeff (d + d) = α * α - b * (β * β) := by
    rw [coeff_sub, cAA, cbBB, cBB]
  have dG : (A * A + C a * A * B + C b * (B * B)).natDegree ≤ d + d :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dAA daAB)) dbBB)
  have cG : (A * A + C a * A * B + C b * (B * B)).coeff (d + d) = α * α + a * α * β + b * (β * β) := by
    rw [coeff_add, coeff_add, cAA, caAB, caA, cbBB, cBB]
  obtain ⟨dF1, cF1⟩ := t5cG6_hm _ _ _ _ dE dE
  obtain ⟨dF2, cF2⟩ := t5cG6_hm _ _ _ _ d4AB dG
  rw [cE] at cF1
  rw [cG, c4AB, c4A] at cF2
  have e1 : (A ^ 2 - C b * B ^ 2) ^ 2 = (A * A - C b * (B * B)) * (A * A - C b * (B * B)) := by ring
  have e2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) =
      C 4 * A * B * (A * A + C a * A * B + C b * (B * B)) := by ring
  have e4 : 4 * d = d + d + (d + d) := by omega
  rw [e1, e2, e4]
  apply le_antisymm (max_le dF1 dF2)
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have z1 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  have z2 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  rw [cF1] at z1
  rw [cF2] at z2
  exact t5cG6_alg a b α β h2 hb hab hne z1 (by linear_combination z2)

theorem t5cG6_tw_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG6_Fne a b
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    refine ⟨u / F, v / F ^ 2, t5cG6_of _ h rfl ?_ ?_⟩
    · field_simp
    · field_simp

theorem t5cG6_tw_xeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x g1 g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g1)) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g2)) h)) : P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl

theorem t5cG6_Dtw {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    Dp P = max (RatFunc.num x).natDegree (RatFunc.denom x).natDegree := by
  obtain ⟨h, rfl⟩ := hP
  rw [hDps, mul_div_cancel_left₀ x hF0]

theorem t5cG6_Dneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) : Dp (-P) = Dp P := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG6_Fne a b
  by_cases hP : P = 0
  · rw [hP, neg_zero]
  obtain ⟨x, g, hxg⟩ := t5cG6_tw_exists a b F hF W hW P hP
  rw [t5cG6_Dtw F hF0 W Dp hDps _ x (-g) (t5cG6_twneg a b F W hW P x g hxg),
    t5cG6_Dtw F hF0 W Dp hDps _ x g hxg]

theorem t5cG6_Dconst {K : Type*} [Field K] (c : K) :
    max (RatFunc.num (algebraMap K (RatFunc K) c)).natDegree
      (RatFunc.denom (algebraMap K (RatFunc K) c)).natDegree = 0 := by
  have e : algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) 1 := by
    rw [map_one, div_one, t5cG6_amC]
  rw [e, t5cG6_ht_coprime _ _ one_ne_zero isCoprime_one_right]
  simp

theorem t5cG6_Ddbl {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) : Dp (P + P) = 4 * Dp P := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG6_Fne a b
  by_cases hP : P = 0
  · rw [hP, add_zero, hDp0]
  obtain ⟨x, g, hxg⟩ := t5cG6_tw_exists a b F hF W hW P hP
  rw [t5cG6_Dtw F hF0 W Dp hDps P x g hxg]
  obtain ⟨hz, hnz⟩ := t5cG6_dbl a b F hF W hW h2 P x g hxg
  by_cases hg : g = 0
  · obtain ⟨h00, c, hc⟩ := hz hg
    rw [h00, hDp0, hc, t5cG6_Dconst]
  obtain ⟨hcx, g', hP2⟩ := hnz hg
  rw [t5cG6_Dtw F hF0 W Dp hDps _ _ g' hP2]
  have hB : RatFunc.denom x ≠ 0 := RatFunc.denom_ne_zero x
  have hAB : IsCoprime (RatFunc.num x) (RatFunc.denom x) := RatFunc.isCoprime_num_denom x
  have hβ : algebraMap K[X] (RatFunc K) (RatFunc.denom x) ≠ 0 := RatFunc.algebraMap_ne_zero hB
  have hx : x * algebraMap K[X] (RatFunc K) (RatFunc.denom x) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x) :=
    (eq_div_iff hβ).mp (RatFunc.num_div_denom x).symm
  set A := RatFunc.num x with hAdef
  set B := RatFunc.denom x with hBdef
  have hcB : (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x) *
      algebraMap K[X] (RatFunc K) B ^ 3 = algebraMap K[X] (RatFunc K) A *
      (algebraMap K[X] (RatFunc K) A ^ 2 + algebraMap K (RatFunc K) a * algebraMap K[X] (RatFunc K) A *
        algebraMap K[X] (RatFunc K) B + algebraMap K (RatFunc K) b * algebraMap K[X] (RatFunc K) B ^ 2) := by
    rw [← hx]; ring
  have hA : A ≠ 0 := by
    intro h0
    have h1 : algebraMap K[X] (RatFunc K) A = 0 := by rw [h0, map_zero]
    rw [h1, zero_mul] at hcB
    exact hcx ((mul_eq_zero.mp hcB).resolve_right (pow_ne_zero 3 hβ))
  have hq : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0 := by
    intro h0
    have h1 : algebraMap K[X] (RatFunc K) A ^ 2 + algebraMap K (RatFunc K) a *
        algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) B +
        algebraMap K (RatFunc K) b * algebraMap K[X] (RatFunc K) B ^ 2 = 0 := by
      have := congrArg (algebraMap K[X] (RatFunc K)) h0
      simpa only [map_add, map_mul, map_pow, map_zero, t5cG6_amC] using this
    rw [h1, mul_zero] at hcB
    exact hcx ((mul_eq_zero.mp hcB).resolve_right (pow_ne_zero 3 hβ))
  have h4K : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h4 : (4 : RatFunc K) ≠ 0 := by
    have := (map_ne_zero (algebraMap K (RatFunc K))).mpr h4K
    rwa [map_ofNat] at this
  have hDn : algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hA) hB) hq)
    rwa [Ne, C_eq_zero]
  have ex : (x ^ 2 - algebraMap K (RatFunc K) b) ^ 2 / (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
      algebraMap K (RatFunc K) b * x)) = algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) /
      algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) := by
    rw [div_eq_div_iff (mul_ne_zero h4 hcx) hDn]
    simp only [map_add, map_mul, map_pow, map_sub, t5cG6_amC, map_ofNat]
    rw [← hx]; ring
  rw [ex, t5cG6_dbl_deg a b h2 hb hab A B hB hAB hA hq]

theorem t5cG6_le {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P Q : W.Point) : Dp (P + Q) + Dp (P - Q) ≤ 2 * Dp P + 2 * Dp Q := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG6_Fne a b
  have hneg := t5cG6_Dneg a b F hF W hW Dp hDps
  have hdbl := t5cG6_Ddbl a b F hF W hW h2 hb hab Dp hDp0 hDps
  by_cases hP : P = 0
  · rw [hP, zero_add, zero_sub, hneg]; omega
  by_cases hQ : Q = 0
  · rw [hQ, add_zero, sub_zero]; omega
  by_cases hPQ : P = Q
  · rw [hPQ, sub_self, hDp0, hdbl]; omega
  by_cases hPQ' : P = -Q
  · rw [hPQ', neg_add_cancel, hDp0, show -Q - Q = -(Q + Q) by abel]
    simp only [hneg, hdbl]; omega
  obtain ⟨x1, g1, h1⟩ := t5cG6_tw_exists a b F hF W hW P hP
  obtain ⟨x2, g2, h2'⟩ := t5cG6_tw_exists a b F hF W hW Q hQ
  have hx : x1 ≠ x2 := by
    rintro rfl
    rcases t5cG6_tw_xeq a b F hF W hW P Q x1 g1 g2 h1 h2' with e | e
    · exact hPQ e
    · exact hPQ' e
  have hS : P + Q ≠ 0 := fun e => hPQ' (eq_neg_of_add_eq_zero_left e)
  have hD : P - Q ≠ 0 := fun e => hPQ (sub_eq_zero.mp e)
  obtain ⟨x3, g3, h3⟩ := t5cG6_tw_exists a b F hF W hW _ hS
  obtain ⟨x4, g4, h4⟩ := t5cG6_tw_exists a b F hF W hW _ hD
  obtain ⟨r1, r2⟩ := t5cG6_chord_sumprod a b F hF W hW P Q x1 g1 x2 g2 x3 g3 x4 g4 h1 h2' hx h3 h4
  rw [t5cG6_Dtw F hF0 W Dp hDps _ _ _ h1, t5cG6_Dtw F hF0 W Dp hDps _ _ _ h2',
    t5cG6_Dtw F hF0 W Dp hDps _ _ _ h3, t5cG6_Dtw F hF0 W Dp hDps _ _ _ h4]
  have hB1 : RatFunc.denom x1 ≠ 0 := RatFunc.denom_ne_zero x1
  have hB2 : RatFunc.denom x2 ≠ 0 := RatFunc.denom_ne_zero x2
  have hβ1 : algebraMap K[X] (RatFunc K) (RatFunc.denom x1) ≠ 0 := RatFunc.algebraMap_ne_zero hB1
  have hβ2 : algebraMap K[X] (RatFunc K) (RatFunc.denom x2) ≠ 0 := RatFunc.algebraMap_ne_zero hB2
  have hx1 : x1 * algebraMap K[X] (RatFunc K) (RatFunc.denom x1) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x1) :=
    (eq_div_iff hβ1).mp (RatFunc.num_div_denom x1).symm
  have hx2 : x2 * algebraMap K[X] (RatFunc K) (RatFunc.denom x2) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x2) :=
    (eq_div_iff hβ2).mp (RatFunc.num_div_denom x2).symm
  set A1 := RatFunc.num x1 with hA1def
  set B1 := RatFunc.denom x1 with hB1def
  set A2 := RatFunc.num x2 with hA2def
  set B2 := RatFunc.denom x2 with hB2def
  set d1 := max A1.natDegree B1.natDegree with hd1
  set d2 := max A2.natDegree B2.natDegree with hd2
  have dA1 : A1.natDegree ≤ d1 := le_max_left _ _
  have dB1 : B1.natDegree ≤ d1 := le_max_right _ _
  have dA2 : A2.natDegree ≤ d2 := le_max_left _ _
  have dB2 : B2.natDegree ≤ d2 := le_max_right _ _
  have du : (A1 * B2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dA1 dB2
  have dv : (A2 * B1).natDegree ≤ d1 + d2 := by
    have := natDegree_mul_le_of_le dA2 dB1; omega
  have dw : (A1 * A2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dA1 dA2
  have dt : (B1 * B2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dB1 dB2
  have dW0 : ((A1 * B2 - A2 * B1) ^ 2).natDegree ≤ 2 * (d1 + d2) := by
    have := natDegree_pow_le_of_le 2 (natDegree_sub_le_of_le du dv)
    rw [max_self] at this; exact this
  have dW2 : ((A1 * A2 - C b * (B1 * B2)) ^ 2).natDegree ≤ 2 * (d1 + d2) := by
    have := natDegree_pow_le_of_le 2 (natDegree_sub_le_of_le dw ((natDegree_C_mul_le b _).trans dt))
    rw [max_self] at this; exact this
  have dW1 : (C 2 * ((A1 * A2 + C b * (B1 * B2)) * (A1 * B2 + A2 * B1) +
      C (2 * a) * (A1 * A2) * (B1 * B2))).natDegree ≤ 2 * (d1 + d2) := by
    refine (natDegree_C_mul_le _ _).trans ?_
    have e1 : (A1 * A2 + C b * (B1 * B2)).natDegree ≤ d1 + d2 :=
      natDegree_add_le_of_degree_le dw ((natDegree_C_mul_le b _).trans dt)
    have e2 : (A1 * B2 + A2 * B1).natDegree ≤ d1 + d2 := natDegree_add_le_of_degree_le du dv
    have e3 := natDegree_mul_le_of_le e1 e2
    have e4 : (C (2 * a) * (A1 * A2) * (B1 * B2)).natDegree ≤ d1 + d2 + (d1 + d2) :=
      natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans dw) dt
    have := natDegree_add_le_of_degree_le e3 e4
    omega
  have hW0 : (A1 * B2 - A2 * B1) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (sub_ne_zero.mpr fun e => hx ?_)
    have e' := congrArg (algebraMap K[X] (RatFunc K)) e
    simp only [map_mul] at e'
    rw [← hx1, ← hx2] at e'
    have : (x1 - x2) * (algebraMap K[X] (RatFunc K) B1 * algebraMap K[X] (RatFunc K) B2) = 0 := by
      linear_combination e'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero hβ1 hβ2))
  have k1 : algebraMap K[X] (RatFunc K) ((A1 * B2 - A2 * B1) ^ 2) * (x3 + x4) =
      algebraMap K[X] (RatFunc K) (C 2 * ((A1 * A2 + C b * (B1 * B2)) * (A1 * B2 + A2 * B1) +
        C (2 * a) * (A1 * A2) * (B1 * B2))) := by
    simp only [map_add, map_mul, map_pow, map_sub, t5cG6_amC, map_ofNat]
    rw [← hx1, ← hx2]
    linear_combination (algebraMap K[X] (RatFunc K) B1 ^ 2 * algebraMap K[X] (RatFunc K) B2 ^ 2) * r1
  have k2 : algebraMap K[X] (RatFunc K) ((A1 * B2 - A2 * B1) ^ 2) * (x3 * x4) =
      algebraMap K[X] (RatFunc K) ((A1 * A2 - C b * (B1 * B2)) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, t5cG6_amC, map_ofNat]
    rw [← hx1, ← hx2]
    linear_combination (algebraMap K[X] (RatFunc K) B1 ^ 2 * algebraMap K[X] (RatFunc K) B2 ^ 2) * r2
  have := t5cG6_pair x3 x4 _ _ _ hW0 k1 k2 (2 * (d1 + d2)) dW0 dW1 dW2
  omega

theorem t5c_parallelogram {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree)) :
    ∀ P Q : W.Point, Dp (P + Q) + Dp (P - Q) = 2 * Dp P + 2 * Dp Q := by
  intro P Q
  have hdbl := t5cG6_Ddbl a b F hF W hW h2 hb hab Dp hDp0 hDps
  have hle := t5cG6_le a b F hF W hW h2 hb hab Dp hDp0 hDps
  have k1 := hle P Q
  have k2 := hle (P + Q) (P - Q)
  rw [show P + Q + (P - Q) = P + P by abel, show P + Q - (P - Q) = Q + Q by abel, hdbl, hdbl] at k2
  omega

end

/-! ===== PC_G7.lean ===== -/
section

open Polynomial

theorem t5cg7_mul2 {R : Type*} [CommRing R] {S A B A1 A2 B1 B2 C1 C2 : R} (hS : S ^ 2 = 13)
    (hA : A = A1 + S * A2) (hB : B = B1 + S * B2) (h1 : C1 = A1 * B1 + 13 * (A2 * B2))
    (h2 : C2 = A1 * B2 + A2 * B1) : A * B = C1 + S * C2 := by
  subst hA hB h1 h2
  linear_combination A2 * B2 * hS

theorem t5cg7_add2 {R : Type*} [CommRing R] {S A B A1 A2 B1 B2 C1 C2 : R}
    (hA : A = A1 + S * A2) (hB : B = B1 + S * B2) (h1 : C1 = A1 + B1)
    (h2 : C2 = A2 + B2) : A + B = C1 + S * C2 := by
  subst hA hB h1 h2
  ring

theorem t5cg7_sub2 {R : Type*} [CommRing R] {S A B A1 A2 B1 B2 C1 C2 : R}
    (hA : A = A1 + S * A2) (hB : B = B1 + S * B2) (h1 : C1 = A1 - B1)
    (h2 : C2 = A2 - B2) : A - B = C1 + S * C2 := by
  subst hA hB h1 h2
  ring

theorem t5cg7_mul4 {R : Type*} [CommRing R] {S K A B A1 A2 A3 A4 B1 B2 B3 B4 C1 C2 C3 C4 : R}
    (hS : S ^ 2 = 13) (hK : K ^ 2 = -13)
    (hA : A = A1 + S * A2 + K * A3 + S * K * A4) (hB : B = B1 + S * B2 + K * B3 + S * K * B4)
    (h1 : C1 = A1 * B1 + 13 * (A2 * B2) - 13 * (A3 * B3) - 169 * (A4 * B4))
    (h2 : C2 = A1 * B2 + A2 * B1 - 13 * (A3 * B4) - 13 * (A4 * B3))
    (h3 : C3 = A1 * B3 + A3 * B1 + 13 * (A2 * B4) + 13 * (A4 * B2))
    (h4 : C4 = A1 * B4 + A4 * B1 + A2 * B3 + A3 * B2) :
    A * B = C1 + S * C2 + K * C3 + S * K * C4 := by
  subst hA hB h1 h2 h3 h4
  linear_combination (A2 * B2 + A2 * B4 * K + A4 * B2 * K + A4 * B4 * K ^ 2) * hS +
    (A3 * B3 + A3 * B4 * S + A4 * B3 * S + 13 * A4 * B4) * hK

theorem t5cg7_add4 {R : Type*} [CommRing R] {S K A B A1 A2 A3 A4 B1 B2 B3 B4 C1 C2 C3 C4 : R}
    (hA : A = A1 + S * A2 + K * A3 + S * K * A4) (hB : B = B1 + S * B2 + K * B3 + S * K * B4)
    (h1 : C1 = A1 + B1) (h2 : C2 = A2 + B2) (h3 : C3 = A3 + B3) (h4 : C4 = A4 + B4) :
    A + B = C1 + S * C2 + K * C3 + S * K * C4 := by
  subst hA hB h1 h2 h3 h4
  ring

theorem t5cg7_sub4 {R : Type*} [CommRing R] {S K A B A1 A2 A3 A4 B1 B2 B3 B4 C1 C2 C3 C4 : R}
    (hA : A = A1 + S * A2 + K * A3 + S * K * A4) (hB : B = B1 + S * B2 + K * B3 + S * K * B4)
    (h1 : C1 = A1 - B1) (h2 : C2 = A2 - B2) (h3 : C3 = A3 - B3) (h4 : C4 = A4 - B4) :
    A - B = C1 + S * C2 + K * C3 + S * K * C4 := by
  subst hA hB h1 h2 h3 h4
  ring

theorem t5cg7_deg4 {K : Type*} [Field K] (s k : K) (a b c d : K[X]) (n : ℕ)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) :
    (a + C s * b + C k * c + C s * C k * d).natDegree ≤ n := by
  rw [← C_mul]
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ha ?_) ?_) ?_
  · exact (natDegree_C_mul_le _ _).trans hb
  · exact (natDegree_C_mul_le _ _).trans hc
  · exact (natDegree_C_mul_le _ _).trans hd

set_option maxHeartbeats 4000000 in
theorem t5cg7_A {R : Type*} [CommRing R] (x Na Nb Da Db Wa Wb : R)
    (hNa : Na = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1) (hNb : Nb = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1) (hDa : Da = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0) (hDb : Db = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0) (hWa : Wa = -(65474062641 * x ^ 18) - 720214689051 * x ^ 17 - 15080859094977 * x ^ 16 - 165343832856072 * x ^ 15 - 1050640458512580 * x ^ 14 - 4664761294752468 * x ^ 13 - 15729437435535252 * x ^ 12 - 42292692879895224 * x ^ 11 - 96164502278594958 * x ^ 10 - 198959377186383138 * x ^ 9 - 393832240765858206 * x ^ 8 - 731973437322501816 * x ^ 7 - 1191864021680562516 * x ^ 6 - 1586200362756213204 * x ^ 5 - 1634893655231489796 * x ^ 4 - 1241490657651286536 * x ^ 3 - 650456005462605225 * x ^ 2 - 209416122313536411 * x ^ 1 - 31157552912233865 * x ^ 0) (hWb : Wb = 458318438487 * x ^ 17 + 6067263138066 * x ^ 16 + 48247109270568 * x ^ 15 + 288823065066432 * x ^ 14 + 1288515541864356 * x ^ 13 + 4360681785141864 * x ^ 12 + 11729970934612632 * x ^ 11 + 26671322714911056 * x ^ 10 + 55181409431575050 * x ^ 9 + 109229410580666220 * x ^ 8 + 203012904648070296 * x ^ 7 + 330563603349888480 * x ^ 6 + 439932826236700836 * x ^ 5 + 453437915682144744 * x ^ 4 + 344327555705478696 * x ^ 3 + 180404036932992912 * x ^ 2 + 58081582070022615 * x ^ 1 + 8641550357157042 * x ^ 0) :
    234*Da^4*Na - 845*Da^4*Nb - 3380*Da^3*Db*Na + 12168*Da^3*Db*Nb + 18252*Da^2*Db^2*Na - 65910*Da^2*Db^2*Nb + 468*Da^2*Na^2 + 6084*Da^2*Nb^2 - 43940*Da*Db^3*Na + 158184*Da*Db^3*Nb + 24336*Da*Db*Na*Nb + 39546*Db^4*Na - 142805*Db^4*Nb + 6084*Db^2*Na^2 + 79092*Db^2*Nb^2 + 117*Na^3 + 4563*Na*Nb^2 + 9*Wa^2*x^3 + 36*Wa^2*x^2 + 18*Wa^2*x - 130*Wa*Wb*x + 117*Wb^2*x^3 + 468*Wb^2*x^2 + 234*Wb^2*x = 0 := by
  subst hNa hNb hDa hDb hWa hWb
  ring

set_option maxHeartbeats 4000000 in
theorem t5cg7_B {R : Type*} [CommRing R] (x Na Nb Da Db Wa Wb : R)
    (hNa : Na = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1) (hNb : Nb = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1) (hDa : Da = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0) (hDb : Db = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0) (hWa : Wa = -(65474062641 * x ^ 18) - 720214689051 * x ^ 17 - 15080859094977 * x ^ 16 - 165343832856072 * x ^ 15 - 1050640458512580 * x ^ 14 - 4664761294752468 * x ^ 13 - 15729437435535252 * x ^ 12 - 42292692879895224 * x ^ 11 - 96164502278594958 * x ^ 10 - 198959377186383138 * x ^ 9 - 393832240765858206 * x ^ 8 - 731973437322501816 * x ^ 7 - 1191864021680562516 * x ^ 6 - 1586200362756213204 * x ^ 5 - 1634893655231489796 * x ^ 4 - 1241490657651286536 * x ^ 3 - 650456005462605225 * x ^ 2 - 209416122313536411 * x ^ 1 - 31157552912233865 * x ^ 0) (hWb : Wb = 458318438487 * x ^ 17 + 6067263138066 * x ^ 16 + 48247109270568 * x ^ 15 + 288823065066432 * x ^ 14 + 1288515541864356 * x ^ 13 + 4360681785141864 * x ^ 12 + 11729970934612632 * x ^ 11 + 26671322714911056 * x ^ 10 + 55181409431575050 * x ^ 9 + 109229410580666220 * x ^ 8 + 203012904648070296 * x ^ 7 + 330563603349888480 * x ^ 6 + 439932826236700836 * x ^ 5 + 453437915682144744 * x ^ 4 + 344327555705478696 * x ^ 3 + 180404036932992912 * x ^ 2 + 58081582070022615 * x ^ 1 + 8641550357157042 * x ^ 0) :
    -65*Da^4*Na + 234*Da^4*Nb + 936*Da^3*Db*Na - 3380*Da^3*Db*Nb - 5070*Da^2*Db^2*Na + 18252*Da^2*Db^2*Nb + 936*Da^2*Na*Nb + 12168*Da*Db^3*Na - 43940*Da*Db^3*Nb + 936*Da*Db*Na^2 + 12168*Da*Db*Nb^2 - 10985*Db^4*Na + 39546*Db^4*Nb + 12168*Db^2*Na*Nb + 351*Na^2*Nb + 1521*Nb^3 - 5*Wa^2*x + 18*Wa*Wb*x^3 + 72*Wa*Wb*x^2 + 36*Wa*Wb*x - 65*Wb^2*x = 0 := by
  subst hNa hNb hDa hDb hWa hWb
  ring

set_option maxHeartbeats 1000000 in
theorem t5cg7_relWa {R : Type*} [CommRing R] (x Na Nb Da Db Na1 Nb1 Da1 Db1 Wa : R)
    (hNa : Na = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1) (hNb : Nb = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1) (hDa : Da = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0) (hDb : Db = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0) (hNa1 : Na1 = -(89813529 * x ^ 12) - 2155524696 * x ^ 11 - 29858008752 * x ^ 10 - 255003893820 * x ^ 9 - 1386870576975 * x ^ 8 - 5011355415456 * x ^ 7 - 12383322810768 * x ^ 6 - 21132201337416 * x ^ 5 - 24658478853255 * x ^ 4 - 19013050541160 * x ^ 3 - 9000857425248 * x ^ 2 - 2230481143644 * x ^ 1 - 184790658481 * x ^ 0) (hNb1 : Nb1 = 386889048 * x ^ 11 + 7650270342 * x ^ 10 + 69911260380 * x ^ 9 + 384171613020 * x ^ 8 + 1389779153568 * x ^ 7 + 3434502442644 * x ^ 6 + 5861017518408 * x ^ 5 + 6839031518280 * x ^ 4 + 5273271432936 * x ^ 3 + 2496388689990 * x ^ 2 + 618624164028 * x ^ 1 + 51251707260 * x ^ 0) (hDa1 : Da1 = 56862 * x ^ 5 + 173745 * x ^ 4 + 1133028 * x ^ 3 + 1914354 * x ^ 2 + 1564290 * x ^ 1 + 450957 * x ^ 0) (hDb1 : Db1 = -(110565 * x ^ 4) - 286416 * x ^ 3 - 532818 * x ^ 2 - 433836 * x ^ 1 - 125073 * x ^ 0)
    (hWa : Wa = -(65474062641 * x ^ 18) - 720214689051 * x ^ 17 - 15080859094977 * x ^ 16 - 165343832856072 * x ^ 15 - 1050640458512580 * x ^ 14 - 4664761294752468 * x ^ 13 - 15729437435535252 * x ^ 12 - 42292692879895224 * x ^ 11 - 96164502278594958 * x ^ 10 - 198959377186383138 * x ^ 9 - 393832240765858206 * x ^ 8 - 731973437322501816 * x ^ 7 - 1191864021680562516 * x ^ 6 - 1586200362756213204 * x ^ 5 - 1634893655231489796 * x ^ 4 - 1241490657651286536 * x ^ 3 - 650456005462605225 * x ^ 2 - 209416122313536411 * x ^ 1 - 31157552912233865 * x ^ 0) :
    Wa = Na1 * Da + 13 * Nb1 * Db - 2 * Na * Da1 - 26 * Nb * Db1 := by
  subst hNa hNb hDa hDb hNa1 hNb1 hDa1 hDb1 hWa
  ring

set_option maxHeartbeats 1000000 in
theorem t5cg7_relWb {R : Type*} [CommRing R] (x Na Nb Da Db Na1 Nb1 Da1 Db1 Wb : R)
    (hNa : Na = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1) (hNb : Nb = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1) (hDa : Da = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0) (hDb : Db = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0) (hNa1 : Na1 = -(89813529 * x ^ 12) - 2155524696 * x ^ 11 - 29858008752 * x ^ 10 - 255003893820 * x ^ 9 - 1386870576975 * x ^ 8 - 5011355415456 * x ^ 7 - 12383322810768 * x ^ 6 - 21132201337416 * x ^ 5 - 24658478853255 * x ^ 4 - 19013050541160 * x ^ 3 - 9000857425248 * x ^ 2 - 2230481143644 * x ^ 1 - 184790658481 * x ^ 0) (hNb1 : Nb1 = 386889048 * x ^ 11 + 7650270342 * x ^ 10 + 69911260380 * x ^ 9 + 384171613020 * x ^ 8 + 1389779153568 * x ^ 7 + 3434502442644 * x ^ 6 + 5861017518408 * x ^ 5 + 6839031518280 * x ^ 4 + 5273271432936 * x ^ 3 + 2496388689990 * x ^ 2 + 618624164028 * x ^ 1 + 51251707260 * x ^ 0) (hDa1 : Da1 = 56862 * x ^ 5 + 173745 * x ^ 4 + 1133028 * x ^ 3 + 1914354 * x ^ 2 + 1564290 * x ^ 1 + 450957 * x ^ 0) (hDb1 : Db1 = -(110565 * x ^ 4) - 286416 * x ^ 3 - 532818 * x ^ 2 - 433836 * x ^ 1 - 125073 * x ^ 0)
    (hWb : Wb = 458318438487 * x ^ 17 + 6067263138066 * x ^ 16 + 48247109270568 * x ^ 15 + 288823065066432 * x ^ 14 + 1288515541864356 * x ^ 13 + 4360681785141864 * x ^ 12 + 11729970934612632 * x ^ 11 + 26671322714911056 * x ^ 10 + 55181409431575050 * x ^ 9 + 109229410580666220 * x ^ 8 + 203012904648070296 * x ^ 7 + 330563603349888480 * x ^ 6 + 439932826236700836 * x ^ 5 + 453437915682144744 * x ^ 4 + 344327555705478696 * x ^ 3 + 180404036932992912 * x ^ 2 + 58081582070022615 * x ^ 1 + 8641550357157042 * x ^ 0) :
    Wb = Na1 * Db + Nb1 * Da - 2 * Na * Db1 - 2 * Nb * Da1 := by
  subst hNa hNb hDa hDb hNa1 hNb1 hDa1 hDb1 hWb
  ring

set_option maxHeartbeats 1000000 in
theorem t5cg7_dNa {R : Type*} [CommRing R] (P P1 : R[X])
    (h : P = -(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1)
    (h1 : P1 = -(89813529 * X ^ 12) - 2155524696 * X ^ 11 - 29858008752 * X ^ 10 - 255003893820 * X ^ 9 - 1386870576975 * X ^ 8 - 5011355415456 * X ^ 7 - 12383322810768 * X ^ 6 - 21132201337416 * X ^ 5 - 24658478853255 * X ^ 4 - 19013050541160 * X ^ 3 - 9000857425248 * X ^ 2 - 2230481143644 * X ^ 1 - 184790658481 * X ^ 0) :
    derivative P = P1 := by
  subst h h1
  simp only [derivative_sub, derivative_neg, derivative_mul, derivative_ofNat, derivative_X_pow, zero_mul, zero_add, map_ofNat, Nat.cast_ofNat, Nat.cast_one, map_one]
  ring

set_option maxHeartbeats 1000000 in
theorem t5cg7_dNb {R : Type*} [CommRing R] (P P1 : R[X])
    (h : P = 32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1)
    (h1 : P1 = 386889048 * X ^ 11 + 7650270342 * X ^ 10 + 69911260380 * X ^ 9 + 384171613020 * X ^ 8 + 1389779153568 * X ^ 7 + 3434502442644 * X ^ 6 + 5861017518408 * X ^ 5 + 6839031518280 * X ^ 4 + 5273271432936 * X ^ 3 + 2496388689990 * X ^ 2 + 618624164028 * X ^ 1 + 51251707260 * X ^ 0) :
    derivative P = P1 := by
  subst h h1
  simp only [derivative_add, derivative_mul, derivative_ofNat, derivative_X_pow, zero_mul, zero_add, map_ofNat, Nat.cast_ofNat, Nat.cast_one, map_one]
  ring

set_option maxHeartbeats 1000000 in
theorem t5cg7_dDa {R : Type*} [CommRing R] (P P1 : R[X])
    (h : P = 9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0)
    (h1 : P1 = 56862 * X ^ 5 + 173745 * X ^ 4 + 1133028 * X ^ 3 + 1914354 * X ^ 2 + 1564290 * X ^ 1 + 450957 * X ^ 0) :
    derivative P = P1 := by
  subst h h1
  simp only [derivative_add, derivative_mul, derivative_ofNat, derivative_X_pow, zero_mul, zero_add, map_ofNat, Nat.cast_ofNat, Nat.cast_one, map_one, Nat.cast_zero, map_zero, mul_zero, add_zero]
  ring

set_option maxHeartbeats 1000000 in
theorem t5cg7_dDb {R : Type*} [CommRing R] (P P1 : R[X])
    (h : P = -(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0)
    (h1 : P1 = -(110565 * X ^ 4) - 286416 * X ^ 3 - 532818 * X ^ 2 - 433836 * X ^ 1 - 125073 * X ^ 0) :
    derivative P = P1 := by
  subst h h1
  simp only [derivative_sub, derivative_neg, derivative_mul, derivative_ofNat, derivative_X_pow, zero_mul, zero_add, map_ofNat, Nat.cast_ofNat, Nat.cast_one, map_one, Nat.cast_zero, map_zero, mul_zero, sub_zero]
  ring

theorem t5cg7_W {R : Type*} [CommRing R] (S Na Nb Da Db Na1 Nb1 Da1 Db1 Wa Wb : R)
    (hS : S ^ 2 = 13)
    (hWa : Wa = Na1 * Da + 13 * Nb1 * Db - 2 * Na * Da1 - 26 * Nb * Db1)
    (hWb : Wb = Na1 * Db + Nb1 * Da - 2 * Na * Db1 - 2 * Nb * Da1) :
    (Na1 + S * Nb1) * (Da + S * Db) - 2 * (Na + S * Nb) * (Da1 + S * Db1) = Wa + S * Wb := by
  rw [hWa, hWb]
  linear_combination (Nb1 * Db - 2 * Nb * Db1) * hS

set_option maxHeartbeats 1000000 in
theorem t5cg7_split {R : Type*} [CommRing R] (S Na Nb Da Db Wa Wb x N D W : R)
    (hS : S ^ 2 = 13) (hN : N = Na + S * Nb) (hD : D = Da + S * Db) (hW : W = Wa + S * Wb)
    (hA : 234*Da^4*Na - 845*Da^4*Nb - 3380*Da^3*Db*Na + 12168*Da^3*Db*Nb + 18252*Da^2*Db^2*Na - 65910*Da^2*Db^2*Nb + 468*Da^2*Na^2 + 6084*Da^2*Nb^2 - 43940*Da*Db^3*Na + 158184*Da*Db^3*Nb + 24336*Da*Db*Na*Nb + 39546*Db^4*Na - 142805*Db^4*Nb + 6084*Db^2*Na^2 + 79092*Db^2*Nb^2 + 117*Na^3 + 4563*Na*Nb^2 + 9*Wa^2*x^3 + 36*Wa^2*x^2 + 18*Wa^2*x - 130*Wa*Wb*x + 117*Wb^2*x^3 + 468*Wb^2*x^2 + 234*Wb^2*x = 0)
    (hB : -65*Da^4*Na + 234*Da^4*Nb + 936*Da^3*Db*Na - 3380*Da^3*Db*Nb - 5070*Da^2*Db^2*Na + 18252*Da^2*Db^2*Nb + 936*Da^2*Na*Nb + 12168*Da*Db^3*Na - 43940*Da*Db^3*Nb + 936*Da*Db*Na^2 + 12168*Da*Db*Nb^2 - 10985*Db^4*Na + 39546*Db^4*Nb + 12168*Db^2*Na*Nb + 351*Na^2*Nb + 1521*Nb^3 - 5*Wa^2*x + 18*Wa*Wb*x^3 + 72*Wa*Wb*x^2 + 36*Wa*Wb*x - 65*Wb^2*x = 0) :
    13 * (9 * N ^ 3 + 36 * N ^ 2 * D ^ 2 + (18 - 5 * S) * N * D ^ 4) +
      (9 * x ^ 3 + 36 * x ^ 2 + (18 - 5 * S) * x) * W ^ 2 = 0 := by
  subst hN hD hW
  linear_combination hA + S * hB + (-65*Da^4*Nb - 260*Da^3*Db*Na - 260*Da^3*Db*Nb*S + 936*Da^3*Db*Nb - 390*Da^2*Db^2*Na*S + 1404*Da^2*Db^2*Na - 390*Da^2*Db^2*Nb*S^2 + 1404*Da^2*Db^2*Nb*S - 5070*Da^2*Db^2*Nb + 468*Da^2*Nb^2 - 260*Da*Db^3*Na*S^2 + 936*Da*Db^3*Na*S - 3380*Da*Db^3*Na - 260*Da*Db^3*Nb*S^3 + 936*Da*Db^3*Nb*S^2 - 3380*Da*Db^3*Nb*S + 12168*Da*Db^3*Nb + 1872*Da*Db*Na*Nb + 936*Da*Db*Nb^2*S - 65*Db^4*Na*S^3 + 234*Db^4*Na*S^2 - 845*Db^4*Na*S + 3042*Db^4*Na - 65*Db^4*Nb*S^4 + 234*Db^4*Nb*S^3 - 845*Db^4*Nb*S^2 + 3042*Db^4*Nb*S - 10985*Db^4*Nb + 468*Db^2*Na^2 + 936*Db^2*Na*Nb*S + 468*Db^2*Nb^2*S^2 + 6084*Db^2*Nb^2 + 351*Na*Nb^2 + 117*Nb^3*S - 5*S*Wb^2*x - 10*Wa*Wb*x + 9*Wb^2*x^3 + 36*Wb^2*x^2 + 18*Wb^2*x) * hS

set_option maxHeartbeats 4000000 in
theorem t5c_D1 {R : Type*} [CommRing R] (s b : R) (hs : s ^ 2 = 13) (hb : 9 * b = 18 - 5 * s)
    (h3 : IsUnit (3 : R)) (N D Wd : R[X])
    (hN : N = (-(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1) + C s * (32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1))
    (hD : D = (9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0) + C s * (-(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0))
    (hWd : Wd = (-(65474062641 * X ^ 18) - 720214689051 * X ^ 17 - 15080859094977 * X ^ 16 - 165343832856072 * X ^ 15 - 1050640458512580 * X ^ 14 - 4664761294752468 * X ^ 13 - 15729437435535252 * X ^ 12 - 42292692879895224 * X ^ 11 - 96164502278594958 * X ^ 10 - 198959377186383138 * X ^ 9 - 393832240765858206 * X ^ 8 - 731973437322501816 * X ^ 7 - 1191864021680562516 * X ^ 6 - 1586200362756213204 * X ^ 5 - 1634893655231489796 * X ^ 4 - 1241490657651286536 * X ^ 3 - 650456005462605225 * X ^ 2 - 209416122313536411 * X ^ 1 - 31157552912233865 * X ^ 0) + C s * (458318438487 * X ^ 17 + 6067263138066 * X ^ 16 + 48247109270568 * X ^ 15 + 288823065066432 * X ^ 14 + 1288515541864356 * X ^ 13 + 4360681785141864 * X ^ 12 + 11729970934612632 * X ^ 11 + 26671322714911056 * X ^ 10 + 55181409431575050 * X ^ 9 + 109229410580666220 * X ^ 8 + 203012904648070296 * X ^ 7 + 330563603349888480 * X ^ 6 + 439932826236700836 * X ^ 5 + 453437915682144744 * X ^ 4 + 344327555705478696 * X ^ 3 + 180404036932992912 * X ^ 2 + 58081582070022615 * X ^ 1 + 8641550357157042 * X ^ 0)) :
    Wd = derivative N * D - 2 * N * derivative D ∧
    (X ^ 3 + C 4 * X ^ 2 + C b * X) * Wd ^ 2 =
      C (-13) * (N ^ 3 + C 4 * N ^ 2 * D ^ 2 + C b * N * D ^ 4) := by
  have hS : C s ^ 2 = (13 : R[X]) := by rw [← map_pow, hs, map_ofNat]
  obtain ⟨Na, hNa⟩ : ∃ q : R[X], q = -(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1 := ⟨_, rfl⟩
  obtain ⟨Nb, hNb⟩ : ∃ q : R[X], q = 32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1 := ⟨_, rfl⟩
  obtain ⟨Da, hDa⟩ : ∃ q : R[X], q = 9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Db, hDb⟩ : ∃ q : R[X], q = -(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Na1, hNa1⟩ : ∃ q : R[X], q = -(89813529 * X ^ 12) - 2155524696 * X ^ 11 - 29858008752 * X ^ 10 - 255003893820 * X ^ 9 - 1386870576975 * X ^ 8 - 5011355415456 * X ^ 7 - 12383322810768 * X ^ 6 - 21132201337416 * X ^ 5 - 24658478853255 * X ^ 4 - 19013050541160 * X ^ 3 - 9000857425248 * X ^ 2 - 2230481143644 * X ^ 1 - 184790658481 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Nb1, hNb1⟩ : ∃ q : R[X], q = 386889048 * X ^ 11 + 7650270342 * X ^ 10 + 69911260380 * X ^ 9 + 384171613020 * X ^ 8 + 1389779153568 * X ^ 7 + 3434502442644 * X ^ 6 + 5861017518408 * X ^ 5 + 6839031518280 * X ^ 4 + 5273271432936 * X ^ 3 + 2496388689990 * X ^ 2 + 618624164028 * X ^ 1 + 51251707260 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Da1, hDa1⟩ : ∃ q : R[X], q = 56862 * X ^ 5 + 173745 * X ^ 4 + 1133028 * X ^ 3 + 1914354 * X ^ 2 + 1564290 * X ^ 1 + 450957 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Db1, hDb1⟩ : ∃ q : R[X], q = -(110565 * X ^ 4) - 286416 * X ^ 3 - 532818 * X ^ 2 - 433836 * X ^ 1 - 125073 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Wa, hWa⟩ : ∃ q : R[X], q = -(65474062641 * X ^ 18) - 720214689051 * X ^ 17 - 15080859094977 * X ^ 16 - 165343832856072 * X ^ 15 - 1050640458512580 * X ^ 14 - 4664761294752468 * X ^ 13 - 15729437435535252 * X ^ 12 - 42292692879895224 * X ^ 11 - 96164502278594958 * X ^ 10 - 198959377186383138 * X ^ 9 - 393832240765858206 * X ^ 8 - 731973437322501816 * X ^ 7 - 1191864021680562516 * X ^ 6 - 1586200362756213204 * X ^ 5 - 1634893655231489796 * X ^ 4 - 1241490657651286536 * X ^ 3 - 650456005462605225 * X ^ 2 - 209416122313536411 * X ^ 1 - 31157552912233865 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ q : R[X], q = 458318438487 * X ^ 17 + 6067263138066 * X ^ 16 + 48247109270568 * X ^ 15 + 288823065066432 * X ^ 14 + 1288515541864356 * X ^ 13 + 4360681785141864 * X ^ 12 + 11729970934612632 * X ^ 11 + 26671322714911056 * X ^ 10 + 55181409431575050 * X ^ 9 + 109229410580666220 * X ^ 8 + 203012904648070296 * X ^ 7 + 330563603349888480 * X ^ 6 + 439932826236700836 * X ^ 5 + 453437915682144744 * X ^ 4 + 344327555705478696 * X ^ 3 + 180404036932992912 * X ^ 2 + 58081582070022615 * X ^ 1 + 8641550357157042 * X ^ 0 := ⟨_, rfl⟩
  have hN2 : N = Na + C s * Nb := by rw [hNa, hNb]; exact hN
  have hD2 : D = Da + C s * Db := by rw [hDa, hDb]; exact hD
  have hW2 : Wd = Wa + C s * Wb := by rw [hWa, hWb]; exact hWd
  have hWa' := t5cg7_relWa X Na Nb Da Db Na1 Nb1 Da1 Db1 Wa hNa hNb hDa hDb hNa1 hNb1 hDa1 hDb1 hWa
  have hWb' := t5cg7_relWb X Na Nb Da Db Na1 Nb1 Da1 Db1 Wb hNa hNb hDa hDb hNa1 hNb1 hDa1 hDb1 hWb
  have hWeq : derivative N * D - 2 * N * derivative D = Wd := by
    rw [hN2, hD2, hW2, derivative_add, derivative_add, derivative_C_mul, derivative_C_mul,
      t5cg7_dNa Na Na1 hNa hNa1, t5cg7_dNb Nb Nb1 hNb hNb1, t5cg7_dDa Da Da1 hDa hDa1,
      t5cg7_dDb Db Db1 hDb hDb1]
    exact t5cg7_W (C s) Na Nb Da Db Na1 Nb1 Da1 Db1 Wa Wb hS hWa' hWb'
  have hE := t5cg7_split (C s) Na Nb Da Db Wa Wb X N D Wd hS hN2 hD2 hW2
    (t5cg7_A X Na Nb Da Db Wa Wb hNa hNb hDa hDb hWa hWb)
    (t5cg7_B X Na Nb Da Db Wa Wb hNa hNb hDa hDb hWa hWb)
  refine ⟨hWeq.symm, ?_⟩
  have h9 : IsUnit (9 : R[X]) := by
    have h3' : IsUnit (3 : R[X]) := by
      have := h3.map C
      rwa [map_ofNat] at this
    have := h3'.mul h3'
    norm_num at this
    exact this
  have hBb : 9 * C b = (18 : R[X]) - 5 * C s := by
    have e := congrArg C hb
    simp only [map_mul, map_sub, map_ofNat] at e
    exact e
  apply h9.mul_left_cancel
  rw [show (C 4 : R[X]) = 4 from map_ofNat C 4, show (C (-13) : R[X]) = -13 by rw [map_neg, map_ofNat]]
  linear_combination hE + (X * Wd ^ 2 + 13 * N * D ^ 4) * hBb

set_option maxHeartbeats 4000000 in
theorem t5cg7_b_1 {R : Type*} [CommRing R] (x vb4 vb5 vb0 vb1 vb8 vb9 : R)
    (hvb4 : vb4 = 567550399103187686667 * x ^ 5 - 2693276313493736378538 * x ^ 4 + 1499995519745335195518 * x ^ 3 - 133448432317740883044 * x ^ 2 + 2044428408015852807 * x ^ 1 - 5114738739249750 * x ^ 0)
    (hvb5 : vb5 = 157410158875122683673 * x ^ 5 - 746980449791868359964 * x ^ 4 + 416023904569851996210 * x ^ 3 - 37011935796298388640 * x ^ 2 + 567022419548572221 * x ^ 1 - 1418573290913064 * x ^ 0)
    (hvb0 : vb0 = -(6908733 * x ^ 13) - 179627058 * x ^ 12 - 2714364432 * x ^ 11 - 25500389382 * x ^ 10 - 154096730775 * x ^ 9 - 626419426932 * x ^ 8 - 1769046115824 * x ^ 7 - 3522033556236 * x ^ 6 - 4931695770651 * x ^ 5 - 4753262635290 * x ^ 4 - 3000285808416 * x ^ 3 - 1115240571822 * x ^ 2 - 184790658481 * x ^ 1)
    (hvb1 : vb1 = 32240754 * x ^ 12 + 695479122 * x ^ 11 + 6991126038 * x ^ 10 + 42685734780 * x ^ 9 + 173722394196 * x ^ 8 + 490643206092 * x ^ 7 + 976836253068 * x ^ 6 + 1367806303656 * x ^ 5 + 1318317858234 * x ^ 4 + 832129563330 * x ^ 3 + 309312082014 * x ^ 2 + 51251707260 * x ^ 1)
    (hvb8 : vb8 = -(3921054171447363176069962911 * x ^ 18) - 17364992790360207632539940586 * x ^ 17 + 42983075463175548693340223616 * x ^ 16 + 296171842774688237186176115808 * x ^ 15 + 380350079675731248718967497620 * x ^ 14 + 71040295406507605445177364168 * x ^ 13 - 105255859717323686518897757904 * x ^ 12 - 38411918692354350958246278912 * x ^ 11 - 2483588005234587546892728066 * x ^ 10 + 291787709869973483314842564 * x ^ 9 + 22306667557537432166733792 * x ^ 8 + 259077275331286196989152 * x ^ 7 - 5626988441651090376252 * x ^ 6 - 21414995308768219704 * x ^ 5 + 23838060784266209520 * x ^ 4 + 8337254270859214272 * x ^ 3 + 1730240406692254665 * x ^ 2 + 158735797325249430 * x ^ 1)
    (hvb9 : vb9 = -(1087504759155802963740216309 * x ^ 18) - 4816182454131258165446631504 * x ^ 17 + 11921360196893420936989813968 * x ^ 16 + 82143289651750481510773975584 * x ^ 15 + 105490131915176530525945883916 * x ^ 14 + 19703032900764118656961873104 * x ^ 13 - 29192723020371837619447780896 * x ^ 12 - 10653549421022266527264910752 * x ^ 11 - 688823385145186582594115046 * x ^ 10 + 80927332510164239195338320 * x ^ 9 + 6186727684465140816201744 * x ^ 8 + 71818533258358090520160 * x ^ 7 - 1596107104107143275908 * x ^ 6 - 31553022040341012432 * x ^ 5 - 6658935858709722432 * x ^ 4 - 2311960990200207840 * x ^ 3 - 479881759340291373 * x ^ 2 - 44025388742889216 * x ^ 1)
    :
    (vb8 = vb4 * vb0 + 13 * (vb5 * vb1)) ∧
    (vb9 = vb4 * vb1 + vb5 * vb0) := by
  subst hvb9 hvb8 hvb1 hvb0 hvb5 hvb4
  exact ⟨by ring, by ring⟩

set_option maxHeartbeats 4000000 in
theorem t5cg7_b_2 {R : Type*} [CommRing R] (x vb6 vb7 vb2 vb3 vb10 vb11 : R)
    (hvb6 : vb6 = 413744240946223823580243 * x ^ 12 + 3796078772056477002610176 * x ^ 11 + 12386603095552267697111139 * x ^ 10 + 17588913938434369037278746 * x ^ 9 + 11460831879411582400418166 * x ^ 8 + 3269172333083620087661472 * x ^ 7 + 414686796627617127876366 * x ^ 6 + 21794035717465091893332 * x ^ 5 + 492464471180467433895 * x ^ 4 + 4451976723403490112 * x ^ 3 + 17202322563929919 * x ^ 2 + 26802482748210 * x ^ 1 + 22100049920 * x ^ 0)
    (hvb7 : vb7 = 114752005819964436397617 * x ^ 12 + 1052842819873078123445790 * x ^ 11 + 3435425583833450207140569 * x ^ 10 + 4878287006519225946517884 * x ^ 9 + 3178662846207633665247042 * x ^ 8 + 906705267330097521059436 * x ^ 7 + 115013423736224982512154 * x ^ 6 + 6044577953598985738392 * x ^ 5 + 136585079405122807485 * x ^ 4 + 1234763256130395030 * x ^ 3 + 4773964673339901 * x ^ 2 + 7955886852108 * x ^ 1 + 6129451008 * x ^ 0)
    (hvb2 : vb2 = 9477 * x ^ 6 + 34749 * x ^ 5 + 283257 * x ^ 4 + 638118 * x ^ 3 + 782145 * x ^ 2 + 450957 * x ^ 1 + 84305 * x ^ 0)
    (hvb3 : vb3 = -(22113 * x ^ 5) - 71604 * x ^ 4 - 177606 * x ^ 3 - 216918 * x ^ 2 - 125073 * x ^ 1 - 23382 * x ^ 0)
    (hvb10 : vb10 = 3921054171447363176069962911 * x ^ 18 + 17364992790360207632539940586 * x ^ 17 - 42983075463175548693340223616 * x ^ 16 - 296171842774688237186176115808 * x ^ 15 - 380350079675731248718967497620 * x ^ 14 - 71040295406507605445177364168 * x ^ 13 + 105255859717323686518897757904 * x ^ 12 + 38411918692354350958246278912 * x ^ 11 + 2483588005234587546892728066 * x ^ 10 - 291787709869973483314842564 * x ^ 9 - 22306667557537432166733792 * x ^ 8 - 259077275331286196989152 * x ^ 7 + 5626988441651090376252 * x ^ 6 + 21414995308768219704 * x ^ 5 - 23838060784266209520 * x ^ 4 - 8337254270859214272 * x ^ 3 - 1730240406692254665 * x ^ 2 - 158735797325249430 * x ^ 1 + 3407872 * x ^ 0)
    (hvb11 : vb11 = 1087504759155802963740216309 * x ^ 18 + 4816182454131258165446631504 * x ^ 17 - 11921360196893420936989813968 * x ^ 16 - 82143289651750481510773975584 * x ^ 15 - 105490131915176530525945883916 * x ^ 14 - 19703032900764118656961873104 * x ^ 13 + 29192723020371837619447780896 * x ^ 12 + 10653549421022266527264910752 * x ^ 11 + 688823385145186582594115046 * x ^ 10 - 80927332510164239195338320 * x ^ 9 - 6186727684465140816201744 * x ^ 8 - 71818533258358090520160 * x ^ 7 + 1596107104107143275908 * x ^ 6 + 31553022040341012432 * x ^ 5 + 6658935858709722432 * x ^ 4 + 2311960990200207840 * x ^ 3 + 479881759340291373 * x ^ 2 + 44025388742889216 * x ^ 1)
    :
    (vb10 = vb6 * vb2 + 13 * (vb7 * vb3)) ∧
    (vb11 = vb6 * vb3 + vb7 * vb2) := by
  subst hvb11 hvb10 hvb3 hvb2 hvb7 hvb6
  exact ⟨by ring, by ring⟩

set_option maxHeartbeats 4000000 in
theorem t5cg7_b_3 {R : Type*} [CommRing R] (x vb8 vb9 vb10 vb11 vb12 vb13 : R)
    (hvb8 : vb8 = -(3921054171447363176069962911 * x ^ 18) - 17364992790360207632539940586 * x ^ 17 + 42983075463175548693340223616 * x ^ 16 + 296171842774688237186176115808 * x ^ 15 + 380350079675731248718967497620 * x ^ 14 + 71040295406507605445177364168 * x ^ 13 - 105255859717323686518897757904 * x ^ 12 - 38411918692354350958246278912 * x ^ 11 - 2483588005234587546892728066 * x ^ 10 + 291787709869973483314842564 * x ^ 9 + 22306667557537432166733792 * x ^ 8 + 259077275331286196989152 * x ^ 7 - 5626988441651090376252 * x ^ 6 - 21414995308768219704 * x ^ 5 + 23838060784266209520 * x ^ 4 + 8337254270859214272 * x ^ 3 + 1730240406692254665 * x ^ 2 + 158735797325249430 * x ^ 1)
    (hvb9 : vb9 = -(1087504759155802963740216309 * x ^ 18) - 4816182454131258165446631504 * x ^ 17 + 11921360196893420936989813968 * x ^ 16 + 82143289651750481510773975584 * x ^ 15 + 105490131915176530525945883916 * x ^ 14 + 19703032900764118656961873104 * x ^ 13 - 29192723020371837619447780896 * x ^ 12 - 10653549421022266527264910752 * x ^ 11 - 688823385145186582594115046 * x ^ 10 + 80927332510164239195338320 * x ^ 9 + 6186727684465140816201744 * x ^ 8 + 71818533258358090520160 * x ^ 7 - 1596107104107143275908 * x ^ 6 - 31553022040341012432 * x ^ 5 - 6658935858709722432 * x ^ 4 - 2311960990200207840 * x ^ 3 - 479881759340291373 * x ^ 2 - 44025388742889216 * x ^ 1)
    (hvb10 : vb10 = 3921054171447363176069962911 * x ^ 18 + 17364992790360207632539940586 * x ^ 17 - 42983075463175548693340223616 * x ^ 16 - 296171842774688237186176115808 * x ^ 15 - 380350079675731248718967497620 * x ^ 14 - 71040295406507605445177364168 * x ^ 13 + 105255859717323686518897757904 * x ^ 12 + 38411918692354350958246278912 * x ^ 11 + 2483588005234587546892728066 * x ^ 10 - 291787709869973483314842564 * x ^ 9 - 22306667557537432166733792 * x ^ 8 - 259077275331286196989152 * x ^ 7 + 5626988441651090376252 * x ^ 6 + 21414995308768219704 * x ^ 5 - 23838060784266209520 * x ^ 4 - 8337254270859214272 * x ^ 3 - 1730240406692254665 * x ^ 2 - 158735797325249430 * x ^ 1 + 3407872 * x ^ 0)
    (hvb11 : vb11 = 1087504759155802963740216309 * x ^ 18 + 4816182454131258165446631504 * x ^ 17 - 11921360196893420936989813968 * x ^ 16 - 82143289651750481510773975584 * x ^ 15 - 105490131915176530525945883916 * x ^ 14 - 19703032900764118656961873104 * x ^ 13 + 29192723020371837619447780896 * x ^ 12 + 10653549421022266527264910752 * x ^ 11 + 688823385145186582594115046 * x ^ 10 - 80927332510164239195338320 * x ^ 9 - 6186727684465140816201744 * x ^ 8 - 71818533258358090520160 * x ^ 7 + 1596107104107143275908 * x ^ 6 + 31553022040341012432 * x ^ 5 + 6658935858709722432 * x ^ 4 + 2311960990200207840 * x ^ 3 + 479881759340291373 * x ^ 2 + 44025388742889216 * x ^ 1)
    (hvb12 : vb12 = 3407872 * x ^ 0)
    (hvb13 : vb13 = 0)
    :
    (vb12 = vb8 + vb10) ∧
    (vb13 = vb9 + vb11) := by
  subst hvb13 hvb12 hvb11 hvb10 hvb9 hvb8
  exact ⟨by ring, by ring⟩

set_option maxHeartbeats 4000000 in
theorem t5c_D2 {R : Type*} [CommRing R] (s : R) (hs : s ^ 2 = 13) (h2 : IsUnit (2 : R))
    (h3 : IsUnit (3 : R)) (h13 : IsUnit (13 : R)) (N D Wd : R[X])
    (hN : N = (-(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1) + C s * (32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1))
    (hD : D = (9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0) + C s * (-(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0))
    (hWd : Wd = (-(65474062641 * X ^ 18) - 720214689051 * X ^ 17 - 15080859094977 * X ^ 16 - 165343832856072 * X ^ 15 - 1050640458512580 * X ^ 14 - 4664761294752468 * X ^ 13 - 15729437435535252 * X ^ 12 - 42292692879895224 * X ^ 11 - 96164502278594958 * X ^ 10 - 198959377186383138 * X ^ 9 - 393832240765858206 * X ^ 8 - 731973437322501816 * X ^ 7 - 1191864021680562516 * X ^ 6 - 1586200362756213204 * X ^ 5 - 1634893655231489796 * X ^ 4 - 1241490657651286536 * X ^ 3 - 650456005462605225 * X ^ 2 - 209416122313536411 * X ^ 1 - 31157552912233865 * X ^ 0) + C s * (458318438487 * X ^ 17 + 6067263138066 * X ^ 16 + 48247109270568 * X ^ 15 + 288823065066432 * X ^ 14 + 1288515541864356 * X ^ 13 + 4360681785141864 * X ^ 12 + 11729970934612632 * X ^ 11 + 26671322714911056 * X ^ 10 + 55181409431575050 * X ^ 9 + 109229410580666220 * X ^ 8 + 203012904648070296 * X ^ 7 + 330563603349888480 * X ^ 6 + 439932826236700836 * X ^ 5 + 453437915682144744 * X ^ 4 + 344327555705478696 * X ^ 3 + 180404036932992912 * X ^ 2 + 58081582070022615 * X ^ 1 + 8641550357157042 * X ^ 0)) :
    ∃ U V : R[X], U * N + V * D = 1 := by
  have hS : C s ^ 2 = (13 : R[X]) := by rw [← map_pow, hs, map_ofNat]
  obtain ⟨t, ht⟩ := ((h2.pow 18).mul h13).exists_right_inv
  obtain ⟨vb0, hvb0⟩ : ∃ q : R[X], q = -(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1 := ⟨_, rfl⟩
  obtain ⟨vb1, hvb1⟩ : ∃ q : R[X], q = 32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1 := ⟨_, rfl⟩
  obtain ⟨vb2, hvb2⟩ : ∃ q : R[X], q = 9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨vb3, hvb3⟩ : ∃ q : R[X], q = -(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0 := ⟨_, rfl⟩
  have hN2 : N = vb0 + C s * vb1 := by rw [hvb0, hvb1]; exact hN
  have hD2 : D = vb2 + C s * vb3 := by rw [hvb2, hvb3]; exact hD
  obtain ⟨vb4, hvb4⟩ : ∃ q : R[X], q = 567550399103187686667 * X ^ 5 - 2693276313493736378538 * X ^ 4 + 1499995519745335195518 * X ^ 3 - 133448432317740883044 * X ^ 2 + 2044428408015852807 * X ^ 1 - 5114738739249750 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨vb5, hvb5⟩ : ∃ q : R[X], q = 157410158875122683673 * X ^ 5 - 746980449791868359964 * X ^ 4 + 416023904569851996210 * X ^ 3 - 37011935796298388640 * X ^ 2 + 567022419548572221 * X ^ 1 - 1418573290913064 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨vb6, hvb6⟩ : ∃ q : R[X], q = 413744240946223823580243 * X ^ 12 + 3796078772056477002610176 * X ^ 11 + 12386603095552267697111139 * X ^ 10 + 17588913938434369037278746 * X ^ 9 + 11460831879411582400418166 * X ^ 8 + 3269172333083620087661472 * X ^ 7 + 414686796627617127876366 * X ^ 6 + 21794035717465091893332 * X ^ 5 + 492464471180467433895 * X ^ 4 + 4451976723403490112 * X ^ 3 + 17202322563929919 * X ^ 2 + 26802482748210 * X ^ 1 + 22100049920 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨vb7, hvb7⟩ : ∃ q : R[X], q = 114752005819964436397617 * X ^ 12 + 1052842819873078123445790 * X ^ 11 + 3435425583833450207140569 * X ^ 10 + 4878287006519225946517884 * X ^ 9 + 3178662846207633665247042 * X ^ 8 + 906705267330097521059436 * X ^ 7 + 115013423736224982512154 * X ^ 6 + 6044577953598985738392 * X ^ 5 + 136585079405122807485 * X ^ 4 + 1234763256130395030 * X ^ 3 + 4773964673339901 * X ^ 2 + 7955886852108 * X ^ 1 + 6129451008 * X ^ 0 := ⟨_, rfl⟩
  have hU0 : vb4 + C s * vb5 = vb4 + C s * vb5 := rfl
  have hV0 : vb6 + C s * vb7 = vb6 + C s * vb7 := rfl
  obtain ⟨vb8, hvb8⟩ : ∃ q : R[X], q = -(3921054171447363176069962911 * X ^ 18) - 17364992790360207632539940586 * X ^ 17 + 42983075463175548693340223616 * X ^ 16 + 296171842774688237186176115808 * X ^ 15 + 380350079675731248718967497620 * X ^ 14 + 71040295406507605445177364168 * X ^ 13 - 105255859717323686518897757904 * X ^ 12 - 38411918692354350958246278912 * X ^ 11 - 2483588005234587546892728066 * X ^ 10 + 291787709869973483314842564 * X ^ 9 + 22306667557537432166733792 * X ^ 8 + 259077275331286196989152 * X ^ 7 - 5626988441651090376252 * X ^ 6 - 21414995308768219704 * X ^ 5 + 23838060784266209520 * X ^ 4 + 8337254270859214272 * X ^ 3 + 1730240406692254665 * X ^ 2 + 158735797325249430 * X ^ 1 := ⟨_, rfl⟩
  obtain ⟨vb9, hvb9⟩ : ∃ q : R[X], q = -(1087504759155802963740216309 * X ^ 18) - 4816182454131258165446631504 * X ^ 17 + 11921360196893420936989813968 * X ^ 16 + 82143289651750481510773975584 * X ^ 15 + 105490131915176530525945883916 * X ^ 14 + 19703032900764118656961873104 * X ^ 13 - 29192723020371837619447780896 * X ^ 12 - 10653549421022266527264910752 * X ^ 11 - 688823385145186582594115046 * X ^ 10 + 80927332510164239195338320 * X ^ 9 + 6186727684465140816201744 * X ^ 8 + 71818533258358090520160 * X ^ 7 - 1596107104107143275908 * X ^ 6 - 31553022040341012432 * X ^ 5 - 6658935858709722432 * X ^ 4 - 2311960990200207840 * X ^ 3 - 479881759340291373 * X ^ 2 - 44025388742889216 * X ^ 1 := ⟨_, rfl⟩
  have lfb1 := t5cg7_b_1 X vb4 vb5 vb0 vb1 vb8 vb9 hvb4 hvb5 hvb0 hvb1 hvb8 hvb9
  have fb1 := t5cg7_mul2 hS hU0 hN2 lfb1.1 lfb1.2
  obtain ⟨vb10, hvb10⟩ : ∃ q : R[X], q = 3921054171447363176069962911 * X ^ 18 + 17364992790360207632539940586 * X ^ 17 - 42983075463175548693340223616 * X ^ 16 - 296171842774688237186176115808 * X ^ 15 - 380350079675731248718967497620 * X ^ 14 - 71040295406507605445177364168 * X ^ 13 + 105255859717323686518897757904 * X ^ 12 + 38411918692354350958246278912 * X ^ 11 + 2483588005234587546892728066 * X ^ 10 - 291787709869973483314842564 * X ^ 9 - 22306667557537432166733792 * X ^ 8 - 259077275331286196989152 * X ^ 7 + 5626988441651090376252 * X ^ 6 + 21414995308768219704 * X ^ 5 - 23838060784266209520 * X ^ 4 - 8337254270859214272 * X ^ 3 - 1730240406692254665 * X ^ 2 - 158735797325249430 * X ^ 1 + 3407872 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨vb11, hvb11⟩ : ∃ q : R[X], q = 1087504759155802963740216309 * X ^ 18 + 4816182454131258165446631504 * X ^ 17 - 11921360196893420936989813968 * X ^ 16 - 82143289651750481510773975584 * X ^ 15 - 105490131915176530525945883916 * X ^ 14 - 19703032900764118656961873104 * X ^ 13 + 29192723020371837619447780896 * X ^ 12 + 10653549421022266527264910752 * X ^ 11 + 688823385145186582594115046 * X ^ 10 - 80927332510164239195338320 * X ^ 9 - 6186727684465140816201744 * X ^ 8 - 71818533258358090520160 * X ^ 7 + 1596107104107143275908 * X ^ 6 + 31553022040341012432 * X ^ 5 + 6658935858709722432 * X ^ 4 + 2311960990200207840 * X ^ 3 + 479881759340291373 * X ^ 2 + 44025388742889216 * X ^ 1 := ⟨_, rfl⟩
  have lfb2 := t5cg7_b_2 X vb6 vb7 vb2 vb3 vb10 vb11 hvb6 hvb7 hvb2 hvb3 hvb10 hvb11
  have fb2 := t5cg7_mul2 hS hV0 hD2 lfb2.1 lfb2.2
  obtain ⟨vb12, hvb12⟩ : ∃ q : R[X], q = 3407872 * X ^ 0 := ⟨_, rfl⟩
  obtain ⟨vb13, hvb13⟩ : ∃ q : R[X], q = 0 := ⟨_, rfl⟩
  have lfb3 := t5cg7_b_3 X vb8 vb9 vb10 vb11 vb12 vb13 hvb8 hvb9 hvb10 hvb11 hvb12 hvb13
  have fb3 := t5cg7_add2 fb1 fb2 lfb3.1 lfb3.2
  refine ⟨C t * (vb4 + C s * vb5), C t * (vb6 + C s * vb7), ?_⟩
  have hct : (2 : R[X]) ^ 18 * 13 * C t = 1 := by
    have e := congrArg C ht
    simp only [map_mul, map_pow, map_ofNat, map_one] at e
    exact e
  rw [hvb12, hvb13] at fb3
  linear_combination C t * fb3 + hct

set_option maxHeartbeats 4000000 in
theorem t5c_Dlead {R : Type*} [CommRing R] (s : R) (N D Wd : R[X])
    (hN : N = (-(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1) + C s * (32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1))
    (hD : D = (9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0) + C s * (-(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0))
    (hWd : Wd = (-(65474062641 * X ^ 18) - 720214689051 * X ^ 17 - 15080859094977 * X ^ 16 - 165343832856072 * X ^ 15 - 1050640458512580 * X ^ 14 - 4664761294752468 * X ^ 13 - 15729437435535252 * X ^ 12 - 42292692879895224 * X ^ 11 - 96164502278594958 * X ^ 10 - 198959377186383138 * X ^ 9 - 393832240765858206 * X ^ 8 - 731973437322501816 * X ^ 7 - 1191864021680562516 * X ^ 6 - 1586200362756213204 * X ^ 5 - 1634893655231489796 * X ^ 4 - 1241490657651286536 * X ^ 3 - 650456005462605225 * X ^ 2 - 209416122313536411 * X ^ 1 - 31157552912233865 * X ^ 0) + C s * (458318438487 * X ^ 17 + 6067263138066 * X ^ 16 + 48247109270568 * X ^ 15 + 288823065066432 * X ^ 14 + 1288515541864356 * X ^ 13 + 4360681785141864 * X ^ 12 + 11729970934612632 * X ^ 11 + 26671322714911056 * X ^ 10 + 55181409431575050 * X ^ 9 + 109229410580666220 * X ^ 8 + 203012904648070296 * X ^ 7 + 330563603349888480 * X ^ 6 + 439932826236700836 * X ^ 5 + 453437915682144744 * X ^ 4 + 344327555705478696 * X ^ 3 + 180404036932992912 * X ^ 2 + 58081582070022615 * X ^ 1 + 8641550357157042 * X ^ 0)) :
    N.natDegree ≤ 13 ∧ N.coeff 13 = -(3 ^ 12 * 13) ∧ D.natDegree ≤ 6 ∧ D.coeff 6 = 3 ^ 6 * 13 ∧
      Wd.natDegree ≤ 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hN]; compute_degree
  · rw [hN]; simp only [coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_ofNat_mul, coeff_X_pow]; norm_num
  · rw [hD]; compute_degree
  · rw [hD]; simp only [coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_ofNat_mul, coeff_X_pow]; norm_num
  · rw [hWd]; compute_degree

end

/-! ===== PC_G8.lean ===== -/
section


open Polynomial

theorem t5cG8_htle {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree ≤ max A.natDegree B.natDegree := by
  have h : RatFunc.num z * B = A * RatFunc.denom z := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hz
  have hc := RatFunc.isCoprime_num_denom z
  have hd : RatFunc.denom z ∣ B := by
    have : RatFunc.denom z ∣ RatFunc.num z * B := ⟨A, by rw [h]; ring⟩
    exact hc.symm.dvd_of_dvd_mul_left this
  have hdB : (RatFunc.denom z).natDegree ≤ B.natDegree := Polynomial.natDegree_le_of_dvd hd hB
  by_cases hA : A = 0
  · have : z = 0 := by rw [hz, hA]; simp
    subst this
    simp
  · have hn : RatFunc.num z ∣ A := by
      have : RatFunc.num z ∣ A * RatFunc.denom z := ⟨B, by rw [← h]⟩
      exact hc.dvd_of_dvd_mul_right this
    have := Polynomial.natDegree_le_of_dvd hn hA
    omega

theorem t5cG8_hteq {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hAB : IsCoprime A B)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree = max A.natDegree B.natDegree := by
  apply le_antisymm (t5cG8_htle z A B hB hz)
  have h : RatFunc.num z * B = A * RatFunc.denom z := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hz
  by_cases hA : A = 0
  · subst hA
    have hu : IsUnit B := isCoprime_zero_left.mp hAB
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp [this]
  · have hz0 : z ≠ 0 := by
      rw [hz]
      exact div_ne_zero ((RatFunc.algebraMap_ne_zero hA)) (RatFunc.algebraMap_ne_zero hB)
    have hn0 : RatFunc.num z ≠ 0 := RatFunc.num_ne_zero hz0
    have h1 : A ∣ RatFunc.num z := by
      have : A ∣ RatFunc.num z * B := ⟨RatFunc.denom z, h⟩
      exact hAB.dvd_of_dvd_mul_right this
    have h2 : B ∣ RatFunc.denom z := by
      have : B ∣ A * RatFunc.denom z := ⟨RatFunc.num z, by rw [← h]; ring⟩
      exact hAB.symm.dvd_of_dvd_mul_left this
    have := Polynomial.natDegree_le_of_dvd h1 hn0
    have := Polynomial.natDegree_le_of_dvd h2 (RatFunc.denom_ne_zero z)
    omega

theorem t5cG8_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem t5cG8_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2

theorem t5cG8_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩

theorem t5cG8_eqn {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (x g : RatFunc K) :
    W.Equation (F * x) (F ^ 2 * g) ↔
      F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only
  constructor
  · intro h
    have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
        algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))
  · intro h
    linear_combination F ^ 3 * h

theorem t5cG8_Delta {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) : W.Δ ≠ 0 := by
  have e : W.Δ = algebraMap K (RatFunc K) (16 * b ^ 2 * (a ^ 2 - 4 * b)) * F ^ 6 := by
    subst hW
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_mul, map_pow, map_sub, map_ofNat]
    ring
  rw [e]
  refine mul_ne_zero ?_ (pow_ne_zero _ hF0)
  refine (map_ne_zero (algebraMap K (RatFunc K))).mpr ?_
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hb)) hab
  have h16 : (16 : K) = 2 ^ 4 := by norm_num
  rw [h16]
  exact pow_ne_zero _ h2

theorem t5cG8_twmk {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (x g : RatFunc K)
    (hxg : F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x) :
    ∃ P : W.Point, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG8_Fne a b
  have hE := (t5cG8_eqn a b F hF0 W hW x g).mpr hxg
  have hN := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (t5cG8_Delta a b F hF0 W hW h2 hb hab)).mp hE
  exact ⟨_, hN, rfl⟩

theorem t5cG8_twneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    ∃ h, -P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * (-g)) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine t5cG8_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring

theorem t5cG8_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG8_Fne a b
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun e => hx (mul_left_cancel₀ hF0 e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    rw [div_eq_iff (sub_ne_zero.mpr hFx)]
    linear_combination F ^ 2 * hlam
  refine t5cG8_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring

theorem t5cG8_alg {L : Type*} [Field L] (F A4 x n d w κ U V : L) (hd : d ≠ 0) (hκ : κ ≠ 0)
    (hE : n - x * d ^ 2 ≠ 0) (hV : V ≠ 0)
    (h : V * (F * (w - κ * d ^ 3) ^ 2 - (A4 + x) * κ ^ 2 * d ^ 2 * (n - x * d ^ 2) ^ 2 -
      κ ^ 2 * n * (n - x * d ^ 2) ^ 2) = U * (κ ^ 2 * d ^ 2 * (n - x * d ^ 2) ^ 2)) :
    (w - κ * d ^ 3) / (κ * d * (n - x * d ^ 2)) * (n / d ^ 2 - x) = w / (κ * d ^ 3) - 1 ∧
    U / V = F * ((w - κ * d ^ 3) / (κ * d * (n - x * d ^ 2))) ^ 2 - A4 - x - n / d ^ 2 := by
  obtain ⟨E, rfl⟩ : ∃ E, n = E + x * d ^ 2 := ⟨n - x * d ^ 2, by ring⟩
  have e0 : E + x * d ^ 2 - x * d ^ 2 = E := by ring
  rw [e0] at hE h ⊢
  constructor
  · field_simp
    ring
  · rw [div_eq_iff hV]
    have hDen : κ ^ 2 * d ^ 2 * E ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ hd)) (pow_ne_zero _ hE)
    have key : F * ((w - κ * d ^ 3) / (κ * d * E)) ^ 2 - A4 - x - (E + x * d ^ 2) / d ^ 2 =
        (F * (w - κ * d ^ 3) ^ 2 - (A4 + x) * κ ^ 2 * d ^ 2 * E ^ 2 -
          κ ^ 2 * (E + x * d ^ 2) * E ^ 2) / (κ ^ 2 * d ^ 2 * E ^ 2) := by
      rw [eq_div_iff hDen]
      field_simp
      ring
    rw [key, div_mul_eq_mul_div, eq_div_iff hDen]
    linear_combination (-1 : L) * h

theorem t5cG8_sum {K : Type*} [Field K] [DecidableEq (RatFunc K)] (b κ : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C 4 * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) 4 * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (N D Wd : K[X]) (hD : D ≠ 0) (hκ : κ ≠ 0) (hNX : N - X * D ^ 2 ≠ 0)
    (hD6 : ∃ U V : K[X], V ≠ 0 ∧ U.natDegree ≤ 14 ∧ V.natDegree ≤ 14 ∧
      V * ((X ^ 3 + C 4 * X ^ 2 + C b * X) * (Wd - C κ * D ^ 3) ^ 2 -
        (C 4 + X) * C (κ ^ 2) * D ^ 2 * (N - X * D ^ 2) ^ 2 -
        C (κ ^ 2) * N * (N - X * D ^ 2) ^ 2) =
      U * (C (κ ^ 2) * D ^ 2 * (N - X * D ^ 2) ^ 2))
    (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P0 P : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h))
    (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D ^ 2)) (F ^ 2 * (algebraMap K[X] (RatFunc K) Wd / (algebraMap K (RatFunc K) κ * algebraMap K[X] (RatFunc K) D ^ 3))) h)) :
    Dp (P0 + P) ≤ 14 := by
  obtain ⟨U, V, hV, hU14, hV14, hid⟩ := hD6
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG8_Fne 4 b
  have hd : algebraMap K[X] (RatFunc K) D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hVr : algebraMap K[X] (RatFunc K) V ≠ 0 := RatFunc.algebraMap_ne_zero hV
  have hκr : algebraMap K (RatFunc K) κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have hnx : algebraMap K[X] (RatFunc K) N - algebraMap K[X] (RatFunc K) X *
      algebraMap K[X] (RatFunc K) D ^ 2 ≠ 0 := by
    have := RatFunc.algebraMap_ne_zero hNX
    simpa only [map_sub, map_mul, map_pow] using this
  have h := congrArg (algebraMap K[X] (RatFunc K)) hid
  simp only [map_mul, map_sub, map_pow] at h
  rw [← hF] at h
  simp only [map_add, t5cG8_amC, map_pow] at h
  have hDen : algebraMap K (RatFunc K) κ ^ 2 * algebraMap K[X] (RatFunc K) D ^ 2 *
      (algebraMap K[X] (RatFunc K) N - algebraMap K[X] (RatFunc K) X *
        algebraMap K[X] (RatFunc K) D ^ 2) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκr) (pow_ne_zero _ hd)) (pow_ne_zero _ hnx)
  have hx : algebraMap K[X] (RatFunc K) X ≠
      algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D ^ 2 := by
    intro e
    apply hnx
    rw [e, div_mul_cancel₀ _ (pow_ne_zero 2 hd), sub_self]
  obtain ⟨hlam, hx3⟩ := t5cG8_alg F (algebraMap K (RatFunc K) 4) (algebraMap K[X] (RatFunc K) X)
    (algebraMap K[X] (RatFunc K) N) (algebraMap K[X] (RatFunc K) D) (algebraMap K[X] (RatFunc K) Wd)
    (algebraMap K (RatFunc K) κ) (algebraMap K[X] (RatFunc K) U) (algebraMap K[X] (RatFunc K) V)
    hd hκr hnx hVr h
  obtain ⟨hh, hsum⟩ := t5cG8_chord 4 b F hF W hW P0 P _ 1 _ _ _ _ _ hP0 hP hx hlam hx3 rfl
  rw [hsum, hDps, mul_div_cancel_left₀ _ hF0]
  exact le_trans (t5cG8_htle _ U V hV rfl) (max_le hU14 hV14)

theorem t5c_data_ne {K : Type*} [Field K] {R : Type*} [CommRing R] (φ : R →+* K)
    (h3 : (3 : K) ≠ 0) (h13 : (13 : K) ≠ 0) (k : R) (hk : k ^ 2 = -13) (N D Wd : R[X])
    (hdeg : N.natDegree ≤ 13 ∧ N.coeff 13 = -(3 ^ 12 * 13) ∧ D.natDegree ≤ 6 ∧ D.coeff 6 = 3 ^ 6 * 13 ∧
      Wd.natDegree ≤ 18) :
    D.map φ ≠ 0 ∧ φ k ≠ 0 ∧ (N.map φ).natDegree = 13 ∧ (D.map φ).natDegree = 6 := by
  obtain ⟨hN13, hNc, hD6, hDc, -⟩ := hdeg
  have hDc' : (D.map φ).coeff 6 ≠ 0 := by
    rw [Polynomial.coeff_map, hDc, map_mul, map_pow, map_ofNat, map_ofNat]
    exact mul_ne_zero (pow_ne_zero _ h3) h13
  have hNc' : (N.map φ).coeff 13 ≠ 0 := by
    rw [Polynomial.coeff_map, hNc, map_neg, map_mul, map_pow, map_ofNat, map_ofNat, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ h3) h13
  refine ⟨fun h => hDc' (by rw [h, coeff_zero]), ?_, ?_, ?_⟩
  · intro h
    have e := congrArg φ hk
    rw [map_pow, h, map_neg, map_ofNat] at e
    exact h13 (by linear_combination e)
  · exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hN13) hNc'
  · exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hD6) hDc'

theorem t5c_points {K : Type*} [Field K] [DecidableEq (RatFunc K)] {R : Type*} [CommRing R]
    (φ : R →+* K) (k b : R) (h2 : (2 : K) ≠ 0) (hb : φ b ≠ 0) (hab : (4 : K) ^ 2 - 4 * φ b ≠ 0)
    (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C 4 * X ^ 2 + C (φ b) * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) 4 * F) 0
      (algebraMap K (RatFunc K) (φ b) * F ^ 2) 0)
    (N D Wd : R[X]) (hD1 : (X ^ 3 + C 4 * X ^ 2 + C b * X) * Wd ^ 2 =
      C (-13) * (N ^ 3 + C 4 * N ^ 2 * D ^ 2 + C b * N * D ^ 4))
    (hk : k ^ 2 = -13) (hD0 : D.map φ ≠ 0) (hk0 : φ k ≠ 0) :
    ∃ P0 P1 : W.Point, (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h) ∧
      (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2)) (F ^ 2 * (algebraMap K[X] (RatFunc K) (Wd.map φ) / (algebraMap K (RatFunc K) (φ k) * algebraMap K[X] (RatFunc K) (D.map φ) ^ 3))) h) := by
  have hdr : algebraMap K[X] (RatFunc K) (D.map φ) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have hκr : algebraMap K (RatFunc K) (φ k) ≠ 0 := (_root_.map_ne_zero _).mpr hk0
  obtain ⟨P0, hP0⟩ := t5cG8_twmk 4 (φ b) F hF W hW h2 hb hab (algebraMap K[X] (RatFunc K) X) 1
    (by rw [hF]; simp only [map_add, map_mul, map_pow, t5cG8_amC]; ring)
  have hcub : (X ^ 3 + C 4 * X ^ 2 + C b * X : R[X]).map φ = X ^ 3 + C 4 * X ^ 2 + C (φ b) * X := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rw [map_ofNat φ 4]
  have e13 : φ (-13) = -13 := by rw [map_neg, map_ofNat]
  have h0 := congrArg (Polynomial.map φ) hD1
  rw [Polynomial.map_mul, hcub] at h0
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h0
  rw [map_ofNat φ 4, e13] at h0
  have h1 := congrArg (algebraMap K[X] (RatFunc K)) h0
  rw [map_mul, ← hF] at h1
  simp only [map_add, map_mul, map_pow, t5cG8_amC] at h1
  have hκ2 : algebraMap K (RatFunc K) (φ k) ^ 2 = algebraMap K (RatFunc K) (-13) := by
    rw [← map_pow, ← map_pow, hk, e13]
  rw [← hκ2] at h1
  obtain ⟨P1, hP1⟩ := t5cG8_twmk 4 (φ b) F hF W hW h2 hb hab
    (algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2)
    (algebraMap K[X] (RatFunc K) (Wd.map φ) / (algebraMap K (RatFunc K) (φ k) * algebraMap K[X] (RatFunc K) (D.map φ) ^ 3)) (by
      have e1 : F * (algebraMap K[X] (RatFunc K) (Wd.map φ) / (algebraMap K (RatFunc K) (φ k) *
          algebraMap K[X] (RatFunc K) (D.map φ) ^ 3)) ^ 2 =
          F * algebraMap K[X] (RatFunc K) (Wd.map φ) ^ 2 /
            (algebraMap K (RatFunc K) (φ k) ^ 2 * algebraMap K[X] (RatFunc K) (D.map φ) ^ 6) := by
        ring
      rw [e1, h1, mul_div_mul_left _ _ (pow_ne_zero 2 hκr)]
      field_simp)
  exact ⟨P0, P1, hP0, hP1⟩

theorem t5c_P_heights {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    {R : Type*} [CommRing R] (φ : R →+* K) (N D : R[X]) (hcop : ∃ U V : R[X], U * N + V * D = 1)
    (hNd : (N.map φ).natDegree = 13) (hDd : (D.map φ).natDegree = 6)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P0 P1 : W.Point) (g0 g1 : RatFunc K) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (g0)) h))
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2)) (F ^ 2 * (g1)) h)) :
    Dp P0 = 1 ∧ Dp P1 = 13 := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG8_Fne a b
  obtain ⟨h0, rfl⟩ := hP0
  obtain ⟨h1, rfl⟩ := hP1
  rw [hDps, hDps, mul_div_cancel_left₀ _ hF0, mul_div_cancel_left₀ _ hF0]
  have hD0 : D.map φ ≠ 0 := by intro h; rw [h, natDegree_zero] at hDd; omega
  constructor
  · rw [t5cG8_hteq _ X 1 one_ne_zero isCoprime_one_right (by rw [map_one, div_one])]
    simp
  · obtain ⟨U, V, hUV⟩ := hcop
    have hc : IsCoprime (N.map φ) (D.map φ) := ⟨U.map φ, V.map φ, by
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV, Polynomial.map_one]⟩
    rw [t5cG8_hteq _ (N.map φ) (D.map φ ^ 2) (pow_ne_zero 2 hD0) hc.pow_right (by rw [map_pow]),
      natDegree_pow, hNd, hDd]
    norm_num

theorem t5c_P0P1_height {K : Type*} [Field K] [CharZero K] [DecidableEq (RatFunc K)] {R : Type*}
    [CommRing R] (φ : R →+* K) (k b : R) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C 4 * X ^ 2 + C (φ b) * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) 4 * F) 0
      (algebraMap K (RatFunc K) (φ b) * F ^ 2) 0)
    (N D Wd : R[X]) (hNd : (N.map φ).natDegree = 13) (hDd : (D.map φ).natDegree = 6) (hk0 : φ k ≠ 0)
    (hD6p : ∃ U V : K[X], V ≠ 0 ∧ U.natDegree ≤ 14 ∧ V.natDegree ≤ 14 ∧
      V * ((X ^ 3 + C 4 * X ^ 2 + C (φ b) * X) * (Wd.map φ - C (φ k) * D.map φ ^ 3) ^ 2 -
        (C 4 + X) * C (φ k ^ 2) * D.map φ ^ 2 * (N.map φ - X * D.map φ ^ 2) ^ 2 -
        C (φ k ^ 2) * N.map φ * (N.map φ - X * D.map φ ^ 2) ^ 2) =
      U * (C (φ k ^ 2) * D.map φ ^ 2 * (N.map φ - X * D.map φ ^ 2) ^ 2))
    (hD6m : ∃ U V : K[X], V ≠ 0 ∧ U.natDegree ≤ 14 ∧ V.natDegree ≤ 14 ∧
      V * ((X ^ 3 + C 4 * X ^ 2 + C (φ b) * X) * (Wd.map φ - C (φ (-k)) * D.map φ ^ 3) ^ 2 -
        (C 4 + X) * C (φ (-k) ^ 2) * D.map φ ^ 2 * (N.map φ - X * D.map φ ^ 2) ^ 2 -
        C (φ (-k) ^ 2) * N.map φ * (N.map φ - X * D.map φ ^ 2) ^ 2) =
      U * (C (φ (-k) ^ 2) * D.map φ ^ 2 * (N.map φ - X * D.map φ ^ 2) ^ 2))
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P0 P1 : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h))
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2)) (F ^ 2 * (algebraMap K[X] (RatFunc K) (Wd.map φ) / (algebraMap K (RatFunc K) (φ k) * algebraMap K[X] (RatFunc K) (D.map φ) ^ 3))) h)) (h0 : Dp P0 = 1) (h1 : Dp P1 = 13) :
    Dp (P0 + P1) ≤ 14 ∧ Dp (P0 - P1) ≤ 14 := by
  have hF0 : F ≠ 0 := by rw [hF]; exact t5cG8_Fne 4 (φ b)
  have hD0 : D.map φ ≠ 0 := by intro h; rw [h, natDegree_zero] at hDd; omega
  have hdr : algebraMap K[X] (RatFunc K) (D.map φ) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have h0' := h0
  have h1' := h1
  obtain ⟨hh0, e0⟩ := hP0
  obtain ⟨hh1, e1⟩ := hP1
  rw [e0, hDps, mul_div_cancel_left₀ _ hF0] at h0'
  rw [e1, hDps, mul_div_cancel_left₀ _ hF0] at h1'
  have hX : N.map φ - X * D.map φ ^ 2 ≠ 0 := by
    intro hc
    have e : N.map φ = X * D.map φ ^ 2 := sub_eq_zero.mp hc
    rw [e, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hdr)] at h1'
    omega
  constructor
  · exact t5cG8_sum (φ b) (φ k) F hF W hW (N.map φ) (D.map φ) (Wd.map φ) hD0 hk0 hX hD6p Dp hDps
      P0 P1 ⟨hh0, e0⟩ ⟨hh1, e1⟩
  · rw [sub_eq_add_neg]
    have hk0' : φ (-k) ≠ 0 := by rw [map_neg]; exact neg_ne_zero.mpr hk0
    obtain ⟨hn, en⟩ := t5cG8_twneg 4 (φ b) F W hW P1 _ _ ⟨hh1, e1⟩
    refine t5cG8_sum (φ b) (φ (-k)) F hF W hW _ _ _ hD0 hk0' hX hD6m Dp hDps P0 (-P1) ⟨hh0, e0⟩
      (t5cG8_of _ hn en rfl ?_)
    rw [map_neg, map_neg]
    ring

end

/-! ===== PC_G9.lean ===== -/
section


open Polynomial

theorem t5cG9_rep {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    (algebraMap K[X] (RatFunc K) (derivative (RatFunc.num z)) * algebraMap K[X] (RatFunc K) (RatFunc.denom z)
      - algebraMap K[X] (RatFunc K) (RatFunc.num z) * algebraMap K[X] (RatFunc K) (derivative (RatFunc.denom z)))
      / algebraMap K[X] (RatFunc K) (RatFunc.denom z) ^ 2
    = (algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B))
      / algebraMap K[X] (RatFunc K) B ^ 2 := by
  have hm : RatFunc.denom z ≠ 0 := RatFunc.denom_ne_zero z
  have hBi : algebraMap K[X] (RatFunc K) B ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hB
  have hmi : algebraMap K[X] (RatFunc K) (RatFunc.denom z) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hm
  have hG : A * RatFunc.denom z = RatFunc.num z * B := by
    apply RatFunc.algebraMap_injective K
    have h1 : algebraMap K[X] (RatFunc K) (RatFunc.num z) / algebraMap K[X] (RatFunc K) (RatFunc.denom z)
        = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B := by
      rw [RatFunc.num_div_denom, hz]
    rw [map_mul, map_mul]
    rw [div_eq_div_iff hmi hBi] at h1
    linear_combination -h1
  have hE := congrArg derivative hG
  simp only [derivative_mul] at hE
  have hG' := congrArg (algebraMap K[X] (RatFunc K)) hG
  have hE' := congrArg (algebraMap K[X] (RatFunc K)) hE
  simp only [map_mul, map_add] at hG' hE'
  rw [div_eq_div_iff (pow_ne_zero 2 hmi) (pow_ne_zero 2 hBi)]
  linear_combination (-(algebraMap K[X] (RatFunc K) B * algebraMap K[X] (RatFunc K) (RatFunc.denom z))) * hE'
    + (algebraMap K[X] (RatFunc K) (derivative (RatFunc.denom z)) * algebraMap K[X] (RatFunc K) B
      + algebraMap K[X] (RatFunc K) (derivative B) * algebraMap K[X] (RatFunc K) (RatFunc.denom z)) * hG'

theorem t5cG9_F_ne {K : Type*} [Field K] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X)) : F ≠ 0 := by
  rw [hF]
  refine (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr ?_
  intro h
  have h3 := congrArg (fun p : K[X] => p.coeff 3) h
  simp [coeff_X_pow] at h3

theorem t5cG9_eq {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (x g : RatFunc K) (h : W.Nonsingular (F * x) (F ^ 2 * g)) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
  subst hW
  simp only at he
  apply mul_left_cancel₀ (pow_ne_zero 3 hF0)
  linear_combination he

theorem t5cG9_unique {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P : W.Point) (x g x' g' : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h))
    (hP' : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x')) (F ^ 2 * (g')) h)) : x = x' ∧ g = g' := by
  obtain ⟨h, rfl⟩ := hP
  obtain ⟨h', e⟩ := hP'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
  exact ⟨mul_left_cancel₀ hF0 e.1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e.2⟩

theorem t5cG9_neg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (∃ h, -P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (-g)) h) := by
  obtain ⟨h, rfl⟩ := hP
  have e : W.negY (F * x) (F ^ 2 * g) = F ^ 2 * (-g) := by
    subst hW
    simp only [WeierstrassCurve.Affine.negY]
    ring
  have h' : W.Nonsingular (F * x) (F ^ 2 * (-g)) := by
    rw [← e]
    exact (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr h
  refine ⟨h', ?_⟩
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨trivial, e⟩

theorem t5cG9_xeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P1 P2 : W.Point) (x g1 g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g1)) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g2)) h)) : P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl

theorem t5cG9_two {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (0)) h)) : P + P = 0 := by
  obtain ⟨h, rfl⟩ := hP
  apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
  subst hW
  simp only [WeierstrassCurve.Affine.negY]
  ring

theorem t5cG9_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    have e1 : F * (u / F) = u := by field_simp
    have e2 : F ^ 2 * (v / F ^ 2) = v := by field_simp
    refine ⟨u / F, v / F ^ 2, by rw [e1, e2]; exact h, ?_⟩
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨e1.symm, e2.symm⟩

theorem t5cG9_dmul {K : Type*} [Field K] (d : Derivation K (RatFunc K) (RatFunc K)) (u v : RatFunc K) :
    d (u * v) = u * d v + v * d u := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem t5cG9_dconst {K : Type*} [Field K] (d : Derivation K (RatFunc K) (RatFunc K)) (c : K) (v : RatFunc K) :
    d (algebraMap K (RatFunc K) c * v) = algebraMap K (RatFunc K) c * d v := by
  rw [t5cG9_dmul, Derivation.map_algebraMap, mul_zero, add_zero]

theorem t5cG9_lagrange {K : Type*} [Field K] (F a b lam ν x1 x2 x3 : RatFunc K) (d : Derivation K (RatFunc K) (RatFunc K))
    (h12 : x1 ≠ x2) (h13 : x3 ≠ x1) (h23 : x3 ≠ x2)
    (hg1 : lam * x1 + ν ≠ 0) (hg2 : lam * x2 + ν ≠ 0) (hg3 : lam * x3 + ν ≠ 0)
    (hx3 : x3 = F * lam ^ 2 - a - x1 - x2)
    (hα : b - 2 * F * lam * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0)
    (D1 : d F * ((lam * x1 + ν) * (lam * x1 + ν)) + F * (2 * (lam * x1 + ν) * (d lam * x1 + lam * d x1 + d ν))
      = (3 * x1 ^ 2 + 2 * a * x1 + b) * d x1)
    (D2 : d F * ((lam * x2 + ν) * (lam * x2 + ν)) + F * (2 * (lam * x2 + ν) * (d lam * x2 + lam * d x2 + d ν))
      = (3 * x2 ^ 2 + 2 * a * x2 + b) * d x2)
    (D3 : d F * ((lam * x3 + ν) * (lam * x3 + ν)) + F * (2 * (lam * x3 + ν) * (d lam * x3 + lam * d x3 + d ν))
      = (3 * x3 ^ 2 + 2 * a * x3 + b) * d x3) :
    d x1 / (lam * x1 + ν) + d x2 / (lam * x2 + ν) + d x3 / (lam * x3 + ν) = 0 := by
  have s12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have s13 : x1 - x3 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have s23 : x2 - x3 ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have K1 : (x1 - x2) * (x1 - x3) * d x1 = (lam * x1 + ν) * (d F * (lam * x1 + ν) + 2 * F * (d lam * x1 + d ν)) := by
    linear_combination -D1 - d x1 * (2 * x1 * hx3 + hα)
  have K2 : (x2 - x1) * (x2 - x3) * d x2 = (lam * x2 + ν) * (d F * (lam * x2 + ν) + 2 * F * (d lam * x2 + d ν)) := by
    linear_combination -D2 - d x2 * (2 * x2 * hx3 + hα)
  have K3 : (x3 - x1) * (x3 - x2) * d x3 = (lam * x3 + ν) * (d F * (lam * x3 + ν) + 2 * F * (d lam * x3 + d ν)) := by
    linear_combination -D3 - d x3 * (2 * x3 * hx3 + hα)
  have q1 : d x1 / (lam * x1 + ν) = (d F * (lam * x1 + ν) + 2 * F * (d lam * x1 + d ν)) / ((x1 - x2) * (x1 - x3)) := by
    rw [div_eq_div_iff hg1 (mul_ne_zero s12 s13)]
    linear_combination K1
  have q2 : d x2 / (lam * x2 + ν) = (d F * (lam * x2 + ν) + 2 * F * (d lam * x2 + d ν)) / ((x2 - x1) * (x2 - x3)) := by
    rw [div_eq_div_iff hg2 (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h12)) s23)]
    linear_combination K2
  have q3 : d x3 / (lam * x3 + ν) = (d F * (lam * x3 + ν) + 2 * F * (d lam * x3 + d ν)) / ((x3 - x1) * (x3 - x2)) := by
    rw [div_eq_div_iff hg3 (mul_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr h23))]
    linear_combination K3
  rw [q1, q2, q3]
  have s21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have s31 : x3 - x1 ≠ 0 := sub_ne_zero.mpr h13
  have s32 : x3 - x2 ≠ 0 := sub_ne_zero.mpr h23
  field_simp
  ring

theorem t5cG9_chain (S : ℤ × ℤ → Prop) (h0 : S 0) (h10 : S (1, 0)) (h01 : S (0, 1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w)) :
    ∀ v, S v := by
  have hs : ∀ m n m' n' : ℤ, S (m, n) → S (m', n') → ¬(m = 0 ∧ n = 0) → ¬(m' = 0 ∧ n' = 0) →
      ¬(m + m' = 0 ∧ n + n' = 0) → ¬(m = m' ∧ n = n') → ¬(m = -m' ∧ n = -n') →
      ¬(m' = 0 ∧ n' = 0 ∧ True) → ¬(m + m' = -m ∧ n + n' = -n) → ¬(m = 0 ∧ n = 0 ∧ True) →
      ¬(m + m' = -m' ∧ n + n' = -n') → S (m + m', n + n') := by
    intro m n m' n' hv hw c1 c2 c3 c4 c5 c6 c7 c8 c9
    have := hstep (m, n) (m', n') hv hw
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk, Prod.fst_neg, Prod.snd_neg] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk, Prod.fst_neg, Prod.snd_neg] at h; omega)
    simpa only [Prod.mk_add_mk] using this
  have hm10 : S (-1, 0) := by simpa using hneg _ h10
  have hm01 : S (0, -1) := by simpa using hneg _ h01
  have h11 : S (1, 1) := by
    simpa using hs 1 0 0 1 h10 h01 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have h1m : S (1, -1) := by
    simpa using hs 1 0 0 (-1) h10 hm01 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hm1 : S (-1, 1) := by simpa using hneg _ h1m
  have h20 : S (2, 0) := by
    have := hs 1 1 1 (-1) h11 h1m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    norm_num at this
    exact this
  have h02 : S (0, 2) := by
    have := hs 1 1 (-1) 1 h11 hm1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    norm_num at this
    exact this
  have hm20 : S (-2, 0) := by simpa using hneg _ h20
  have hm02 : S (0, -2) := by simpa using hneg _ h02
  have main : ∀ N : ℕ, ∀ m n : ℤ, m.natAbs + n.natAbs = N → S (m, n) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro m n hN
      rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by omega) with h | h | h
      · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
        exact h0
      · rcases (show (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1) by omega)
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h10
        · exact hm10
        · exact h01
        · exact hm01
      · by_cases e20 : m = 2 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := e20; exact h20
        by_cases em20 : m = -2 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := em20; exact hm20
        by_cases e02 : m = 0 ∧ n = 2
        · obtain ⟨rfl, rfl⟩ := e02; exact h02
        by_cases em02 : m = 0 ∧ n = -2
        · obtain ⟨rfl, rfl⟩ := em02; exact hm02
        rcases (show 0 < m ∨ m < 0 ∨ (m = 0 ∧ 0 < n) ∨ (m = 0 ∧ n < 0) by omega) with hm | hm | hm | hm
        · have hw := ih (N - 1) (by omega) (m - 1) n (by omega)
          have := hs (m - 1) n 1 0 hw h10 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) (m + 1) n (by omega)
          have := hs (m + 1) n (-1) 0 hw hm10 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) m (n - 1) (by omega)
          have := hs m (n - 1) 0 1 hw h01 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) m (n + 1) (by omega)
          have := hs m (n + 1) 0 (-1) hw hm01 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
  intro v
  exact main _ v.1 v.2 rfl

theorem t5c_deriv_exists {K : Type*} [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), ∀ A : K[X],
      d (algebraMap K[X] (RatFunc K) A) = algebraMap K[X] (RatFunc K) (derivative A) := by
  classical
  have hne : ∀ B : K[X], B ≠ 0 → algebraMap K[X] (RatFunc K) B ≠ 0 := fun B hB =>
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hB
  let D : RatFunc K → RatFunc K := fun z =>
    (algebraMap K[X] (RatFunc K) (derivative (RatFunc.num z)) * algebraMap K[X] (RatFunc K) (RatFunc.denom z)
      - algebraMap K[X] (RatFunc K) (RatFunc.num z) * algebraMap K[X] (RatFunc K) (derivative (RatFunc.denom z)))
      / algebraMap K[X] (RatFunc K) (RatFunc.denom z) ^ 2
  have hrep : ∀ (A B : K[X]), B ≠ 0 →
      D (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) =
      (algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B))
      / algebraMap K[X] (RatFunc K) B ^ 2 :=
    fun A B hB => t5cG9_rep _ A B hB rfl
  have hall : ∀ z : RatFunc K, ∃ A B : K[X], B ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B :=
    fun z => ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  have hadd : ∀ z w : RatFunc K, D (z + w) = D z + D w := by
    intro z w
    obtain ⟨A1, B1, hB1, rfl⟩ := hall z
    obtain ⟨A2, B2, hB2, rfl⟩ := hall w
    have h1 := hne B1 hB1
    have h2 := hne B2 hB2
    have e : algebraMap K[X] (RatFunc K) A1 / algebraMap K[X] (RatFunc K) B1
        + algebraMap K[X] (RatFunc K) A2 / algebraMap K[X] (RatFunc K) B2
        = algebraMap K[X] (RatFunc K) (A1 * B2 + A2 * B1) / algebraMap K[X] (RatFunc K) (B1 * B2) := by
      simp only [map_add, map_mul]
      field_simp
    rw [e, hrep _ _ (mul_ne_zero hB1 hB2), hrep _ _ hB1, hrep _ _ hB2]
    simp only [map_add, map_mul, derivative_mul]
    field_simp
    ring
  have hmul : ∀ z w : RatFunc K, D (z * w) = z * D w + w * D z := by
    intro z w
    obtain ⟨A1, B1, hB1, rfl⟩ := hall z
    obtain ⟨A2, B2, hB2, rfl⟩ := hall w
    have h1 := hne B1 hB1
    have h2 := hne B2 hB2
    have e : algebraMap K[X] (RatFunc K) A1 / algebraMap K[X] (RatFunc K) B1
        * (algebraMap K[X] (RatFunc K) A2 / algebraMap K[X] (RatFunc K) B2)
        = algebraMap K[X] (RatFunc K) (A1 * A2) / algebraMap K[X] (RatFunc K) (B1 * B2) := by
      simp only [map_mul]
      field_simp
    rw [e, hrep _ _ (mul_ne_zero hB1 hB2), hrep _ _ hB1, hrep _ _ hB2]
    simp only [map_add, map_mul, derivative_mul]
    field_simp
    ring
  have hC : ∀ c : K, D (algebraMap K (RatFunc K) c) = 0 := by
    intro c
    have e : algebraMap K (RatFunc K) c
        = algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) 1 := by
      rw [map_one, div_one, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
    rw [e, hrep _ _ one_ne_zero]
    simp
  have hsmul : ∀ (c : K) (z : RatFunc K), D (c • z) = c • D z := by
    intro c z
    rw [Algebra.smul_def, Algebra.smul_def, hmul, hC, mul_zero, add_zero]
  refine ⟨Derivation.mk' { toFun := D, map_add' := hadd, map_smul' := hsmul }
    (fun z w => by simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]; exact hmul z w), ?_⟩
  intro A
  have e : algebraMap K[X] (RatFunc K) A = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) 1 := by
    rw [map_one, div_one]
  show D (algebraMap K[X] (RatFunc K) A) = _
  rw [e, hrep _ _ one_ne_zero]
  simp

theorem t5c_omega_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (d : Derivation K (RatFunc K) (RatFunc K)) (P1 P2 : W.Point) (x1 g1 x2 g2 x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h))
    (h12 : x1 ≠ x2) (h13 : x3 ≠ x1) (h23 : x3 ≠ x2) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0) :
    d x3 / g3 = d x1 / g1 + d x2 / g2 := by
  have hF0 : F ≠ 0 := t5cG9_F_ne a b F hF
  have E1 := t5cG9_eq a b F hF0 W hW x1 g1 hP1.1
  have E2 := t5cG9_eq a b F hF0 W hW x2 g2 hP2.1
  have E3 := t5cG9_eq a b F hF0 W hW x3 g3 hP3.1
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun h => h12 (mul_left_cancel₀ hF0 h)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx] at hP3
  obtain ⟨h3, e⟩ := hP3
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
  rw [WeierstrassCurve.Affine.slope_of_X_ne hFx] at e
  have s12 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  obtain ⟨lam, hl⟩ : ∃ lam, lam = (g2 - g1) / (x2 - x1) := ⟨_, rfl⟩
  have hlam : lam * (x2 - x1) = g2 - g1 := by rw [hl]; field_simp
  have hsl : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    have : F * x1 - F * x2 ≠ 0 := sub_ne_zero.mpr hFx
    rw [div_eq_iff this]
    linear_combination F ^ 2 * hlam
  rw [hsl] at e
  subst hW
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY] at e
  obtain ⟨e1, e2⟩ := e
  have hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2 := by
    apply mul_left_cancel₀ hF0
    linear_combination -e1
  have hg3' : g3 = -(lam * (x3 - x1) + g1) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hF0)
    linear_combination -e2 - F * lam * e1
  obtain ⟨ν, hν⟩ : ∃ ν, ν = g1 - lam * x1 := ⟨_, rfl⟩
  have q1 : lam * x1 + ν = g1 := by rw [hν]; ring
  have q2 : lam * x2 + ν = g2 := by rw [hν]; linear_combination hlam
  have q3 : lam * x3 + ν = -g3 := by rw [hν, hg3']; ring
  have C1 : F * ((lam * x1 + ν) * (lam * x1 + ν)) = x1 * x1 * x1 + algebraMap K (RatFunc K) a * (x1 * x1)
      + algebraMap K (RatFunc K) b * x1 := by rw [q1]; linear_combination E1
  have C2 : F * ((lam * x2 + ν) * (lam * x2 + ν)) = x2 * x2 * x2 + algebraMap K (RatFunc K) a * (x2 * x2)
      + algebraMap K (RatFunc K) b * x2 := by rw [q2]; linear_combination E2
  have C3 : F * ((lam * x3 + ν) * (lam * x3 + ν)) = x3 * x3 * x3 + algebraMap K (RatFunc K) a * (x3 * x3)
      + algebraMap K (RatFunc K) b * x3 := by rw [q3]; linear_combination E3
  have hαm : (algebraMap K (RatFunc K) b - 2 * F * lam * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
    linear_combination -C1 + C2 - (x1 ^ 2 - x2 ^ 2) * hx3
  have hα : algebraMap K (RatFunc K) b - 2 * F * lam * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0 := by
    rcases mul_eq_zero.mp hαm with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) h12
  have D1 : d F * ((lam * x1 + ν) * (lam * x1 + ν)) + F * (2 * (lam * x1 + ν) * (d lam * x1 + lam * d x1 + d ν))
      = (3 * x1 ^ 2 + 2 * algebraMap K (RatFunc K) a * x1 + algebraMap K (RatFunc K) b) * d x1 := by
    have h := congrArg d C1
    simp only [t5cG9_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have D2 : d F * ((lam * x2 + ν) * (lam * x2 + ν)) + F * (2 * (lam * x2 + ν) * (d lam * x2 + lam * d x2 + d ν))
      = (3 * x2 ^ 2 + 2 * algebraMap K (RatFunc K) a * x2 + algebraMap K (RatFunc K) b) * d x2 := by
    have h := congrArg d C2
    simp only [t5cG9_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have D3 : d F * ((lam * x3 + ν) * (lam * x3 + ν)) + F * (2 * (lam * x3 + ν) * (d lam * x3 + lam * d x3 + d ν))
      = (3 * x3 ^ 2 + 2 * algebraMap K (RatFunc K) a * x3 + algebraMap K (RatFunc K) b) * d x3 := by
    have h := congrArg d C3
    simp only [t5cG9_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have L := t5cG9_lagrange F (algebraMap K (RatFunc K) a) (algebraMap K (RatFunc K) b) lam ν x1 x2 x3 d
    h12 h13 h23 (by rw [q1]; exact hg1) (by rw [q2]; exact hg2) (by rw [q3]; exact neg_ne_zero.mpr hg3)
    hx3 hα D1 D2 D3
  rw [q1, q2, q3, div_neg] at L
  linear_combination -L

theorem t5c_dgl_poly {K : Type*} [Field K] (a b π : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) A) = algebraMap K[X] (RatFunc K) (derivative A))
    (z g : RatFunc K) (hdz : d z = algebraMap K (RatFunc K) π * g)
    (heq : F * g ^ 2 = z ^ 3 + algebraMap K (RatFunc K) a * z ^ 2 + algebraMap K (RatFunc K) b * z)
    (A B : K[X]) (hB : B ≠ 0) (hz : z = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B)) :
    (derivative A * B - A * derivative B) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) =
        C (π ^ 2) * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) := by
  have hB' : algebraMap K[X] (RatFunc K) B ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hB
  have hCa : ∀ c : K, algebraMap K[X] (RatFunc K) (C c) = algebraMap K (RatFunc K) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
  have hdz2 : d z = (algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B))
      / algebraMap K[X] (RatFunc K) B ^ 2 := by
    rw [hz, Derivation.leibniz_div, hd, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have hE1 : algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B)
      = algebraMap K (RatFunc K) π * g * algebraMap K[X] (RatFunc K) B ^ 2 := by
    have h := hdz2.symm.trans hdz
    rwa [div_eq_iff (pow_ne_zero 2 hB')] at h
  have heq' : F * g ^ 2 * algebraMap K[X] (RatFunc K) B ^ 3 = algebraMap K[X] (RatFunc K) A ^ 3
      + algebraMap K (RatFunc K) a * algebraMap K[X] (RatFunc K) A ^ 2 * algebraMap K[X] (RatFunc K) B
      + algebraMap K (RatFunc K) b * algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) B ^ 2 := by
    rw [heq, hz]
    field_simp
  apply RatFunc.algebraMap_injective K
  rw [map_mul, map_mul, map_mul, map_mul, ← hF]
  simp only [map_pow, map_sub, map_mul, map_add, hCa]
  linear_combination F * (algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B)
      + algebraMap K (RatFunc K) π * g * algebraMap K[X] (RatFunc K) B ^ 2) * hE1
    + algebraMap K (RatFunc K) π ^ 2 * algebraMap K[X] (RatFunc K) B * heq'

theorem t5c_dgl_chain {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) {R : Type*} [CommRing R] (φ : R →+* K) (k : R)
    (N D Wd : R[X]) (hWd : Wd = derivative N * D - 2 * N * derivative D) (hD0 : D.map φ ≠ 0)
    (hk0 : φ k ≠ 0) (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) A) = algebraMap K[X] (RatFunc K) (derivative A))
    (P0 P1 : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h))
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2)) (F ^ 2 * (algebraMap K[X] (RatFunc K) (Wd.map φ) / (algebraMap K (RatFunc K) (φ k) * algebraMap K[X] (RatFunc K) (D.map φ) ^ 3))) h))
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P0 + v.2 • P1) = (w.1 • P0 + w.2 • P1) → v = w)
    (hQht : ∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = v.1 ^ 2 + 13 * v.2 ^ 2) :
    ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K, (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      ∀ A B : K[X], B ≠ 0 → x = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) →
      (derivative A * B - A * derivative B) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) =
        C (((v.1 : K) + (v.2 : K) * φ k) ^ 2) * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) := by
  have hF0 : F ≠ 0 := t5cG9_F_ne a b F hF
  have hQadd : ∀ v w : ℤ × ℤ, (v + w).1 • P0 + (v + w).2 • P1 = (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) := by
    intro v w
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel
  have hQneg : ∀ v : ℤ × ℤ, (-v).1 • P0 + (-v).2 • P1 = -(v.1 • P0 + v.2 • P1) := by
    intro v
    simp only [Prod.fst_neg, Prod.snd_neg, neg_zsmul]
    abel
  have hQ0 : ∀ v : ℤ × ℤ, v ≠ 0 → v.1 • P0 + v.2 • P1 ≠ 0 := by
    intro v hv h
    apply hv
    apply hQinj v 0
    rw [h]
    simp
  have hgne : ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) → g ≠ 0 := by
    intro v hv x g h hg
    subst hg
    have hz := t5cG9_two a b F W hW _ x h
    apply hv
    have e : v + v = 0 := hQinj (v + v) 0 (by rw [hQadd, hz]; simp)
    ext
    · have := congrArg Prod.fst e
      simp only [Prod.fst_add, Prod.fst_zero] at this
      simp only [Prod.fst_zero]
      omega
    · have := congrArg Prod.snd e
      simp only [Prod.snd_add, Prod.snd_zero] at this
      simp only [Prod.snd_zero]
      omega
  have hS : ∀ v : ℤ × ℤ, ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) + (v.2 : K) * φ k) * g := by
    refine t5cG9_chain (fun v => ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) + (v.2 : K) * φ k) * g) ?_ ?_ ?_ ?_ ?_
    · intro x g h
      exfalso
      obtain ⟨h', e⟩ := h
      have e' : (0 : W.Point) = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h' := by
        rw [← e]; simp
      cases e'
    · intro x g h
      have h' : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨rfl, rfl⟩ := t5cG9_unique F hF0 W P0 _ _ x g hP0 h'
      rw [hd]
      simp
    · intro x g h
      have h' : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨rfl, rfl⟩ := t5cG9_unique F hF0 W P1 _ _ x g hP1 h'
      have hWdm : Wd.map φ = derivative (N.map φ) * D.map φ - 2 * N.map φ * derivative (D.map φ) := by
        rw [hWd]
        simp [Polynomial.derivative_map, Polynomial.map_sub, Polynomial.map_mul]
      have hDi : algebraMap K[X] (RatFunc K) (D.map φ) ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD0
      have hki : algebraMap K (RatFunc K) (φ k) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hk0
      have e2 : algebraMap K[X] (RatFunc K) (D.map φ) ^ 2 = algebraMap K[X] (RatFunc K) ((D.map φ) ^ 2) := by
        rw [map_pow]
      rw [e2, Derivation.leibniz_div, hd, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul, hWdm, ← e2]
      simp only [derivative_pow, map_mul, map_sub, map_pow, map_natCast, map_ofNat, Int.cast_zero,
        Int.cast_one, zero_add, one_mul]
      field_simp
      ring
    · intro v hv x g h
      have h' := t5cG9_neg a b F W hW _ x g h
      rw [hQneg, neg_neg] at h'
      rw [hv x (-g) h']
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, map_add, map_mul, map_neg]
      ring
    · intro v w hv hw hv0 hw0 hvw0 hvw hvnw c1 c2 c3 c4 x3 g3 h3
      obtain ⟨x1, g1, hx1⟩ := t5cG9_exists F hF0 W _ (hQ0 v hv0)
      obtain ⟨x2, g2, hx2⟩ := t5cG9_exists F hF0 W _ (hQ0 w hw0)
      have hg1 := hgne v hv0 x1 g1 hx1
      have hg2 := hgne w hw0 x2 g2 hx2
      have hg3 := hgne (v + w) hvw0 x3 g3 h3
      have h3' : (∃ h, (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) =
          WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
        rw [← hQadd]; exact h3
      have h12 : x1 ≠ x2 := by
        intro e
        subst e
        rcases t5cG9_xeq F W _ _ x1 g1 g2 hx1 hx2 with e | e
        · exact hvw (hQinj v w e)
        · exact hvnw (hQinj v (-w) (by rw [e, hQneg]))
      have h13 : x3 ≠ x1 := by
        intro e
        subst e
        rcases t5cG9_xeq F W _ _ x3 g3 g1 h3 hx1 with e | e
        · exact c1 (hQinj (v + w) v e)
        · exact c2 (hQinj (v + w) (-v) (by rw [e, hQneg]))
      have h23 : x3 ≠ x2 := by
        intro e
        subst e
        rcases t5cG9_xeq F W _ _ x3 g3 g2 h3 hx2 with e | e
        · exact c3 (hQinj (v + w) w e)
        · exact c4 (hQinj (v + w) (-w) (by rw [e, hQneg]))
      have om := t5c_omega_chord a b F hF W hW d _ _ x1 g1 x2 g2 x3 g3 hx1 hx2 h3' h12 h13 h23 hg1 hg2 hg3
      rw [hv x1 g1 hx1, hw x2 g2 hx2, mul_div_cancel_right₀ _ hg1, mul_div_cancel_right₀ _ hg2,
        div_eq_iff hg3] at om
      rw [om]
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, map_add, map_mul]
      ring
  intro v hv x g hQ A B hB hx
  exact t5c_dgl_poly a b ((v.1 : K) + (v.2 : K) * φ k) F hF d hd x g (hS v x g hQ)
    (t5cG9_eq a b F hF0 W hW x g hQ.1) A B hB hx

end

/-! ===== PC_Gz_tau_chord.lean ===== -/
section

-- merge-only piece: uses t5cG10_tau_chord from PC_G10.lean
theorem t5c_tau_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (hb : b ≠ 0) (τ : RatFunc K →ₐ[K] RatFunc K)
    (hτ : ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X) A)
    (P1 P2 P1' P2' : W.Point) (x1 g1 x2 g2 x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h)) (hx : x1 ≠ x2)
    (hP1' : (∃ h, P1' = WeierstrassCurve.Affine.Point.some (F * (τ x1)) (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g1)) h))
    (hP2' : (∃ h, P2' = WeierstrassCurve.Affine.Point.some (F * (τ x2)) (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g2)) h)) :
    (∃ h, P1' + P2' = WeierstrassCurve.Affine.Point.some (F * (τ x3)) (F ^ 2 * ((-algebraMap K (RatFunc K) b / algebraMap K[X] (RatFunc K) X ^ 2) * τ g3)) h) := by
  exact t5cG10_tau_chord a b F hF W hW τ hτ P1 P2 P1' P2' x1 g1 x2 g2 x3 g3 hP1 hP2 hP3 hx hP1' hP2'

end

/-! ===== stubsC remainder ===== -/


open Polynomial

/-! # Block C of part 1 (blockC.md): the elementary replacement for Deuring reduction.

Pieces (prefix t5c_, proved) are listed in t5/piecesC.md. The glue at the end (t5c_Dp_ex,
t5c_lat_glue, t5c_side, t5c_chain_rel, t5c_tau_glue, t5c_dataZ, t5c_core, t5_satzC) is fully proved from them.

Representation (no defs allowed, everything inline or as hypotheses):
* Field `K`, `L = RatFunc K`. The twisted curve E_f is Mathlib's `W : WeierstrassCurve.Affine L`
  with `W = WeierstrassCurve.mk 0 (a F) 0 (b F^2) 0`, `F = X^3 + a X^2 + b X` (as element of L).
* Twisted coordinates: the point P has coordinates (x, g) (f g^2 = c(x)) iff
  `∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h`   [written TW(P, x, g) below].
* Height of z in L: `max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree`  [HGT z].
* Height of points: a function `Dp : W.Point → ℕ` with `Dp 0 = 0`, `Dp (some u v h) = HGT (u / F)`
  (exists by t5c_Dp_ex).
* Lattice points: `Q v = v.1 • P0 + v.2 • P1` for `v : ℤ × ℤ` (P1 = φ P0).
* Derivative on L: any `d : Derivation K L L` with `d (algebraMap A) = algebraMap (derivative A)`
  (exists by t5c_deriv_exists). τ (X ↦ b/X): any `τ : L →ₐ[K] L` with
  `τ (algebraMap A) = aeval (b / X) A` (t5c_tau_exists).
* Data N, D, Wd: explicit polynomials over a commutative ring R with s (from part 3, scaled so that
  all coefficients lie in Z[s]); pieces over a field K take them through a ring hom `φ : R →+* K`.
* Reduction: an abstract ring O with `j : ℤ_[p][X] →+* O`, `ι : O →+* RatFunc ℚ_[p]`,
  `red : O →+* RatFunc (ZMod p)` and four properties (t5c_O_exists builds it as a localization);
  the relation P ⇝ Pb is REL(P, Pb) := (P = 0 ∧ Pb = 0) ∨ ∃ u v : O, P = some (ι u) (ι v) _ ∧
  Pb = some (red u) (red v) _ (Mathlib coordinates).
* Polynomial reflection A* = X^p A(b/X): `∑ i ∈ range (p + 1), C (A.coeff i * b ^ i) * X ^ (p - i)`. -/

/-! ## 1. Heights on RatFunc K (L1) -/





/-! ## 2. Integer lemmas (L6, L9) -/



/-! ## 3. Twisted coordinates: basics (L4) -/









/-! ## 4. Chord, doubling, parallelogram law (L2-L5) -/







/-! ## 5. Derivative and differential equation (L10, L11) -/





/-! ## 6. The involution τ : X ↦ b/X and the symmetry R(b/X) R = b (L12) -/







/-! ## 7. The data N, D, Wd (L7; explicit, from part 3 scaled by 3^6 13; coefficients to be generated) -/







/-! ## 8. Consequences of the data over a field K (P0, φP0 and their heights) -/





/-! ## 9. Reduction modulo p (L13, L14) -/









/-! ## 10. Characteristic p (L15) -/



/-! ## 11. Assembly over Z_p (L16, L17) -/






/-! ## 12. Glue (fully proved from the pieces above) -/

theorem t5c_Dp_ex {K : Type*} [Field K] (W : WeierstrassCurve.Affine (RatFunc K)) (F : RatFunc K) :
    ∃ Dp : W.Point → ℕ, Dp 0 = 0 ∧ ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) =
      max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree :=
  ⟨fun P => match P with
    | .zero => 0
    | .some u _ _ => max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree,
    rfl, fun _ _ _ => rfl⟩

theorem t5c_lat_glue {G : Type*} [AddCommGroup G] (Dp : G → ℕ)
    (hpar : ∀ P Q : G, Dp (P + Q) + Dp (P - Q) = 2 * Dp P + 2 * Dp Q)
    (P0 P1 : G) (h0 : Dp P0 = 1) (h1 : Dp P1 = 13) (hpm : Dp (P0 + P1) ≤ 14)
    (hmm : Dp (P0 - P1) ≤ 14) :
    ∀ m n : ℤ, (Dp (m • P0 + n • P1) : ℤ) = m ^ 2 + 13 * n ^ 2 := by
  refine t5c_lattice (fun m n => (Dp (m • P0 + n • P1) : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro m n m' n'
    have e1 : (m + m') • P0 + (n + n') • P1 = (m • P0 + n • P1) + (m' • P0 + n' • P1) := by
      rw [add_zsmul, add_zsmul]; abel
    have e2 : (m - m') • P0 + (n - n') • P1 = (m • P0 + n • P1) - (m' • P0 + n' • P1) := by
      rw [sub_zsmul, sub_zsmul]; abel
    simp only [e1, e2]
    have h := hpar (m • P0 + n • P1) (m' • P0 + n' • P1)
    exact_mod_cast h
  · simp [h0]
  · simp [h1]
  · show (Dp ((1 : ℤ) • P0 + (1 : ℤ) • P1) : ℤ) ≤ 14
    rw [one_zsmul, one_zsmul]
    exact_mod_cast hpm
  · show (Dp ((1 : ℤ) • P0 + (-1 : ℤ) • P1) : ℤ) ≤ 14
    rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
    exact_mod_cast hmm

theorem t5c_side {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P0 P1 : W.Point) (h0 : Dp P0 = 1) (h1 : Dp P1 = 13) (hpm : Dp (P0 + P1) ≤ 14)
    (hmm : Dp (P0 - P1) ≤ 14) :
    (∀ v w : ℤ × ℤ, v.1 • P0 + v.2 • P1 = w.1 • P0 + w.2 • P1 → v = w) ∧
    (∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = v.1 ^ 2 + 13 * v.2 ^ 2) := by
  have hpar := t5c_parallelogram a b F hF W hW h2 hb hab Dp hDp0 hDps
  have hlat := t5c_lat_glue Dp hpar P0 P1 h0 h1 hpm hmm
  have hF0 := t5c_F_ne a b F hF
  refine ⟨fun v w hvw => ?_, fun v x g hxg => ?_⟩
  · have hz : (v - w).1 • P0 + (v - w).2 • P1 = 0 := by
      have e : (v - w).1 • P0 + (v - w).2 • P1 = (v.1 • P0 + v.2 • P1) - (w.1 • P0 + w.2 • P1) := by
        rw [Prod.fst_sub, Prod.snd_sub, sub_zsmul, sub_zsmul]; abel
      rw [e, hvw, sub_self]
    have h := hlat (v - w).1 (v - w).2
    rw [hz, hDp0, Nat.cast_zero] at h
    have ha : (v - w).1 ^ 2 = 0 := by nlinarith [sq_nonneg (v - w).1, sq_nonneg (v - w).2]
    have hb' : (v - w).2 ^ 2 = 0 := by nlinarith [sq_nonneg (v - w).1, sq_nonneg (v - w).2]
    have e1 : (v - w).1 = 0 := (pow_eq_zero_iff two_ne_zero).mp ha
    have e2 : (v - w).2 = 0 := (pow_eq_zero_iff two_ne_zero).mp hb'
    exact sub_eq_zero.mp (Prod.ext e1 e2)
  · obtain ⟨h, hQ⟩ := hxg
    have h' := hlat v.1 v.2
    rw [hQ, hDps, mul_div_cancel_left₀ _ hF0] at h'
    exact h'

theorem t5c_chain_rel {G Gb : Type*} [AddCommGroup G] [AddCommGroup Gb] (REL : G → Gb → Prop)
    (h0 : REL 0 0) (hneg : ∀ P Pb, REL P Pb → REL (-P) (-Pb))
    (hadd : ∀ P Pb P' Pb', REL P Pb → REL P' Pb' → Pb ≠ 0 → Pb' ≠ 0 → Pb ≠ Pb' → Pb ≠ -Pb' →
      REL (P + P') (Pb + Pb'))
    (P0 P1 : G) (Pb0 Pb1 : Gb) (hr0 : REL P0 Pb0) (hr1 : REL P1 Pb1)
    (hinj : ∀ v w : ℤ × ℤ, v.1 • Pb0 + v.2 • Pb1 = w.1 • Pb0 + w.2 • Pb1 → v = w) :
    ∀ v : ℤ × ℤ, REL (v.1 • P0 + v.2 • P1) (v.1 • Pb0 + v.2 • Pb1) := by
  have hne0 : ∀ v : ℤ × ℤ, v ≠ 0 → v.1 • Pb0 + v.2 • Pb1 ≠ 0 := by
    intro v hv h
    apply hv
    apply hinj v 0
    rw [h]
    simp
  have eneg : ∀ v : ℤ × ℤ, (-v).1 • Pb0 + (-v).2 • Pb1 = -(v.1 • Pb0 + v.2 • Pb1) := by
    intro v; rw [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_zsmul]; abel
  have enegG : ∀ v : ℤ × ℤ, (-v).1 • P0 + (-v).2 • P1 = -(v.1 • P0 + v.2 • P1) := by
    intro v; rw [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_zsmul]; abel
  have eadd : ∀ v w : ℤ × ℤ, (v + w).1 • Pb0 + (v + w).2 • Pb1 =
      (v.1 • Pb0 + v.2 • Pb1) + (w.1 • Pb0 + w.2 • Pb1) := by
    intro v w; rw [Prod.fst_add, Prod.snd_add, add_zsmul, add_zsmul]; abel
  have eaddG : ∀ v w : ℤ × ℤ, (v + w).1 • P0 + (v + w).2 • P1 =
      (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) := by
    intro v w; rw [Prod.fst_add, Prod.snd_add, add_zsmul, add_zsmul]; abel
  refine t5c_chain (fun v => REL (v.1 • P0 + v.2 • P1) (v.1 • Pb0 + v.2 • Pb1)) ?_ ?_ ?_ ?_ ?_
  · simpa using h0
  · simpa using hr0
  · simpa using hr1
  · intro v hv
    show REL ((-v).1 • P0 + (-v).2 • P1) ((-v).1 • Pb0 + (-v).2 • Pb1)
    rw [eneg, enegG]
    exact hneg _ _ hv
  · intro v w hv hw hv0 hw0 _ hvw hvnw _ _ _ _
    show REL ((v + w).1 • P0 + (v + w).2 • P1) ((v + w).1 • Pb0 + (v + w).2 • Pb1)
    rw [eadd, eaddG]
    refine hadd _ _ _ _ hv hw (hne0 v hv0) (hne0 w hw0) (fun h => hvw (hinj v w h))
      (fun h => hvnw (hinj v (-w) ?_))
    rw [eneg]
    exact h

theorem t5c_tau_glue {K : Type*} [Field K] [DecidableEq (RatFunc K)] {R : Type*} [CommRing R]
    (φ : R →+* K) (k b : R) (hb : φ b ≠ 0) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C 4 * X ^ 2 + C (φ b) * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) 4 * F) 0
      (algebraMap K (RatFunc K) (φ b) * F ^ 2) 0)
    (τ : RatFunc K →ₐ[K] RatFunc K)
    (hτ : ∀ A : K[X], τ (algebraMap K[X] (RatFunc K) A) =
      Polynomial.aeval (algebraMap K (RatFunc K) (φ b) / algebraMap K[X] (RatFunc K) X) A)
    (N D Wd : R[X]) (hdeg : N.natDegree ≤ 13 ∧ N.coeff 13 = -(3 ^ 12 * 13) ∧ D.natDegree ≤ 6 ∧ D.coeff 6 = 3 ^ 6 * 13 ∧
      Wd.natDegree ≤ 18)
    (hD4 : ∑ i ∈ range 14, C (N.coeff i * b ^ i) * X ^ (13 - i) = -(C (b ^ 7) * D ^ 2))
    (hD5 : (∑ i ∈ range 19, C (Wd.coeff i * b ^ i) * X ^ (18 - i)) * N ^ 2 =
      X ^ 2 * Wd * D * (∑ i ∈ range 7, C (D.coeff i * b ^ i) * X ^ (6 - i)) ^ 3)
    (hNd : (N.map φ).natDegree = 13) (hDd : (D.map φ).natDegree = 6) (hk0 : φ k ≠ 0)
    (P0 P1 T0 : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h))
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (D.map φ) ^ 2)) (F ^ 2 * (algebraMap K[X] (RatFunc K) (Wd.map φ) / (algebraMap K (RatFunc K) (φ k) * algebraMap K[X] (RatFunc K) (D.map φ) ^ 3))) h))
    (hT0 : (∃ h, T0 = WeierstrassCurve.Affine.Point.some (F * (0)) (F ^ 2 * (0)) h))
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P0 + v.2 • P1) = (w.1 • P0 + w.2 • P1) → v = w)
    (hQht : ∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = v.1 ^ 2 + 13 * v.2 ^ 2) :
    ∀ v : ℤ × ℤ, v ≠ 0 → Odd (v.1 + v.2) → ∀ x g : RatFunc K, (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      τ x * x = algebraMap K (RatFunc K) (φ b) := by
  obtain ⟨h0, h1⟩ := t5c_tau_base φ k b hb F hF W hW τ hτ N D Wd hdeg hD4 hD5 hNd hDd hk0 P0 P1 T0 hP0 hP1 hT0
  exact t5c_tau_chain 4 (φ b) F hF W hW hb τ hτ T0 P0 P1 hT0 _ _ _ _ hP0 h0 hP1 h1 hQinj hQht

set_option maxHeartbeats 4000000 in
theorem t5c_dataZ (hD45 : H2) (hD6 : H3) (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (s k b : ℤ_[p]) (hs : s ^ 2 = 13)
    (hk : k ^ 2 = -13) (hb : 9 * b = 18 - 5 * s) :
    ∃ N D Wd : ℤ_[p][X], Wd = derivative N * D - 2 * N * derivative D ∧
      (X ^ 3 + C 4 * X ^ 2 + C b * X) * Wd ^ 2 =
      C (-13) * (N ^ 3 + C 4 * N ^ 2 * D ^ 2 + C b * N * D ^ 4) ∧
      (∃ U V : ℤ_[p][X], U * N + V * D = 1) ∧ (N.natDegree ≤ 13 ∧ N.coeff 13 = -(3 ^ 12 * 13) ∧ D.natDegree ≤ 6 ∧ D.coeff 6 = 3 ^ 6 * 13 ∧
      Wd.natDegree ≤ 18) ∧ (∑ i ∈ range 14, C (N.coeff i * b ^ i) * X ^ (13 - i) = -(C (b ^ 7) * D ^ 2)) ∧ ((∑ i ∈ range 19, C (Wd.coeff i * b ^ i) * X ^ (18 - i)) * N ^ 2 =
      X ^ 2 * Wd * D * (∑ i ∈ range 7, C (D.coeff i * b ^ i) * X ^ (6 - i)) ^ 3) ∧
      (∃ U V : ℚ_[p][X], V ≠ 0 ∧ U.natDegree ≤ 14 ∧ V.natDegree ≤ 14 ∧
      V * ((X ^ 3 + C 4 * X ^ 2 + C ((algebraMap ℤ_[p] ℚ_[p]) b) * X) * (Wd.map (algebraMap ℤ_[p] ℚ_[p]) - C ((algebraMap ℤ_[p] ℚ_[p]) k) * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 3) ^ 2 -
        (C 4 + X) * C ((algebraMap ℤ_[p] ℚ_[p]) k ^ 2) * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2 * (N.map (algebraMap ℤ_[p] ℚ_[p]) - X * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2) ^ 2 -
        C ((algebraMap ℤ_[p] ℚ_[p]) k ^ 2) * N.map (algebraMap ℤ_[p] ℚ_[p]) * (N.map (algebraMap ℤ_[p] ℚ_[p]) - X * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2) ^ 2) =
      U * (C ((algebraMap ℤ_[p] ℚ_[p]) k ^ 2) * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2 * (N.map (algebraMap ℤ_[p] ℚ_[p]) - X * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2) ^ 2)) ∧
      (∃ U V : ℚ_[p][X], V ≠ 0 ∧ U.natDegree ≤ 14 ∧ V.natDegree ≤ 14 ∧
      V * ((X ^ 3 + C 4 * X ^ 2 + C ((algebraMap ℤ_[p] ℚ_[p]) b) * X) * (Wd.map (algebraMap ℤ_[p] ℚ_[p]) - C ((algebraMap ℤ_[p] ℚ_[p]) (-k)) * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 3) ^ 2 -
        (C 4 + X) * C ((algebraMap ℤ_[p] ℚ_[p]) (-k) ^ 2) * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2 * (N.map (algebraMap ℤ_[p] ℚ_[p]) - X * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2) ^ 2 -
        C ((algebraMap ℤ_[p] ℚ_[p]) (-k) ^ 2) * N.map (algebraMap ℤ_[p] ℚ_[p]) * (N.map (algebraMap ℤ_[p] ℚ_[p]) - X * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2) ^ 2) =
      U * (C ((algebraMap ℤ_[p] ℚ_[p]) (-k) ^ 2) * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2 * (N.map (algebraMap ℤ_[p] ℚ_[p]) - X * D.map (algebraMap ℤ_[p] ℚ_[p]) ^ 2) ^ 2)) := by
  obtain ⟨u2, u3, u13, -, -⟩ := t5c_consts p hp s b hs hb
  obtain ⟨N, hN⟩ : ∃ q : ℤ_[p][X], q = (-(6908733 * X ^ 13) - 179627058 * X ^ 12 - 2714364432 * X ^ 11 - 25500389382 * X ^ 10 - 154096730775 * X ^ 9 - 626419426932 * X ^ 8 - 1769046115824 * X ^ 7 - 3522033556236 * X ^ 6 - 4931695770651 * X ^ 5 - 4753262635290 * X ^ 4 - 3000285808416 * X ^ 3 - 1115240571822 * X ^ 2 - 184790658481 * X ^ 1) + C s * (32240754 * X ^ 12 + 695479122 * X ^ 11 + 6991126038 * X ^ 10 + 42685734780 * X ^ 9 + 173722394196 * X ^ 8 + 490643206092 * X ^ 7 + 976836253068 * X ^ 6 + 1367806303656 * X ^ 5 + 1318317858234 * X ^ 4 + 832129563330 * X ^ 3 + 309312082014 * X ^ 2 + 51251707260 * X ^ 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ q : ℤ_[p][X], q = (9477 * X ^ 6 + 34749 * X ^ 5 + 283257 * X ^ 4 + 638118 * X ^ 3 + 782145 * X ^ 2 + 450957 * X ^ 1 + 84305 * X ^ 0) + C s * (-(22113 * X ^ 5) - 71604 * X ^ 4 - 177606 * X ^ 3 - 216918 * X ^ 2 - 125073 * X ^ 1 - 23382 * X ^ 0) := ⟨_, rfl⟩
  obtain ⟨Wd, hWd⟩ : ∃ q : ℤ_[p][X], q = (-(65474062641 * X ^ 18) - 720214689051 * X ^ 17 - 15080859094977 * X ^ 16 - 165343832856072 * X ^ 15 - 1050640458512580 * X ^ 14 - 4664761294752468 * X ^ 13 - 15729437435535252 * X ^ 12 - 42292692879895224 * X ^ 11 - 96164502278594958 * X ^ 10 - 198959377186383138 * X ^ 9 - 393832240765858206 * X ^ 8 - 731973437322501816 * X ^ 7 - 1191864021680562516 * X ^ 6 - 1586200362756213204 * X ^ 5 - 1634893655231489796 * X ^ 4 - 1241490657651286536 * X ^ 3 - 650456005462605225 * X ^ 2 - 209416122313536411 * X ^ 1 - 31157552912233865 * X ^ 0) + C s * (458318438487 * X ^ 17 + 6067263138066 * X ^ 16 + 48247109270568 * X ^ 15 + 288823065066432 * X ^ 14 + 1288515541864356 * X ^ 13 + 4360681785141864 * X ^ 12 + 11729970934612632 * X ^ 11 + 26671322714911056 * X ^ 10 + 55181409431575050 * X ^ 9 + 109229410580666220 * X ^ 8 + 203012904648070296 * X ^ 7 + 330563603349888480 * X ^ 6 + 439932826236700836 * X ^ 5 + 453437915682144744 * X ^ 4 + 344327555705478696 * X ^ 3 + 180404036932992912 * X ^ 2 + 58081582070022615 * X ^ 1 + 8641550357157042 * X ^ 0) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := t5c_D1 s b hs hb u3 N D Wd hN hD hWd
  obtain ⟨h4, h5⟩ := hD45 ℤ_[p] s b hs hb u3 N D Wd hN hD h1
  exact ⟨N, D, Wd, h1, h2, t5c_D2 s hs u2 u3 u13 N D Wd hN hD hWd, t5c_Dlead s N D Wd hN hD hWd,
    h4, h5,
    hD6 ℤ_[p] ℚ_[p] (algebraMap ℤ_[p] ℚ_[p]) s k b hs hk hb N D Wd hN hD h1,
    hD6 ℤ_[p] ℚ_[p] (algebraMap ℤ_[p] ℚ_[p]) s (-k) b hs (by rw [neg_sq]; exact hk) hb N D Wd hN hD h1⟩

set_option maxHeartbeats 4000000 in
theorem t5c_core (hD45 : H2) (hD6 : H3) (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (x y : ℤ)
    (hxy : (p : ℤ) = x ^ 2 + 13 * y ^ 2) (s k b : ℤ_[p]) (hs : s ^ 2 = 13) (hk : k ^ 2 = -13)
    (hb : 9 * b = 18 - 5 * s) :
    ∃ A0 B0 : ℚ_[p][X], B0 ≠ 0 ∧ IsCoprime A0 B0 ∧ max A0.natDegree B0.natDegree = p ∧
      (derivative A0 * B0 - A0 * derivative B0) ^ 2 * (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X) =
        C ((algebraMap ℤ_[p] ℚ_[p] ((x : ℤ_[p]) + (y : ℤ_[p]) * k)) ^ 2) * A0 * B0 * (A0 ^ 2 + C 4 * A0 * B0 + C (algebraMap ℤ_[p] ℚ_[p] b) * B0 ^ 2) ∧
      (∑ i ∈ range (p + 1), C (A0.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * A0 =
        C (algebraMap ℤ_[p] ℚ_[p] b) * (∑ i ∈ range (p + 1), C (B0.coeff i * (algebraMap ℤ_[p] ℚ_[p] b) ^ i) * X ^ (p - i)) * B0 ∧
      ∃ A2 B2 : ℤ_[p][X], B2.map PadicInt.toZMod ≠ 0 ∧
        A2.map (algebraMap ℤ_[p] ℚ_[p]) * B0 = A0 * B2.map (algebraMap ℤ_[p] ℚ_[p]) ∧
        (max (RatFunc.num (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree (RatFunc.denom (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) / algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod))).natDegree) = p := by
  classical
  obtain ⟨u2, u3, u13, ub, u16⟩ := t5c_consts p hp s b hs hb
  obtain ⟨N, D, Wd, hWd, hD1, hcop, hdeg, hD4, hD5, hD6p, hD6m⟩ := t5c_dataZ hD45 hD6 p hp s k b hs hk hb
  -- constants in Q_p and in Z/p
  have hQ2 : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  have hQ3 : (3 : ℚ_[p]) ≠ 0 := three_ne_zero
  have hQ13 : (13 : ℚ_[p]) ≠ 0 := by norm_num
  have hQb : algebraMap ℤ_[p] ℚ_[p] b ≠ 0 := (ub.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
  have hQab : (4 : ℚ_[p]) ^ 2 - 4 * algebraMap ℤ_[p] ℚ_[p] b ≠ 0 := by
    have h := (u16.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
    simpa only [map_sub, map_pow, map_mul, map_ofNat] using h
  have hZ2 : (2 : ZMod p) ≠ 0 := by
    have h := (u2.map (PadicInt.toZMod (p := p))).ne_zero
    simpa only [map_ofNat] using h
  have hZ3 : (3 : ZMod p) ≠ 0 := by
    have h := (u3.map (PadicInt.toZMod (p := p))).ne_zero
    simpa only [map_ofNat] using h
  have hZ13 : (13 : ZMod p) ≠ 0 := by
    have h := (u13.map (PadicInt.toZMod (p := p))).ne_zero
    simpa only [map_ofNat] using h
  have hZb : PadicInt.toZMod b ≠ 0 := (ub.map (PadicInt.toZMod (p := p))).ne_zero
  have hZab : (4 : ZMod p) ^ 2 - 4 * PadicInt.toZMod b ≠ 0 := by
    have h := (u16.map (PadicInt.toZMod (p := p))).ne_zero
    simpa only [map_sub, map_pow, map_mul, map_ofNat] using h
  obtain ⟨hD0Q, hk0Q, hNdQ, hDdQ⟩ := t5c_data_ne (algebraMap ℤ_[p] ℚ_[p]) hQ3 hQ13 k hk N D Wd hdeg
  obtain ⟨hD0F, hk0F, hNdF, hDdF⟩ := t5c_data_ne (PadicInt.toZMod (p := p)) hZ3 hZ13 k hk N D Wd hdeg
  -- the two curves
  obtain ⟨FQ, hFQ⟩ : ∃ F : RatFunc ℚ_[p], F = algebraMap ℚ_[p][X] (RatFunc ℚ_[p])
      (X ^ 3 + C 4 * X ^ 2 + C (algebraMap ℤ_[p] ℚ_[p] b) * X) := ⟨_, rfl⟩
  obtain ⟨WQ, hWQ⟩ : ∃ W : WeierstrassCurve.Affine (RatFunc ℚ_[p]),
      W = WeierstrassCurve.mk 0 (algebraMap ℚ_[p] (RatFunc ℚ_[p]) 4 * FQ) 0
        (algebraMap ℚ_[p] (RatFunc ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p] b) * FQ ^ 2) 0 := ⟨_, rfl⟩
  obtain ⟨Fb, hFb⟩ : ∃ F : RatFunc (ZMod p), F = algebraMap (ZMod p)[X] (RatFunc (ZMod p))
      (X ^ 3 + C 4 * X ^ 2 + C (PadicInt.toZMod b) * X) := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ W : WeierstrassCurve.Affine (RatFunc (ZMod p)),
      W = WeierstrassCurve.mk 0 (algebraMap (ZMod p) (RatFunc (ZMod p)) 4 * Fb) 0
        (algebraMap (ZMod p) (RatFunc (ZMod p)) (PadicInt.toZMod b) * Fb ^ 2) 0 := ⟨_, rfl⟩
  -- points P0, φP0 over Q_p and over F_p
  obtain ⟨P0, P1, hP0, hP1⟩ := t5c_points (algebraMap ℤ_[p] ℚ_[p]) k b hQ2 hQb hQab FQ hFQ WQ hWQ
    N D Wd hD1 hk hD0Q hk0Q
  obtain ⟨Pb0, Pb1, hPb0, hPb1⟩ := t5c_points (PadicInt.toZMod (p := p)) k b hZ2 hZb hZab Fb hFb Wb hWb
    N D Wd hD1 hk hD0F hk0F
  obtain ⟨Dp, hDp0, hDps⟩ := t5c_Dp_ex WQ FQ
  obtain ⟨Dpb, hDpb0, hDpbs⟩ := t5c_Dp_ex Wb Fb
  -- lattice over Q_p
  obtain ⟨h0Q, h1Q⟩ := t5c_P_heights 4 (algebraMap ℤ_[p] ℚ_[p] b) FQ hFQ WQ hWQ
    (algebraMap ℤ_[p] ℚ_[p]) N D hcop hNdQ hDdQ Dp hDp0 hDps P0 P1 1 _ hP0 hP1
  obtain ⟨hpmQ, hmmQ⟩ := t5c_P0P1_height (algebraMap ℤ_[p] ℚ_[p]) k b FQ hFQ WQ hWQ N D Wd hNdQ hDdQ
    hk0Q hD6p hD6m Dp hDp0 hDps P0 P1 hP0 hP1 h0Q h1Q
  obtain ⟨hQinj, hQht⟩ := t5c_side 4 (algebraMap ℤ_[p] ℚ_[p] b) FQ hFQ WQ hWQ hQ2 hQb hQab
    Dp hDp0 hDps P0 P1 h0Q h1Q hpmQ hmmQ
  -- reduction and the lattice over F_p
  obtain ⟨O, _, j, ι, red, hιj, hredj, hunit, hrep⟩ := t5c_O_exists p
  obtain ⟨hr0, hr1⟩ := t5c_red_base p hp k b O j ι red hιj hredj hunit hrep FQ hFQ Fb hFb WQ hWQ Wb hWb
    N D Wd hD0F hk0F P0 P1 Pb0 Pb1 hP0 hP1 hPb0 hPb1
  have hneg := t5c_red_neg p b O j ι red hιj hredj hunit hrep FQ hFQ Fb hFb WQ hWQ Wb hWb
  have hadd := t5c_red_add p b O j ι red hιj hredj hunit hrep FQ hFQ Fb hFb WQ hWQ Wb hWb
  have hDle := t5c_red_Dp p b O j ι red hιj hredj hunit hrep FQ hFQ Fb hFb WQ hWQ Wb hWb
    Dp hDp0 hDps Dpb hDpb0 hDpbs
  obtain ⟨h0b, h1b⟩ := t5c_P_heights 4 (PadicInt.toZMod b) Fb hFb Wb hWb
    (PadicInt.toZMod (p := p)) N D hcop hNdF hDdF Dpb hDpb0 hDpbs Pb0 Pb1 1 _ hPb0 hPb1
  have hparb := t5c_parallelogram 4 (PadicInt.toZMod b) Fb hFb Wb hWb hZ2 hZb hZab Dpb hDpb0 hDpbs
  have hb0ne : Pb0 ≠ 0 := by
    intro h; rw [h, hDpb0] at h0b; exact absurd h0b (by norm_num)
  have hb1ne : Pb1 ≠ 0 := by
    intro h; rw [h, hDpb0] at h1b; exact absurd h1b (by norm_num)
  have hne1 : Pb0 ≠ Pb1 := by
    intro h; rw [h, h1b] at h0b; exact absurd h0b (by norm_num)
  have hnegD : Dpb (-Pb1) = Dpb Pb1 := by
    have h := hparb 0 Pb1
    rw [zero_add, zero_sub, hDpb0] at h
    omega
  have hne2 : Pb0 ≠ -Pb1 := by
    intro h; rw [h, hnegD, h1b] at h0b; exact absurd h0b (by norm_num)
  have hrp := hadd P0 Pb0 P1 Pb1 hr0 hr1 hb0ne hb1ne hne1 hne2
  have hrm := hadd P0 Pb0 (-P1) (-Pb1) hr0 (hneg P1 Pb1 hr1) hb0ne (neg_ne_zero.mpr hb1ne) hne2
    (by rw [neg_neg]; exact hne1)
  have hpmb : Dpb (Pb0 + Pb1) ≤ 14 := (hDle _ _ hrp).trans hpmQ
  have hmmb : Dpb (Pb0 - Pb1) ≤ 14 := by
    have e1 : Pb0 - Pb1 = Pb0 + -Pb1 := sub_eq_add_neg _ _
    have e2 : P0 - P1 = P0 + -P1 := sub_eq_add_neg _ _
    rw [e1]
    rw [e2] at hmmQ
    exact (hDle _ _ hrm).trans hmmQ
  obtain ⟨hQbinj, hQbht⟩ := t5c_side 4 (PadicInt.toZMod b) Fb hFb Wb hWb hZ2 hZb hZab
    Dpb hDpb0 hDpbs Pb0 Pb1 h0b h1b hpmb hmmb
  have hrel := t5c_chain_rel (fun (P : WQ.Point) (Pb : Wb.Point) => ((P = 0 ∧ Pb = 0) ∨ ∃ u v : O, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧
      ∃ h, Pb = WeierstrassCurve.Affine.Point.some (red u) (red v) h))
    (Or.inl ⟨rfl, rfl⟩) hneg hadd P0 P1 Pb0 Pb1 hr0 hr1 hQbinj (x, y)
  -- the point ψP0 = Q(x, y) and R = x(ψP0)
  have hv0 : ((x, y) : ℤ × ℤ) ≠ 0 := by
    intro h
    have hx0 : x = 0 := congrArg Prod.fst h
    have hy0 : y = 0 := congrArg Prod.snd h
    have h' : (p : ℤ) = 0 := by rw [hxy, hx0, hy0]; ring
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h')
  have hQne : (x, y).1 • P0 + (x, y).2 • P1 ≠ 0 := by
    intro h
    apply hv0
    apply hQinj (x, y) 0
    rw [h]
    simp
  obtain ⟨R, g, hRg⟩ := t5c_tw_exists 4 (algebraMap ℤ_[p] ℚ_[p] b) FQ hFQ WQ hWQ _ hQne
  have hRht := hQht (x, y) R g hRg
  dsimp only at hRht
  have hRp : max (RatFunc.num R).natDegree (RatFunc.denom R).natDegree = p := by
    have h1 : ((max (RatFunc.num R).natDegree (RatFunc.denom R).natDegree : ℕ) : ℤ) = (p : ℤ) := by
      rw [hRht, hxy]
    exact_mod_cast h1
  -- differential equation
  obtain ⟨d, hd⟩ := t5c_deriv_exists (K := ℚ_[p])
  have hdgl := t5c_dgl_chain 4 (algebraMap ℤ_[p] ℚ_[p] b) FQ hFQ WQ hWQ hQ2 hQb hQab
    (algebraMap ℤ_[p] ℚ_[p]) k N D Wd hWd hD0Q hk0Q d hd P0 P1 hP0 hP1 hQinj hQht (x, y) hv0 R g hRg
    (RatFunc.num R) (RatFunc.denom R) (RatFunc.denom_ne_zero R) (RatFunc.num_div_denom R).symm
  -- symmetry R(b/X) R = b
  obtain ⟨τ, hτ⟩ := t5c_tau_exists (algebraMap ℤ_[p] ℚ_[p] b) hQb
  obtain ⟨T0, hT0⟩ := t5c_tw_mk 4 (algebraMap ℤ_[p] ℚ_[p] b) FQ hFQ WQ hWQ hQ2 hQb hQab 0 0 (by ring)
  have hodd : Odd ((x, y).1 + (x, y).2) := by
    have hp2 : Odd (p : ℤ) := by
      have h := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      exact_mod_cast h
    rw [hxy] at hp2
    show Odd (x + y)
    have e : x + y = (x ^ 2 + 13 * y ^ 2) - (x * (x - 1) + y * (y - 1) + 2 * (6 * y ^ 2)) := by ring
    rw [e]
    exact hp2.sub_even (((Int.even_mul_pred_self x).add (Int.even_mul_pred_self y)).add (even_two_mul _))
  have hτR := t5c_tau_glue (algebraMap ℤ_[p] ℚ_[p]) k b hQb FQ hFQ WQ hWQ τ hτ N D Wd hdeg
    hD4 hD5 hNdQ hDdQ hk0Q P0 P1 T0 hP0 hP1 hT0 hQinj hQht (x, y) hv0 hodd R g hRg
  rw [← RatFunc.num_div_denom R] at hτR
  have hRle1 : (RatFunc.num R).natDegree ≤ p := (le_max_left _ _).trans hRp.le
  have hRle2 : (RatFunc.denom R).natDegree ≤ p := (le_max_right _ _).trans hRp.le
  have hsym := t5c_tau_poly (algebraMap ℤ_[p] ℚ_[p] b) hQb τ hτ p (RatFunc.num R) (RatFunc.denom R)
    (RatFunc.denom_ne_zero R) hRle1 hRle2 hτR
  -- reduction of R
  rcases hrel with ⟨h0, -⟩ | ⟨u, v, ⟨hu1, hQu⟩, hub, hQbu⟩
  · exact absurd h0 hQne
  obtain ⟨hR1, hQR⟩ := hRg
  have huR : ι u = FQ * R := by
    have h := hQu.symm.trans hQR
    injection h with h1 h2
  obtain ⟨A2, B2, hB2, hcross, hredu⟩ := t5c_red_x p b O j ι red hιj hredj hunit hrep FQ hFQ Fb hFb
    u R huR (RatFunc.num R) (RatFunc.denom R) (RatFunc.denom_ne_zero R) (RatFunc.num_div_denom R).symm
  have hQbne : (x, y).1 • Pb0 + (x, y).2 • Pb1 ≠ 0 := by
    rw [hQbu]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  obtain ⟨xb, gb, hxbg⟩ := t5c_tw_exists 4 (PadicInt.toZMod b) Fb hFb Wb hWb _ hQbne
  have hxbH := hQbht (x, y) xb gb hxbg
  dsimp only at hxbH
  have hFb0 := t5c_F_ne (4 : ZMod p) (PadicInt.toZMod b) Fb hFb
  have hxb : xb = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (A2.map PadicInt.toZMod) /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (B2.map PadicInt.toZMod) := by
    obtain ⟨hh, hQx⟩ := hxbg
    have h := hQbu.symm.trans hQx
    injection h with h1 h2
    rw [hredu] at h1
    exact (mul_left_cancel₀ hFb0 h1).symm
  refine ⟨RatFunc.num R, RatFunc.denom R, RatFunc.denom_ne_zero R, RatFunc.isCoprime_num_denom R,
    hRp, ?_, hsym, A2, B2, hB2, hcross, ?_⟩
  · have hπ : algebraMap ℤ_[p] ℚ_[p] ((x : ℤ_[p]) + (y : ℤ_[p]) * k) =
        (((x, y) : ℤ × ℤ).1 : ℚ_[p]) + (((x, y) : ℤ × ℤ).2 : ℚ_[p]) * algebraMap ℤ_[p] ℚ_[p] k := by
      simp
    rw [hπ]
    exact hdgl
  · rw [← hxb]
    have h1 : ((max (RatFunc.num xb).natDegree (RatFunc.denom xb).natDegree : ℕ) : ℤ) = (p : ℤ) := by
      rw [hxbH, hxy]
    exact_mod_cast h1

/-! ## 13. Satz C -/

set_option maxHeartbeats 1000000 in
theorem t5_satzC (hD45 : H2) (hD6 : H3) (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (x y : ℤ)
    (hxy : (p : ℤ) = x ^ 2 + 13 * y ^ 2) (s k b : ℤ_[p]) (hs : s ^ 2 = 13) (hk : k ^ 2 = -13)
    (hb : 9 * b = 18 - 5 * s) (hπ : (p : ℤ_[p]) ∣ (x : ℤ_[p]) + (y : ℤ_[p]) * k) :
    ∃ (A B : Polynomial ℤ_[p]) (κ : ℤ_[p]), IsUnit κ ∧ A.natDegree ≤ p ∧ A.coeff 0 = 0 ∧
      IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : ℤ_[p]) ∣ A.coeff i) ∧
      Polynomial.C κ * B = ∑ i ∈ range (p + 1),
        Polynomial.C (A.coeff i * b ^ i) * Polynomial.X ^ (p - i) ∧
      κ ^ 2 = b ^ (p + 1) ∧ (p : ℤ_[p]) ∣ κ - b ^ p ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X) =
        Polynomial.C (((x : ℤ_[p]) + (y : ℤ_[p]) * k) ^ 2) * A * B *
          (A ^ 2 + Polynomial.C 4 * A * B + Polynomial.C b * B ^ 2) := by
  obtain ⟨-, -, -, ub, u16⟩ := t5c_consts p hp s b hs hb
  obtain ⟨A0, B0, hcore⟩ := t5c_core hD45 hD6 p hp x y hxy s k b hs hk hb
  obtain ⟨A1, B1, hc1, hA10⟩ := t5c_s12 p hp b ub u16 _ A0 B0 hcore
  obtain ⟨hB1, hcop1, hdeg1, hdgl1, hsym1, hiv1⟩ := hc1
  have hbQ : algebraMap ℤ_[p] ℚ_[p] b ≠ 0 := (ub.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
  obtain ⟨hA1d, hB1d, κ, hκ0, hκB, hκ2⟩ :=
    t5c_s3 p (by omega) (algebraMap ℤ_[p] ℚ_[p] b) hbQ A1 B1 hB1 hcop1 hdeg1 hA10 hsym1
  obtain ⟨A, B, κ', hAd, hA0, hAp, hAi, hκ'B, hκ'2, hκ'u, hB0u, hBi, hdgl⟩ :=
    t5c_s4 p hp b ub _ hπ A1 B1 κ hcop1 hB1 hA1d hB1d hA10 hκ0 hκB hκ2 hdgl1 hiv1
  have hπp : ((x : ℤ_[p]) + (y : ℤ_[p]) * k) ∣ (p : ℤ_[p]) := by
    refine ⟨(x : ℤ_[p]) - (y : ℤ_[p]) * k, ?_⟩
    have h : ((p : ℤ) : ℤ_[p]) = ((x ^ 2 + 13 * y ^ 2 : ℤ) : ℤ_[p]) := by rw [hxy]
    push_cast at h
    rw [h]
    linear_combination (y : ℤ_[p]) ^ 2 * hk
  have hπ0 : ((x : ℤ_[p]) + (y : ℤ_[p]) * k) ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := hπp
    rw [h, zero_mul] at hc
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hc
  have hsign := t5c_s5 p hp b ub u16 _ hπ0 hπp A B κ' hAd hA0 hAp hAi hκ'B hκ'2 hκ'u hB0u hBi hdgl
  exact ⟨A, B, κ', hκ'u, hAd, hA0, hAp, hAi, hκ'B, hκ'2, hsign, hdgl⟩

end blockC

section assembly

/-! Final assembly of part 1 (H1) of oeis-a179536.R1: Block D and the glue. Block A enters as H1,
the data identities D4, D5, D6 of Block C as H2 and H3. -/




/-! Block D -/

lemma t5f_nat (M j : ℕ) (hj : j ≤ M) :
    (2 * M).choose M * M.choose j = (M + j).choose j * (2 * M).choose (M - j) := by
  have h1 : (2 * M).choose M * M.choose j = (2 * M).choose j * (2 * M - j).choose (M - j) :=
    Nat.choose_mul hj
  have h2 : (2 * M).choose (M + j) * (M + j).choose j =
      (2 * M).choose j * (2 * M - j).choose (M + j - j) := Nat.choose_mul (by omega)
  have h3 : (2 * M).choose (M + j) = (2 * M).choose (M - j) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h4 : (2 * M - j).choose (M + j - j) = (2 * M - j).choose (M - j) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [h1, ← h4, ← h2, h3, mul_comm]

lemma t5f_coeff2 {F : Type*} [Field F] (a : F) (n i : ℕ) :
    ((Polynomial.C a * Polynomial.X + 1) ^ n).coeff i = a ^ i * (n.choose i : F) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
  simp_rw [show ∀ l, Polynomial.C (a ^ l) * Polynomial.X ^ l * Polynomial.C ((n.choose l : ℕ) : F) =
      Polynomial.C (a ^ l * ((n.choose l : ℕ) : F)) * Polynomial.X ^ l from fun l => by
        rw [Polynomial.C_mul]; ring]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simp at h; omega)]; simp

lemma t5f_coeffP {F : Type*} [Field F] (m : ℕ) (Y : F) :
    ((Polynomial.C (-Y) * Polynomial.X ^ 2 + (Polynomial.X + 1) ^ 2) ^ m).coeff m =
      ∑ j ∈ range (m + 1), (-Y) ^ j * ((m.choose j : ℕ) : F) *
        (if 2 * j ≤ m then (((2 * (m - j)).choose (m - 2 * j) : ℕ) : F) else 0) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show (Polynomial.C (-Y) * Polynomial.X ^ 2) ^ j * ((Polynomial.X + 1) ^ 2) ^ (m - j) *
      ((m.choose j : ℕ) : Polynomial F) = Polynomial.C ((-Y) ^ j * ((m.choose j : ℕ) : F)) *
        (Polynomial.X ^ (2 * j) * (Polynomial.X + 1) ^ (2 * (m - j))) by
    rw [Polynomial.C_mul, Polynomial.C_pow, ← Polynomial.C_eq_natCast, pow_mul, pow_mul]; ring]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · rw [Polynomial.coeff_X_add_one_pow]
  · simp

lemma t5f_coeffQ {F : Type*} [Field F] (m : ℕ) (X : F) :
    ((Polynomial.C X * Polynomial.X ^ 2 + (Polynomial.C 2 * Polynomial.X + 1)) ^ m).coeff m =
      ∑ k ∈ range (m + 1), X ^ k * ((m.choose k : ℕ) : F) *
        (if 2 * k ≤ m then 2 ^ (m - 2 * k) * (((m - k).choose (m - 2 * k) : ℕ) : F) else 0) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Polynomial.C X * Polynomial.X ^ 2) ^ k * (Polynomial.C 2 * Polynomial.X + 1) ^ (m - k) *
      ((m.choose k : ℕ) : Polynomial F) = Polynomial.C (X ^ k * ((m.choose k : ℕ) : F)) *
        (Polynomial.X ^ (2 * k) * (Polynomial.C 2 * Polynomial.X + 1) ^ (m - k)) by
    rw [Polynomial.C_mul, Polynomial.C_pow, ← Polynomial.C_eq_natCast, pow_mul]; ring]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · rw [t5f_coeff2]
  · simp

theorem t5_D {F : Type*} [Field F] [CharZero F] (m : ℕ) (X : F) :
    ∑ n ∈ range (m + 1), (-1 : F) ^ n * (((2 * n).choose n : ℕ) : F) *
        ((n.choose (m - n) : ℕ) : F) * (1 - X) ^ (m - n) =
      (-2 : F) ^ m * ∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : F) *
        (((2 * k).choose k : ℕ) : F) * (X / 4) ^ k := by
  have hPQ : (Polynomial.C (-(1 - X)) * Polynomial.X ^ 2 + (Polynomial.X + 1) ^ 2) =
      (Polynomial.C X * Polynomial.X ^ 2 + (Polynomial.C 2 * Polynomial.X + 1) : Polynomial F) := by
    rw [map_neg, map_sub, map_one, show (Polynomial.C (2 : F)) = 2 from map_ofNat _ 2]; ring
  have hL : ∑ n ∈ range (m + 1), (-1 : F) ^ n * (((2 * n).choose n : ℕ) : F) *
        ((n.choose (m - n) : ℕ) : F) * (1 - X) ^ (m - n) =
      (-1) ^ m * ((Polynomial.C (-(1 - X)) * Polynomial.X ^ 2 + (Polynomial.X + 1) ^ 2) ^ m).coeff m := by
    rw [t5f_coeffP, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjm : j ≤ m := by simp at hj; omega
    rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
    split_ifs with h2
    · obtain ⟨M, rfl⟩ : ∃ M, m = M + j := ⟨m - j, by omega⟩
      rw [show M + j - j = M by omega, show M + j - 2 * j = M - j by omega]
      have hnat := congrArg (Nat.cast : ℕ → F) (t5f_nat M j (by omega))
      push_cast at hnat
      have hpow : (-1 : F) ^ (M + j) = (-1) ^ M * (-1) ^ j := pow_add _ _ _
      have hjj : (-1 : F) ^ j * (-1) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hpow, neg_pow (1 - X) j]
      linear_combination ((-1 : F) ^ M * (1 - X) ^ j) * hnat -
        ((-1 : F) ^ M * (1 - X) ^ j * ((M + j).choose j : F) * ((2 * M).choose (M - j) : F)) * hjj
    · rw [Nat.choose_eq_zero_of_lt (by omega : m - j < j)]; simp
  have hR : (-2 : F) ^ m * ∑ k ∈ range (m + 1), ((m.choose (2 * k) : ℕ) : F) *
        (((2 * k).choose k : ℕ) : F) * (X / 4) ^ k =
      (-1) ^ m * ((Polynomial.C X * Polynomial.X ^ 2 +
        (Polynomial.C 2 * Polynomial.X + 1)) ^ m).coeff m := by
    rw [t5f_coeffQ, show (-2 : F) ^ m = (-1) ^ m * 2 ^ m by rw [← mul_pow]; norm_num, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    split_ifs with h2
    · have hnat := congrArg (Nat.cast : ℕ → F) (Nat.choose_mul (n := m) (k := 2 * k) (s := k) (by omega))
      rw [show 2 * k - k = k by omega, Nat.choose_symm_of_eq_add (show m - k = k + (m - 2 * k) by omega)] at hnat
      push_cast at hnat
      have h4 : (2 : F) ^ m = 2 ^ (m - 2 * k) * 4 ^ k := by
        rw [show (4 : F) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, show m - 2 * k + 2 * k = m by omega]
      have h4k : (4 : F) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hinv : (4 : F) ^ k * ((4 : F) ^ k)⁻¹ = 1 := mul_inv_cancel₀ h4k
      rw [h4, div_pow, div_eq_mul_inv]
      linear_combination (2 ^ (m - 2 * k) * ((m.choose (2 * k) : ℕ) : F) *
        (((2 * k).choose k : ℕ) : F) * X ^ k : F) * hinv + (2 ^ (m - 2 * k) * X ^ k : F) * hnat
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < 2 * k)]; simp
  rw [hL, hR, hPQ]

/-! Setup helpers -/

lemma t5f_add2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a + b‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma t5f_sub2 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖a - b‖ ≤ B := by
  rw [sub_eq_add_neg]; exact t5f_add2 ha (by rwa [norm_neg])

lemma t5f_mul1 {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} {B : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ B) :
    ‖a * b‖ ≤ B := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

lemma t5f_normN (p : ℕ) [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) : ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out]; exact h

lemma t5f_ndvd (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (a b : ℕ) : ¬ p ∣ 2 ^ a * 3 ^ b := by
  have hpp : p.Prime := Fact.out
  intro h
  rcases (Nat.Prime.dvd_mul hpp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega

lemma t5f_norm2 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := t5f_normN p (2 ^ 1 * 3 ^ 0) (t5f_ndvd p hp7 1 0); norm_num at this; exact this

lemma t5f_norm4 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(4 : ℚ_[p])‖ = 1 := by
  have := t5f_normN p (2 ^ 2 * 3 ^ 0) (t5f_ndvd p hp7 2 0); norm_num at this; exact this

lemma t5f_norm18 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(18 : ℚ_[p])‖ = 1 := by
  have := t5f_normN p (2 ^ 1 * 3 ^ 2) (t5f_ndvd p hp7 1 2); norm_num at this; exact this

lemma t5f_norm1296 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖(1296 : ℚ_[p])‖ = 1 := by
  have := t5f_normN p (2 ^ 4 * 3 ^ 4) (t5f_ndvd p hp7 4 4); norm_num at this; exact this

lemma t5f_one_sub (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : ‖1 - x‖ ≤ 1 :=
  t5f_sub2 (by rw [norm_one]) hx

lemma t5f_coe_ofNat (p : ℕ) [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : ℤ_[p]) : ℚ_[p]) = (OfNat.ofNat n : ℚ_[p]) := by
  rw [← Nat.cast_ofNat (R := ℤ_[p]), PadicInt.coe_natCast, Nat.cast_ofNat]

lemma t5f_intle (p : ℕ) [Fact p.Prime] (z : ℤ) (n : ℕ) (h : (p : ℤ) ^ n ∣ z) :
    ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have := (Padic.norm_int_le_pow_iff_dvd z n).mpr (by exact_mod_cast h)
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at this

lemma t5f_intdvd (p : ℕ) [Fact p.Prime] (z : ℤ) (n : ℕ) (h : ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ) ^ n ∣ z := by
  have := (Padic.norm_int_le_pow_iff_dvd z n).mp (by rwa [zpow_neg, zpow_natCast, ← inv_pow])
  exact_mod_cast this

lemma t5f_fermat (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (a b : ℕ) :
    ‖((2 ^ a * 3 ^ b : ℕ) : ℚ_[p]) ^ (p - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hpp : p.Prime := Fact.out
  have hcop : IsCoprime (((2 ^ a * 3 ^ b : ℕ) : ℤ)) (p : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (t5f_ndvd p hp7 a b))
  have h := (Int.ModEq.pow_card_sub_one_eq_one hpp hcop).symm.dvd
  have := t5f_intle p ((((2 ^ a * 3 ^ b : ℕ) : ℤ)) ^ (p - 1) - 1) 1 (by rw [pow_one]; exact h)
  rw [pow_one] at this
  push_cast at this ⊢
  exact this

lemma t5f_unit_close (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) {z : ℚ_[p]} (hz : ‖z - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖z‖ = 1 := by
  have hp : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p))
  have h1 : ‖z‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (z - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (hz.trans hp.le) le_rfl)
  have h2 : 1 ≤ ‖z‖ := by
    have := IsUltrametricDist.norm_add_le_max z (-(z - 1))
    rw [show z + -(z - 1) = 1 by ring, norm_one, norm_neg] at this
    rcases le_max_iff.mp this with h | h
    · exact h
    · linarith
  exact le_antisymm h1 h2

lemma t5f_sqrt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ℤ) (hc : IsSquare (c : ZMod p))
    (hc0 : (c : ZMod p) ≠ 0) : ∃ z : ℤ_[p], z ^ 2 = c := by
  obtain ⟨r, hr⟩ := hc
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (r.val : ℤ) := ⟨_, rfl⟩
  have har : (a : ZMod p) = r := by rw [ha]; simp
  have hr0 : r ≠ 0 := by rintro rfl; apply hc0; rw [hr, mul_zero]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℤ) : ZMod p) = 0 := by rw [Int.cast_ofNat]; exact h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    have := Int.le_of_dvd (by norm_num) h'
    have := (Fact.out : p.Prime).two_le
    omega
  have hdvd : (p : ℤ) ∣ a ^ 2 - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, har, hr]; ring
  have hndvd : ¬ (p : ℤ) ∣ 2 * a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, har, Int.cast_ofNat]
    exact mul_ne_zero h2 hr0
  have hn1 : ‖((a ^ 2 - c : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr hdvd
  have hn2 : ‖((2 * a : ℤ) : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp (fun h => hndvd ((PadicInt.norm_int_lt_one_iff_dvd _).mp h)))
  have e1 : Polynomial.aeval (a : ℤ_[p]) (Polynomial.X ^ 2 - Polynomial.C (c : ℤ_[p])) =
      ((a ^ 2 - c : ℤ) : ℤ_[p]) := by simp
  have e2 : Polynomial.aeval (a : ℤ_[p])
      (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C (c : ℤ_[p]))) =
      ((2 * a : ℤ) : ℤ_[p]) := by simp; norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := Polynomial.X ^ 2 - Polynomial.C (c : ℤ_[p]))
    (a := (a : ℤ_[p])) (by rw [e1, e2, hn2, one_pow]; exact hn1)
  refine ⟨z, ?_⟩
  simp at hz
  linear_combination hz

/-! One root: Satz C + Satz B2 + Block D -/

theorem t5f_root (hD45 : H2) (hD6 : H3) (p : ℕ) [Fact p.Prime] (hp17 : 17 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (x y : ℤ)
    (hxy : (p : ℤ) = x ^ 2 + 13 * y ^ 2) (s k πb : ℤ_[p]) (hs : s ^ 2 = 13) (hk : k ^ 2 = -13)
    (hπ : (p : ℤ_[p]) ∣ (x : ℤ_[p]) + (y : ℤ_[p]) * k)
    (hππ : ((x : ℤ_[p]) + (y : ℤ_[p]) * k) * πb = p) (hπb : IsUnit πb)
    (X : ℚ_[p]) (hX : X = (1 + 5 * (s : ℚ_[p]) / 18) / 2) :
    ∃ w : ℚ_[p], w ^ 2 = (1 - X) ^ (2 * m) ∧ ‖w - 1‖ ≤ (p : ℝ)⁻¹ ∧
      ‖(∑ j ∈ range (m + 1), ((m.choose (2 * j) : ℕ) : ℚ_[p]) *
          (((2 * j).choose j : ℕ) : ℚ_[p]) * (X / 4) ^ j) ^ 2 - w * (πb : ℚ_[p]) ^ 2‖ ≤
        (p : ℝ)⁻¹ ^ 2 := by
  have hp7 : 7 ≤ p := by omega
  have h9 : IsUnit (9 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, t5f_coe_ofNat]
    have := t5f_normN p (2 ^ 0 * 3 ^ 2) (t5f_ndvd p hp7 0 2)
    norm_num at this
    exact this
  obtain ⟨u, hu⟩ := h9
  obtain ⟨b, hbdef⟩ : ∃ b : ℤ_[p], b = (↑u⁻¹ : ℤ_[p]) * (18 - 5 * s) := ⟨_, rfl⟩
  have huu : (↑u⁻¹ : ℤ_[p]) * 9 = 1 := by rw [← hu, Units.inv_mul]
  have hb : 9 * b = 18 - 5 * s := by rw [hbdef, ← mul_assoc, mul_comm 9, huu, one_mul]
  have hbu : IsUnit b := by
    refine isUnit_iff_exists_inv.mpr ⟨-81 * ((↑u⁻¹ : ℤ_[p]) * (18 + 5 * s)), ?_⟩
    rw [hbdef]
    linear_combination (2025 * (↑u⁻¹ : ℤ_[p]) ^ 2) * hs + (9 * (↑u⁻¹ : ℤ_[p]) + 1) * huu
  obtain ⟨A, B, κ, hκ, hAdeg, hA0, hAp, hAi, hB, hκ2, hκb, hDGL⟩ :=
    t5_satzC hD45 hD6 p hp17 x y hxy s k b hs hk hb hπ
  have hB2 := t5_B2 p (by omega) m hm b _ πb κ hππ hπb hκ hbu.ne_zero A B hAdeg hA0 hAp hAi hB hDGL
  have hbq9 : (b : ℚ_[p]) * 9 = 18 - 5 * (s : ℚ_[p]) := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hb
    simp only [PadicInt.coe_mul, PadicInt.coe_sub] at this
    rw [t5f_coe_ofNat, t5f_coe_ofNat, t5f_coe_ofNat] at this
    linear_combination this
  have hκq2 : (κ : ℚ_[p]) ^ 2 = (b : ℚ_[p]) ^ (p + 1) := by
    rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, hκ2]
  have hκn : ‖(κ : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hκ
  have hbn : ‖(b : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hbu
  have hκ0 : (κ : ℚ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at hκn; norm_num at hκn
  have hb0 : (b : ℚ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at hbn; norm_num at hbn
  have h4n : ‖(4 : ℚ_[p]) ^ m‖ = 1 := by rw [norm_pow, t5f_norm4 p hp7, one_pow]
  have h40 : (4 : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hκb' : ‖(b : ℚ_[p]) ^ p - (κ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨c, hc⟩ := hκb
    have : (b : ℚ_[p]) ^ p - (κ : ℚ_[p]) = -((p : ℚ_[p]) * (c : ℚ_[p])) := by
      rw [← PadicInt.coe_pow, ← PadicInt.coe_sub, ← PadicInt.coe_natCast, ← PadicInt.coe_mul,
        ← hc, ← PadicInt.coe_neg, neg_sub]
    rw [this, norm_neg, norm_mul, Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)
  have h4m : ‖(4 : ℚ_[p]) ^ m - 1‖ ≤ (p : ℝ)⁻¹ := by
    have := t5f_fermat p hp7 1 0
    rwa [show ((2 ^ 1 * 3 ^ 0 : ℕ) : ℚ_[p]) ^ (p - 1) = 4 ^ m by
      rw [show p - 1 = 2 * m by omega, pow_mul]; norm_num] at this
  have hD := t5_D (F := ℚ_[p]) m (1 - (b : ℚ_[p]) / 4)
  rw [sub_sub_cancel] at hD
  have hXb : 1 - (b : ℚ_[p]) / 4 = X := by
    rw [hX]; linear_combination (-1 / 36 : ℚ_[p]) * hbq9
  rw [hD, hXb] at hB2
  have hm2 : ((-2 : ℚ_[p]) ^ m) ^ 2 = 4 ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e1 : (b : ℚ_[p]) ^ p = (b : ℚ_[p]) ^ (2 * m + 1) := congrArg (fun n : ℕ => (b : ℚ_[p]) ^ n) hm
  have e2 : (b : ℚ_[p]) ^ (p + 1) = (b : ℚ_[p]) ^ (2 * m + 1 + 1) :=
    congrArg (fun n : ℕ => (b : ℚ_[p]) ^ (n + 1)) hm
  refine ⟨(b : ℚ_[p]) ^ p / ((κ : ℚ_[p]) * 4 ^ m), ?_, ?_, ?_⟩
  · rw [show 1 - X = (b : ℚ_[p]) / 4 by rw [← hXb]; ring, div_pow, mul_pow, hκq2, e1, e2, div_pow]
    field_simp
    ring
  · rw [show (b : ℚ_[p]) ^ p / ((κ : ℚ_[p]) * 4 ^ m) - 1 =
        (((b : ℚ_[p]) ^ p - κ) - κ * (4 ^ m - 1)) / ((κ : ℚ_[p]) * 4 ^ m) by
          field_simp; ring,
      norm_div, norm_mul, hκn, h4n, one_mul, div_one]
    exact t5f_sub2 hκb' (t5f_mul1 (le_of_eq hκn) h4m)
  · set H := ∑ j ∈ range (m + 1), ((m.choose (2 * j) : ℕ) : ℚ_[p]) *
          (((2 * j).choose j : ℕ) : ℚ_[p]) * (X / 4) ^ j with hH
    rw [show H ^ 2 - (b : ℚ_[p]) ^ p / ((κ : ℚ_[p]) * 4 ^ m) * (πb : ℚ_[p]) ^ 2 =
        ((κ : ℚ_[p]) * ((-2 : ℚ_[p]) ^ m * H) ^ 2 - (b : ℚ_[p]) ^ p * (πb : ℚ_[p]) ^ 2) /
          ((κ : ℚ_[p]) * 4 ^ m) by
          rw [mul_pow, hm2]; field_simp,
      norm_div, norm_mul, hκn, h4n, one_mul, div_one]
    exact hB2

/-! Combining the two roots -/

theorem t5f_prod (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (c v w : ℚ_[p]) (hsq : c ^ 2 = (v * w) ^ 2)
    (hc1 : ‖c - 1‖ ≤ (p : ℝ)⁻¹) (hv1 : ‖v - 1‖ ≤ (p : ℝ)⁻¹) (hw1 : ‖w - 1‖ ≤ (p : ℝ)⁻¹) :
    c = v * w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hp : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p))
    have hvn := t5f_unit_close p hp7 hv1
    have hvw : ‖v * w - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [show v * w - 1 = v * (w - 1) + (v - 1) by ring]
      exact t5f_add2 (t5f_mul1 (le_of_eq hvn) hw1) hv1
    have h2 : (2 : ℚ_[p]) = -(c - 1) - (v * w - 1) := by rw [h]; ring
    have := t5f_norm2 p hp7
    rw [h2] at this
    have hle : ‖-(c - 1) - (v * w - 1)‖ ≤ (p : ℝ)⁻¹ := t5f_sub2 (by rwa [norm_neg]) hvw
    linarith

theorem t5f_final (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (X P hX hY v w : ℚ_[p]) (hX1 : ‖X‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hv : v ^ 2 = X ^ (2 * m)) (hw : w ^ 2 = (1 - X) ^ (2 * m))
    (hv1 : ‖v - 1‖ ≤ (p : ℝ)⁻¹) (hw1 : ‖w - 1‖ ≤ (p : ℝ)⁻¹)
    (hvw : (X * (1 - X)) ^ m = v * w)
    (h1 : ‖hX ^ 2 - w * P‖ ≤ (p : ℝ)⁻¹ ^ 2) (h2 : ‖hY ^ 2 - v * P‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ‖((X + X ^ p) * hX ^ 2 + ((1 - X) + (1 - X) ^ p) * hY ^ 2) / (2 * (X * (1 - X)) ^ m) - P‖ ≤
      (p : ℝ)⁻¹ ^ 2 := by
  have hvn := t5f_unit_close p hp7 hv1
  have hwn := t5f_unit_close p hp7 hw1
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hvn; norm_num at hvn
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hwn; norm_num at hwn
  have h2n := t5f_norm2 p hp7
  have hXp : X ^ p = X * v ^ 2 := by
    rw [hv, congrArg (fun n : ℕ => X ^ n) hm]; ring
  have hYp : (1 - X) ^ p = (1 - X) * w ^ 2 := by
    rw [hw, congrArg (fun n : ℕ => (1 - X) ^ n) hm]; ring
  rw [hXp, hYp, hvw]
  have key : ((X + X * v ^ 2) * hX ^ 2 + ((1 - X) + (1 - X) * w ^ 2) * hY ^ 2) / (2 * (v * w)) - P =
      (X * (1 + v ^ 2) / (2 * v * w)) * (hX ^ 2 - w * P) +
        ((1 - X) * (1 + w ^ 2) / (2 * v * w)) * (hY ^ 2 - v * P) +
        P * X / (2 * v) * (v - 1) ^ 2 + P * (1 - X) / (2 * w) * (w - 1) ^ 2 := by
    field_simp
    ring
  rw [key]
  have hY1 : ‖1 - X‖ ≤ 1 := t5f_one_sub p hX1
  have hv2 : ‖1 + v ^ 2‖ ≤ 1 := t5f_add2 (by rw [norm_one]) (by rw [norm_pow, hvn, one_pow])
  have hw2 : ‖1 + w ^ 2‖ ≤ 1 := t5f_add2 (by rw [norm_one]) (by rw [norm_pow, hwn, one_pow])
  have hc1 : ‖X * (1 + v ^ 2) / (2 * v * w)‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, h2n, hvn, hwn, mul_one, mul_one, div_one]
    exact mul_le_one₀ hX1 (norm_nonneg _) hv2
  have hc2 : ‖(1 - X) * (1 + w ^ 2) / (2 * v * w)‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, h2n, hvn, hwn, mul_one, mul_one, div_one]
    exact mul_le_one₀ hY1 (norm_nonneg _) hw2
  have hc3 : ‖P * X / (2 * v)‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_mul, h2n, hvn, mul_one, div_one]
    exact mul_le_one₀ hP (norm_nonneg _) hX1
  have hc4 : ‖P * (1 - X) / (2 * w)‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_mul, h2n, hwn, mul_one, div_one]
    exact mul_le_one₀ hP (norm_nonneg _) hY1
  have hsq : ∀ z : ℚ_[p], ‖z - 1‖ ≤ (p : ℝ)⁻¹ → ‖(z - 1) ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun z hz => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  exact t5f_add2 (t5f_add2 (t5f_add2 (t5f_mul1 hc1 h1) (t5f_mul1 hc2 h2))
    (t5f_mul1 hc3 (hsq v hv1))) (t5f_mul1 hc4 (hsq w hw1))

/-! Part 1 (H1) -/

theorem t5_H1 (hA : H1) (hD45 : H2) (hD6 : H3) : ∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = 1 → jacobiSym (-1) p = 1 →
    ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2] := by
  intro p hpp hp2 hj13 hj1 x y hxy
  have := Fact.mk hpp
  obtain ⟨m, hm⟩ := hpp.odd_of_ne_two hp2
  have hm2 : Even m := by
    rcases Nat.even_or_odd m with he | ho
    · exact he
    · exfalso
      rw [jacobiSym.at_neg_one ⟨m, hm⟩,
        ZMod.χ₄_nat_three_mod_four (by obtain ⟨r, hr⟩ := ho; omega)] at hj1
      norm_num at hj1
  have hp13 : p ≠ 13 := by rintro rfl; norm_num at hj13
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h1 : (p : ℤ) = ((x.natAbs * x.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.natAbs_mul_self']; linear_combination hxy
    have h2 : p = x.natAbs * x.natAbs := by exact_mod_cast h1
    by_cases h3 : x.natAbs = 1
    · rw [h3] at h2; exact hpp.one_lt.ne' (by omega)
    · exact Nat.not_prime_mul h3 h3 (h2 ▸ hpp)
  have hp17 : 17 ≤ p := by
    have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy0))
    have : (13 : ℤ) ≤ p := by nlinarith [sq_nonneg x]
    have : 13 ≤ p := by exact_mod_cast this
    obtain ⟨r, hr⟩ := hm2
    omega
  have hp7 : 7 ≤ p := by omega
  -- square roots of 13 and -1 in ℤ_p
  have h13ne : ((13 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have : (p : ℤ) ≤ 13 := Int.le_of_dvd (by norm_num) h
    omega
  have h13 : IsSquare ((13 : ℤ) : ZMod p) := by
    have hrec : jacobiSym ((13 : ℕ) : ℤ) p = jacobiSym (p : ℤ) 13 :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) ⟨m, hm⟩
    have hl : legendreSym p 13 = 1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]; push_cast at hrec; rw [hrec, hj13]
    exact (legendreSym.eq_one_iff p h13ne).mp hl
  have hn1 : IsSquare (((-1 : ℤ)) : ZMod p) := by
    push_cast
    exact ZMod.exists_sq_eq_neg_one_iff.mpr (by obtain ⟨r, hr⟩ := hm2; omega)
  have hn1ne : (((-1 : ℤ)) : ZMod p) ≠ 0 := by push_cast; exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨s, hs⟩ := t5f_sqrt p hp2 13 h13 h13ne
  obtain ⟨i, hi⟩ := t5f_sqrt p hp2 (-1) hn1 hn1ne
  push_cast at hs hi
  have hxyZ : (p : ℤ_[p]) = (x : ℤ_[p]) ^ 2 + 13 * (y : ℤ_[p]) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ℤ_[p]) hxy; push_cast at this; exact this
  have hfac : ((x : ℤ_[p]) + (y : ℤ_[p]) * (s * i)) * ((x : ℤ_[p]) - (y : ℤ_[p]) * (s * i)) = p := by
    linear_combination (-1 : ℤ_[p]) * hxyZ - (y : ℤ_[p]) ^ 2 * s ^ 2 * hi + (y : ℤ_[p]) ^ 2 * hs
  obtain ⟨k, hk, hπ⟩ : ∃ k : ℤ_[p], k ^ 2 = -13 ∧ (p : ℤ_[p]) ∣ (x : ℤ_[p]) + (y : ℤ_[p]) * k := by
    have hk0 : (s * i) ^ 2 = -13 := by rw [mul_pow, hs, hi]; norm_num
    rcases (PadicInt.prime_p).dvd_or_dvd ⟨1, by rw [hfac, mul_one]⟩ with h | h
    · exact ⟨s * i, hk0, h⟩
    · exact ⟨-(s * i), by rw [neg_sq, hk0], by rw [mul_neg, ← sub_eq_add_neg]; exact h⟩
  obtain ⟨πb, hπbdef⟩ : ∃ πb : ℤ_[p], πb = (x : ℤ_[p]) - (y : ℤ_[p]) * k := ⟨_, rfl⟩
  have hππ : ((x : ℤ_[p]) + (y : ℤ_[p]) * k) * πb = p := by
    rw [hπbdef]; linear_combination (-1 : ℤ_[p]) * hxyZ - (y : ℤ_[p]) ^ 2 * hk
  -- πb is a unit
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hxp : ¬ (p : ℤ) ∣ x := by
    intro hx
    have h13y : (p : ℤ) ∣ 13 * y ^ 2 := by
      rw [show 13 * y ^ 2 = (p : ℤ) - x ^ 2 by linear_combination -hxy]
      exact dvd_sub dvd_rfl (dvd_pow hx two_ne_zero)
    rcases hpz.dvd_or_dvd h13y with h | h
    · have := Int.le_of_dvd (by norm_num) h; omega
    · have hy := hpz.dvd_of_dvd_pow h
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have : (p : ℤ) * ((p : ℤ) * (a ^ 2 + 13 * c ^ 2)) = (p : ℤ) * 1 := by
        linear_combination -hxy
      exact hpz.not_dvd_one ⟨_, (mul_left_cancel₀ hp0 this).symm⟩
  have h2x : ¬ (p : ℤ) ∣ 2 * x := by
    intro h
    rcases hpz.dvd_or_dvd h with h | h
    · have := Int.le_of_dvd (by norm_num) h; omega
    · exact hxp h
  have hπbu : IsUnit πb := by
    rw [PadicInt.isUnit_iff]
    have hn2x : ‖((2 * x : ℤ) : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp (fun h => h2x ((PadicInt.norm_int_lt_one_iff_dvd _).mp h)))
    have hnπ : ‖(x : ℤ_[p]) + (y : ℤ_[p]) * k‖ < 1 := by
      obtain ⟨c, hc⟩ := hπ
      rw [hc, norm_mul, PadicInt.norm_p]
      calc (p : ℝ)⁻¹ * ‖c‖ ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
        _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hpp.one_lt)
    have hsum : ((2 * x : ℤ) : ℤ_[p]) = πb + ((x : ℤ_[p]) + (y : ℤ_[p]) * k) := by
      rw [hπbdef]; push_cast; ring
    have := PadicInt.nonarchimedean πb ((x : ℤ_[p]) + (y : ℤ_[p]) * k)
    rw [← hsum, hn2x] at this
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    rcases le_max_iff.mp this with h | h
    · exact h
    · linarith
  -- the point X
  obtain ⟨X, hXdef⟩ : ∃ X : ℚ_[p], X = (1 - 5 * (s : ℚ_[p]) / 18) / 2 := ⟨_, rfl⟩
  have hs1 : ‖(s : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one s
  have hsq : (s : ℚ_[p]) ^ 2 = 13 := by rw [← PadicInt.coe_pow, hs, t5f_coe_ofNat]
  have hXX : X * (1 - X) = -1 / 1296 := by
    rw [hXdef]; linear_combination (-25 / 1296 : ℚ_[p]) * hsq
  have hX1 : ‖X‖ ≤ 1 := by
    have h5 : ‖(5 : ℚ_[p])‖ ≤ 1 := by
      have := Padic.norm_int_le_one (p := p) 5; push_cast at this; exact this
    rw [hXdef, norm_div, t5f_norm2 p hp7, div_one]
    refine t5f_sub2 (by rw [norm_one]) ?_
    rw [norm_div, t5f_norm18 p hp7, div_one, norm_mul]
    exact mul_le_one₀ h5 (norm_nonneg _) hs1
  obtain ⟨w, hw2, hw1, hwb⟩ := t5f_root hD45 hD6 p hp17 m hm x y hxy (-s) k πb (by rw [neg_sq, hs]) hk hπ
    hππ hπbu X (by rw [hXdef, PadicInt.coe_neg]; ring)
  obtain ⟨v, hv2, hv1, hvb⟩ := t5f_root hD45 hD6 p hp17 m hm x y hxy s k πb hs hk hπ
    hππ hπbu (1 - X) (by rw [hXdef]; ring)
  rw [sub_sub_cancel] at hv2
  have hSapp := hA p hp7 m hm (s : ℚ_[p]) X hsq hs1 hXdef
  have hc1 : ‖(X * (1 - X)) ^ m - 1‖ ≤ (p : ℝ)⁻¹ := by
    have hc : (X * (1 - X)) ^ m * 1296 ^ m = 1 := by
      rw [hXX, ← mul_pow]; norm_num; exact hm2.neg_one_pow
    have hf := t5f_fermat p hp7 2 2
    rw [show ((2 ^ 2 * 3 ^ 2 : ℕ) : ℚ_[p]) ^ (p - 1) = 1296 ^ m by
      rw [show p - 1 = 2 * m by omega, pow_mul]; norm_num] at hf
    have hcle : ‖(X * (1 - X)) ^ m‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
        (by rw [norm_mul]; exact mul_le_one₀ hX1 (norm_nonneg _) (t5f_one_sub p hX1))
    rw [show (X * (1 - X)) ^ m - 1 = -((X * (1 - X)) ^ m * (1296 ^ m - 1)) by
      linear_combination hc]
    rw [norm_neg]
    exact t5f_mul1 hcle hf
  have hvw : (X * (1 - X)) ^ m = v * w :=
    t5f_prod p hp7 _ v w (by rw [mul_pow v w, hv2, hw2, ← pow_mul, mul_pow, mul_comm m 2])
      hc1 hv1 hw1
  have hP : ‖(πb : ℚ_[p]) ^ 2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one πb)
  have hfin := t5f_final p hp7 m hm X ((πb : ℚ_[p]) ^ 2) _ _ v w hX1 hP hv2 hw2 hv1 hw1 hvw hwb hvb
  have hS : ‖((S p : ℤ) : ℚ_[p]) - (πb : ℚ_[p]) ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    have := t5f_add2 hSapp hfin
    rwa [sub_add_sub_cancel] at this
  have hπ2 : ‖(((x : ℤ_[p]) + (y : ℤ_[p]) * k : ℤ_[p]) : ℚ_[p]) ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    obtain ⟨c, hc⟩ := hπ
    rw [hc, PadicInt.coe_mul, PadicInt.coe_natCast, mul_pow, norm_mul, norm_pow, norm_pow,
      Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one c))
  have hk' : (k : ℚ_[p]) ^ 2 = -13 := by
    rw [← PadicInt.coe_pow, hk, PadicInt.coe_neg, t5f_coe_ofNat]
  have hxyQ : (p : ℚ_[p]) = (x : ℚ_[p]) ^ 2 + 13 * (y : ℚ_[p]) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ℚ_[p]) hxy; push_cast at this; exact this
  have hid : (((S p - (4 * x ^ 2 - 2 * p) : ℤ)) : ℚ_[p]) =
      (((S p : ℤ) : ℚ_[p]) - (πb : ℚ_[p]) ^ 2) -
        (((x : ℤ_[p]) + (y : ℤ_[p]) * k : ℤ_[p]) : ℚ_[p]) ^ 2 := by
    rw [hπbdef]
    push_cast
    linear_combination (2 : ℚ_[p]) * hxyQ + 2 * (y : ℚ_[p]) ^ 2 * hk'
  have hdvd := t5f_intdvd p _ 2 (by rw [hid]; exact t5f_sub2 hS hπ2)
  exact (Int.modEq_iff_dvd.mpr hdvd).symm

end assembly

theorem main : H1 → H2 → H3 → OMA.R_oeis_a179536_R1.H1 := by
  intro hA hD45 hD6
  unfold OMA.R_oeis_a179536_R1.H1
  exact t5_H1 hA hD45 hD6

end OMA.R_oeis_a179536_R1_H1_R1
