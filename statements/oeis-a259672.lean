import Mathlib

/-!
# Consecutive terms in OEIS A259672

Source: Michel Lagneau, https://oeis.org/A259672 (Comments).
The conjecture concerns pairs of consecutive integers both belonging to A259672,
not merely the infinitude of A259672 itself. For example, 8 and 9 both belong:
the greatest prime factors of 8, 9 and 10 are 2, 3 and 5.
-/

namespace OMA.S_oeis_a259672

/-- The greatest prime factor, used only for inputs at least two. -/
def greatestPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id

/-- Membership in A259672: the two greatest prime factors are consecutive primes
in increasing order. Both are prime because their arguments are at least two. -/
def inSequence (k : ℕ) : Prop :=
  let p := greatestPrimeFactor k
  let q := greatestPrimeFactor (k + 1)
  2 ≤ k ∧ p < q ∧ ∀ r ∈ Finset.Ioo p q, ¬ Nat.Prime r

/-- Infinitely many integers start a pair of consecutive terms. -/
theorem main : {k : ℕ | inSequence k ∧ inSequence (k + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a259672
