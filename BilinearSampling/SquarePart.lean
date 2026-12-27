module

public import BilinearSampling.SimplePrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First powers, the powerful part, and a single square divisor -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Poles

variable {q p h n : ℕ} [NeZero q] {Q σ : ℝ}

/-- The factor containing the prime powers of exponent at least two. -/
def heavy (q : ℕ) :=
  ∏ p ∈ q.primeFactors with p*p ∣ q, p ^ q.factorization p

def sqBase (q : ℕ) :=
  ∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2)

theorem split_modulus (q : ℕ) [NeZero q] : saving q 1 * heavy q = q := by
  rw [saving, goodSet, heavy, prod_filter, prod_filter, ← prod_mul_distrib]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization (NeZero.ne q)).symm
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨pr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  by_cases hh : p*p ∣ q
  · simp [hh]
  · have hl : 1 ≤ q.factorization p := (pr.pow_dvd_iff_le_factorization hn).mp (by simpa)
    have hu : ¬2 ≤ q.factorization p := mt (pr.pow_dvd_iff_le_factorization hn).mpr (by
      simpa only [sq] using hh)
    simp [hh,pr.not_dvd_one,show q.factorization p = 1 by omega]

theorem heavy_pos (q : ℕ) [NeZero q] : 0 < heavy q := by
  exact Nat.pos_of_mul_pos_left (show 0 < saving q 1 * heavy q by
    rw [split_modulus];exact NeZero.pos q)

theorem base_dvd (q : ℕ) [NeZero q] : sqBase q ^ 2 ∣ q := by
  rw [sqBase, ← prod_pow]
  refine dvd_trans ?_ (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (NeZero.ne q)).symm)
  exact prod_dvd_prod_of_dvd _ _ fun p _ => by rw [← pow_mul];exact Nat.pow_dvd_pow _ (by omega)

theorem base_pos (q : ℕ) [NeZero q] : 0 < sqBase q := by
  have hh := Nat.pos_of_dvd_of_pos (base_dvd q) (NeZero.pos _)
  exact Nat.pos_of_ne_zero (fun he => by simp [he] at hh)

/-- The repeated-prime part is bounded by the cube of the square divisor's root. -/
theorem heavy_le (q : ℕ) [NeZero q] : heavy q ≤ sqBase q ^ 3 := by
  apply Nat.le_of_dvd (pow_pos (base_pos q) 3)
  rw [heavy,prod_filter,sqBase,← prod_pow]
  refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  rw [← pow_mul]
  split_ifs with h
  · obtain ⟨pr,_,hn⟩ := Nat.mem_primeFactors.mp hp
    have hu : 2 ≤ q.factorization p :=
      (pr.pow_dvd_iff_le_factorization hn).mp (by rw [sq];exact h)
    exact Nat.pow_dvd_pow p (by omega)
  · exact one_dvd _

theorem single_bound (q h : ℕ) [NeZero q] :
    saving q 1 ≤ saving q h * q.gcd h := by
  let s := goodSet q 1
  have he : goodSet q h = s.filter (fun p => ¬p ∣ h) := by
    ext p
    have hm : p ∈ s ↔ p.Prime ∧ p ∣ q ∧ ¬p*p ∣ q := by
      rw [show s = goodSet q 1 by rfl, good_iff, SimpleAt]
      exact ⟨fun v => ⟨v.1,v.2.1,v.2.2.1⟩,fun v => ⟨v.1,v.2.1,v.2.2,v.1.not_dvd_one⟩⟩
    rw [mem_filter, hm, good_iff, SimpleAt]
    tauto
  have hd : (∏ p ∈ s with p ∣ h, p) ∣ q.gcd h := by
    apply prod_primes_dvd
    · exact fun _ hp => (good_iff.mp (mem_filter.mp hp).1).1.prime
    · exact fun _ hp => Nat.dvd_gcd (good_iff.mp (mem_filter.mp hp).1).2.1 (mem_filter.mp hp).2
  rw [saving, saving, he]
  change (∏ p ∈ s, p) ≤ _
  rw [← prod_filter_mul_prod_filter_not s (fun p => p ∣ h), mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left h (NeZero.pos q)) hd)

theorem saving_lower (q h : ℕ) [NeZero q] :
    q ≤ saving q h * (heavy q * q.gcd h) := by
  exact (le_of_eq (split_modulus q).symm).trans
    ((Nat.mul_le_mul_right _ (single_bound q h)).trans_eq (by ring))

end Poles

end
end
end Sampling
