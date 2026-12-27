module

public import BilinearSampling.ReciprocalProduct
public import PrimeVariance.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complete reciprocal moments at arbitrary moduli -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {q a h p m n : ℕ} [NeZero q]

def SimpleAt (q a p : ℕ) := p.Prime ∧ p ∣ q ∧ ¬p*p ∣ q ∧ ¬p ∣ a

def goodSet (q a : ℕ) := q.primeFactors.filter fun p => ¬p*p ∣ q ∧ ¬p ∣ a

def saving (q a : ℕ) := ∏ p ∈ goodSet q a, p

theorem good_iff : p ∈ goodSet q a ↔ SimpleAt q a p := by
  simp only [goodSet, mem_filter, Nat.mem_primeFactors, SimpleAt, NeZero.ne q,
    ne_eq, not_false_eq_true, and_true, and_assoc]

theorem saving_dvd : saving q a ∣ q :=
  prod_primes_dvd _ (fun _ hp => (good_iff.mp hp).1.prime) (fun _ hp => (good_iff.mp hp).2.1)

theorem saving_pos : 0 < saving q a := Nat.pos_of_dvd_of_pos saving_dvd (NeZero.pos _)

theorem good_card : 2 ^ (goodSet q a).card ≤ q.divisors.card := by
  let f (s : Finset ℕ) := ∏ p ∈ s, p
  have he {s : Finset ℕ} (hs : s ∈ (goodSet q a).powerset) : (f s).primeFactors = s :=
    Nat.primeFactors_prod fun _ h => (good_iff.mp (mem_powerset.mp hs h)).1
  rw [← card_powerset]
  apply card_le_card_of_injOn f
  · intro s hs
    exact Nat.mem_divisors.mpr
      ⟨(prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp hs)).trans saving_dvd,
        NeZero.ne q⟩
  · intro s hs t ht heq
    exact (he hs).symm.trans ((congrArg Nat.primeFactors heq).trans (he ht))

omit [NeZero q] in
theorem SimpleAt.left (hp : SimpleAt (p*m) a p) : p.Coprime m := by
  exact hp.1.coprime_iff_not_dvd.mpr fun h => hp.2.2.1 (mul_dvd_mul_left p h)

omit [NeZero q] in
theorem SimpleAt.right (hp : p.Prime) (hr : SimpleAt (p*m) a n) (hn : n ≠ p) :
    SimpleAt m a n := by
  refine ⟨hr.1, ?_, fun h => hr.2.2.1 (h.trans (dvd_mul_left ..)), hr.2.2.2⟩
  exact (hr.1.dvd_mul.mp hr.2.1).resolve_left (mt (Nat.prime_dvd_prime_iff_eq hr.1 hp).mp hn)

theorem split_cost {ψ : AddChar (ZMod q) ℂ} (hψ : Function.Injective ψ) (k : ℕ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, SimpleAt q a p) :
    ‖gowersMoment (k+1) (pulse ψ a)‖ ≤ ((2:ℝ)^(k+3))^s.card / ∏ p ∈ s, (p:ℝ) := by
  induction s using Finset.induction_on generalizing q with
  | empty => simpa using moment_trivial (k+1) (pulse_norm ψ a)
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self ..)
    obtain ⟨m,rfl⟩ := h.2.1
    have : Fact p.Prime := ⟨h.1⟩
    have : NeZero m := ⟨right_ne_zero_of_mul (NeZero.ne (p*m))⟩
    let e := ZMod.chineseRemainder h.left
    have h1 := field_bound (left_injective e hψ)
      (mt (ZMod.natCast_eq_zero_iff a p).mp h.2.2.2) k
    rw [ZMod.card] at h1
    have h2 := ih (right_injective e hψ) fun n hn =>
      (hs n (mem_insert_of_mem hn)).right h.1 (by rintro rfl; contradiction)
    rw [split_moment e ψ, norm_mul, card_insert_of_notMem hp, prod_insert hp, pow_succ']
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem composite_bound {ψ : AddChar (ZMod q) ℂ} (hψ : Function.Injective ψ) (k a : ℕ) :
    ‖gowersMoment (k+1) (pulse ψ a)‖ ≤
      (q.divisors.card:ℝ)^(k+3) / saving q a := by
  refine (split_cost hψ k (goodSet q a) (fun _ h => good_iff.mp h)).trans ?_
  rw [saving, Nat.cast_prod, ← pow_mul, mul_comm, pow_mul]
  have h : (2:ℝ)^(goodSet q a).card ≤ q.divisors.card := by exact_mod_cast good_card
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)

end Poles

end
end
end Sampling
