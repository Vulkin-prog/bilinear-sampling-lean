module

public import BilinearSampling.LogPrimes
public import BilinearSampling.FullInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All smaller moduli lift to the same dyad -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Descent

open Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m r p : ℕ} {Y₀ T : ℝ}


theorem factor_target (hq : 0 < Q) (hx : 0 < q) (hp : p ∈ factors (Q/q)) :
    q*p ∈ segment Q (2*Q) ∧ p ∈ (q*p).primeFactors := by
  have hh : (0:ℝ) < q := Nat.cast_pos.mpr hx
  obtain ⟨hp',hl,hr⟩ := (mem_factors (by positivity)).mp hp
  rw [mem_segment hq.le (by positivity),Nat.cast_mul]
  have h1 := (div_lt_iff₀ hh).mp hl
  have h2 := (le_div_iff₀ hh).mp (hr.trans_eq (by ring : 2*(Q/q) = 2*Q/q))
  exact ⟨⟨h1.trans_eq (mul_comm ..),(mul_comm ..).le.trans h2⟩,
    Nat.mem_primeFactors.mpr ⟨hp',dvd_mul_left _ _,(Nat.mul_pos hx hp'.pos).ne'⟩⟩

/-- Charge (q,p) to the prime divisor p of q*p. The total price of all
representations of a given modulus l is at most log l. -/
theorem single_dyad (hq : 0 < Q) (Y : ℝ) (F : ℕ → ℝ) (hf : ∀ l, 0 ≤ F l) :
    (∑ q ∈ upto Y, ∑ p ∈ factors (Q/q), log p * F (q*p)) ≤
      log (2*Q) * ∑ l ∈ segment Q (2*Q), F l := by
  let I := (upto Y).sigma fun q => factors (Q/q)
  let J := (segment Q (2*Q)).sigma Nat.primeFactors
  let g : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1*x.2,x.2⟩
  have hmem : ∀ x ∈ I, g x ∈ J := by
    intro x hx
    obtain ⟨hq',hp⟩ := mem_sigma.mp hx
    exact mem_sigma.mpr (factor_target hq (upto_pos hq') hp)
  have hi : Set.InjOn g ↑I := by
    rintro ⟨q,p⟩ hx ⟨q',p'⟩ hy he
    have hu : p = p' := congrArg (fun x => x.2) he
    subst p'
    have hp := (Nat.mem_primeFactors.mp (mem_sigma.mp (hmem _ hx)).2).1
    have hh : q*p = q'*p := congrArg Sigma.fst he
    exact congrArg (fun z => (⟨z,p⟩ : Σ _ : ℕ, ℕ)) (mul_right_cancel₀ hp.pos.ne' hh)
  have hsub : I.image g ⊆ J := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hmem y hy
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun x => log x.2 * F x.1
  have hh := sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun x hx _ =>
    mul_nonneg (prime_log (Nat.mem_primeFactors.mp (mem_sigma.mp hx).2).1) (hf _))
  rw [sum_image hi] at hh
  rw [sum_sigma']
  refine hh.trans ?_
  dsimp only [J,w]
  rw [← sum_sigma' _ Nat.primeFactors (fun l p => log p * F l),mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [← sum_mul]
  have hp := segment_pos hl
  exact mul_le_mul_of_nonneg_right
    ((log_cost hp (fun p hh' =>
      ⟨(Nat.mem_primeFactors.mp hh').1,(Nat.mem_primeFactors.mp hh').2.1⟩)).trans
        (log_le_log (Nat.cast_pos.mpr hp) ((mem_segment hq.le (by positivity)).mp hl).2)) (hf _)

end Descent

end
end
end Sampling
