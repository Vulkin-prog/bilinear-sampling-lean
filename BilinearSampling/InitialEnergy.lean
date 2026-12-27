module

public import BilinearSampling.PrimeTransfer
public import BilinearSampling.SingleDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic energy on the entire initial segment of the moduli -/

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


def initialEnergy (Y M N D : ℝ) (A : ℕ → ℂ) :=
  ∑ q ∈ upto Y, E M N D A q / q

/-- One high dyad suffices. There is no dyadic decomposition of the initial
segment and no multiplicity bound depending on the exponent gap. -/
theorem descend (hy : 0 ≤ Y) (hq : 0 < Q) (hm : 0 < M) (hn : 0 < N)
    (ht : 1 ≤ T) (ht' : 4*M*N ≤ T)
    (hp : ∀ q ∈ upto Y, Q/q/2 ≤ ∑ p ∈ factors (Q/q), log p)
    (hrow : ∀ q ∈ upto Y, ∀ [NeZero q], ∀ a : (ZMod q)ˣ, ∀ m : ℕ,
      ∑ n ∈ box N, ‖entry N D A a m n‖ ≤ U) :
    initialEnergy Y M N D A ≤
    4 * log (2*Q) * meanError Q M N D A + 8*(Y/Q)*U^2*log T := by
  have hh (q : ℕ) (h : q ∈ upto Y) :
      Q * (E M N D A q / q) ≤
      4 * (∑ p ∈ factors (Q/q), log p * E M N D A (q*p)) + 8*U^2*log T := by
    have := upto_pos h
    have : NeZero q := ⟨this.ne'⟩
    exact (le_of_eq (by ring)).trans (prime_transfer (div_pos hq
      (Nat.cast_pos.mpr (upto_pos h))) (hp q h) hn hm ht ht' (hrow q h))
  have hs := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hs
  have hc : ((upto Y).card:ℝ) ≤ Y := by
    rw [upto,Nat.card_Ioc,Nat.sub_zero]
    exact Nat.floor_le hy
  have hl := log_nonneg ht
  have hb := single_dyad hq Y _ (E_nn hm.le N D A)
  refine le_of_mul_le_mul_left (hs.trans ?_) hq
  rw [mean_eq]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 8*U^2*log T))).trans_eq ?_
  field_simp

theorem sufficient_primes (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {Y Q : ℝ}, 0 < Q → 0 ≤ Y → Y/Q ≤ N^(-ε) →
      ∀ q ∈ upto Y, Q/q/2 ≤ ∑ p ∈ factors (Q/q), log p := by
  obtain ⟨X,hx⟩ := eventually_atTop.mp factor_mass
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop X)] with N hn hb
  intro Y Q hq hy h q hq'
  have hc := (mem_upto hy).mp hq'
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hc.1
  refine hx _ (hb.trans ?_)
  rw [rpow_neg hn.le] at h
  have hh : (q:ℝ)/Q ≤ (N^ε)⁻¹ := (div_le_div_of_nonneg_right hc.2 hq.le).trans h
  rw [← one_div,div_le_div_iff₀ hq (by positivity),one_mul] at hh
  exact (le_div_iff₀ hp).mpr (le_of_eq_of_le (mul_comm ..) hh)

end Descent

end
end
end Sampling
