module

public import BilinearSampling.ClassEnergy
public import BilinearSampling.RamanujanVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds on the absolute variation of the projection matrix -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectrum

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable [NeZero q] {V W : ZMod q → ℂ}

def strength (q : ℕ) := 2 * (q.divisors.card:ℝ)^2

theorem strength_nn (q : ℕ) : 0 ≤ strength q := by unfold strength; positivity

omit [NeZero q] in
theorem band_variation (hd : D ⊆ q.divisors) (hu : ∀ d ∈ D, (d:ℝ) ≤ M)
    (hm : 0 ≤ M) (hs : Span M s) {f : ℕ → ℕ} (hf : Separates q s f) (n : ℕ) :
    (∑ i ∈ s, ‖cell D (f i) n‖) ≤ strength q * M := by
  refine (sum_le_sum (fun i _ => norm_sum_le D
    (fun d => ramanujan d ((f i:ℤ)-n)))).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ D, (q.divisors.card:ℝ) * (2*M) := by
      refine sum_le_sum fun d he => ?_
      obtain ⟨hl,hh⟩ := Nat.mem_divisors.mp (hd he)
      exact (hf.variation hs hl (hu d he) n).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hh hl))) (by positivity))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hd))
        (by positivity)).trans_eq (by unfold strength;ring)

theorem row_variation (hd : D ⊆ q.divisors) (n : ℕ) :
    (∑ y : ZMod q, ‖cell D n y.val‖) ≤ strength q * q := by
  have hs : Span q (range q) := by
    refine ⟨0,fun m hm => ⟨Nat.zero_le _,?_⟩⟩
    rw [Nat.cast_zero,zero_add]
    exact Nat.cast_le.mpr (mem_range.mp hm).le
  rw [sum_val q (fun y => ‖cell D n y‖)]
  have he : ∀ d ∈ D, (d:ℝ) ≤ q := fun d hx =>
    Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) (Nat.mem_divisors.mp (hd hx)).1)
  exact le_trans (le_of_eq (sum_congr rfl fun _ _ => congrArg norm (flip (denominators hd) _ _)))
    (band_variation hd he (Nat.cast_nonneg _) hs (id_separates q _) n)

theorem band_sup (hd : D ⊆ q.divisors) (hc : 0 ≤ C) (hv : ∀ y, ‖V y‖ ≤ C)
    (x : ZMod q) : ‖band D V x‖ ≤ strength q * C := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  rw [band,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y : ZMod q, C * ‖cell D x.val y.val‖ :=
      sum_le_sum fun y _ => by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hv y) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (row_variation hd _) hc).trans_eq (by ring)

theorem T_sup (hs : Span N s) (hN : 0 ≤ N) (hj : 1 ≤ J) (hq : N ≤ (q:ℝ)*J)
    (hc : 0 ≤ C) (ha : ∀ n ∈ s, ‖A n‖ ≤ C) (y : ZMod q) :
    ‖residual J (row q J s A) y‖ ≤ strength q * (2*C) :=
  band_sup (retained_sub q J) (by positivity) (row_sup hs hN hj hq hc ha) y
end Spectrum

end
end
end Sampling
