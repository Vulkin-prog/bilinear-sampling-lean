module

public import BilinearSampling.FullInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact lifting of the normalized rows to a multiple -/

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


variable [NeZero q] [NeZero r]

def lifts (r : ℕ) [NeZero r] (a : (ZMod q)ˣ) :=
  Finset.univ.filter fun b : (ZMod (q*r))ˣ => ZMod.unitsMap (dvd_mul_right q r) b = a

theorem lifts_card (a : (ZMod q)ˣ) : (lifts r a).card ≤ r := by
  let f := fun b : (ZMod (q*r))ˣ => b.val.val / q
  have he (b : (ZMod (q*r))ˣ) (hb : b ∈ lifts r a) :
      a.val.val + q * f b = b.val.val := by
    have hu := (mem_filter.mp hb).2
    rw [← hu,ZMod.unitsMap_val,ZMod.cast_eq_val,ZMod.val_natCast]
    exact Nat.mod_add_div _ _
  refine le_trans ?_ (card_range r).le
  refine card_le_card_of_injOn f (fun b _ => ?_) ?_
  · exact mem_range.mpr <| (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr <|
      (ZMod.val_lt b.val).trans_eq (Nat.mul_comm q r)
  · intro b hb c hc h
    apply Units.ext
    apply ZMod.val_injective
    rw [← he b hb,← he c hc,h]

def entry (N D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m n : ℕ) :=
  A n * scaled D N q a m n

def masked (r : ℕ) (N D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m n : ℕ) :=
  if (m*n).Coprime r then entry N D A a m n else 0

theorem entry_lift (N D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m n : ℕ) :
    masked r N D A a m n = (r:ℂ)⁻¹ * ∑ b ∈ lifts r a, entry N D A b m n := by
  have hp : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [masked,entry,scaled,lifts,← mul_sum,lemma_14_1,Nat.cast_mul]
  split
  · field_simp
  · simp

theorem entry_peak (N D : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m : ℕ) :
    peak s (masked r N D A a m) ≤
      (r:ℝ)⁻¹ * ∑ b ∈ lifts r a, peak s (entry N D A b m) := by
  refine peak_le fun t ht => ?_
  simp only [entry_lift,← mul_sum,norm_mul,norm_inv,Complex.norm_natCast]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun b _ => le_peak ht _)) (by positivity)

theorem entry_square (N D : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m : ℕ) :
    peak s (masked r N D A a m)^2 ≤
      (r:ℝ)⁻¹ * ∑ b ∈ lifts r a, peak s (entry N D A b m)^2 := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  refine (pow_le_pow_left₀ (peak_nn _ _) (entry_peak N D s A a m) 2).trans ?_
  have h := weighted_cs (lifts r a) (fun _ => 1) (fun _ => by norm_num)
    (fun b => peak s (entry N D A b m))
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  have hb := h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show (lifts r a).card ≤ r from lifts_card a)) (by positivity))
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by field_simp)

end Descent

end
end
end Sampling
