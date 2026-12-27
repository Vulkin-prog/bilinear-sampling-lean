module

public import BilinearSampling.PrimeMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the principal discrepancy to the counting functions of Theorem 1.1 -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace PrimeApplication

open Descent Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {m r p : ℕ} {Y₀ T : ℝ}

variable {β θ ρ σ j j₀ u₀ v₀ : ℝ}

variable {d₀ : ℕ} {B₀ : ℝ}


variable [NeZero q]

theorem principal_only (q : ℕ) [NeZero q] : shortList q 1 = {1} := by
  ext χ
  simp only [shortList,mem_filter,mem_univ,true_and,mem_singleton,eq_one_iff_conductor_eq_one]
  have hp := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos _)
  have he : (χ.conductor:ℝ) ≤ 1 ↔ χ.conductor ≤ 1 := by simp
  rw [he]
  omega

theorem delta_one (a : (ZMod q)ˣ) (hu : n.Coprime q) :
    delta 1 a n = (if a.val = (n:ZMod q) then 1 else 0) - (q.totient:ℂ)⁻¹ := by
  have hn := (ZMod.isUnit_iff_coprime _ _).mpr hu
  have he := principal_only q
  rw [shortList] at he
  rw [delta,he,sum_singleton,MulChar.one_apply hn,MulChar.one_apply a.isUnit,
    map_one,mul_one,mul_one]

theorem long_coprime (hn : 0 ≤ N) (hq : (q:ℝ) ≤ N)
    (ht : t ⊆ box N) (hp : p ∈ primes t) : p.Coprime q := by
  obtain ⟨hp',hp⟩ := mem_filter.mp hp
  have hh := hq.trans_lt ((FreeNumerator.mem_box hn).mp (ht hp')).1
  exact hp.coprime_iff_not_dvd.mpr fun hd =>
    hh.not_ge (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) hd))

def piClass (t : Finset ℕ) (y : ZMod q) := ((primes t).filter fun n : ℕ => (n:ZMod q) = y).card

def deviation (a : (ZMod q)ˣ) (m : ℕ) (t : Finset ℕ) :=
  |(piClass t (a.val * (m:ZMod q)⁻¹):ℝ) - (primes t).card / (q.totient:ℝ)|

omit [NeZero q] in
theorem product_class (hm : m.Coprime q) (a : (ZMod q)ˣ) (n : ℕ) :
    a.val = ((m*n:ℕ):ZMod q) ↔ (n:ZMod q) = a.val * (m:ZMod q)⁻¹ := by
  have hu := (ZMod.isUnit_iff_coprime m q).mpr hm
  rw [← hu.mul_left_inj (b := (n:ZMod q)),mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one,
    Nat.cast_mul,mul_comm (m:ZMod q),eq_comm]

theorem exact_count (hn : 0 ≤ N) (hq : (q:ℝ) ≤ N) (a : (ZMod q)ˣ)
    (hm : m.Coprime q) (ht : t ⊆ box N) :
    ‖∑ n ∈ t, prime n * delta 1 a (m*n)‖ = deviation a m t := by
  rw [prime_sum]
  have hh (n : ℕ) (h : n ∈ primes t) : delta 1 a (m*n) =
      (if (n:ZMod q) = a.val * (m:ZMod q)⁻¹ then 1 else 0) - (q.totient:ℂ)⁻¹ := by
    rw [delta_one a (hm.mul_left (long_coprime hn hq ht h))]
    simp only [product_class hm]
  rw [sum_congr rfl hh,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  unfold deviation piClass
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rfl

end PrimeApplication

end
end
end Sampling
