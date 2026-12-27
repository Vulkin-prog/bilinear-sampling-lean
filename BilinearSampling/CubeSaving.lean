module

public import BilinearSampling.ArcComparison
public import BilinearSampling.SimplePrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reciprocal phases on short intervals in arbitrary cyclic groups -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {q a h p m n : ℕ} [NeZero q]

/-- The order k is literal, without an offset. -/
def exponent (k : ℕ) := ((2:ℝ)^k)⁻¹

theorem tau_ge (q : ℕ) [NeZero q] : (1:ℝ) ≤ q.divisors.card := by
  have hh : 0 < q.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne q)⟩
  exact_mod_cast hh

theorem order_le (k : ℕ) : k+4 ≤ 2^(k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k+1+2 = k+2+1 by omega, pow_succ]
    omega

theorem pulse_bound (k a : ℕ) (q : ℕ) [NeZero q] :
    gowersNorm (k+2) (pulse (ZMod.stdAddChar (N := q)) a) ≤
      (q.divisors.card:ℝ) * (saving q a:ℝ)^(-exponent (k+2)) := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)^(k+2) ≠ 0) (by positivity)
  have he : ((saving q a:ℝ)^(-exponent (k+2))) ^ (2^(k+2)) = (saving q a:ℝ)⁻¹ := by
    rw [Real.rpow_neg (by positivity), inv_pow, exponent]
    have hn : (2:ℕ)^(k+2) ≠ 0 := by positivity
    simpa using congrArg Inv.inv (Real.rpow_inv_natCast_pow
      (Nat.cast_nonneg (α := ℝ) (saving q a)) hn)
  rw [gowersNorm_pow, ← norm_gowersMoment, mul_pow, he, ← div_eq_mul_inv]
  exact (composite_bound ZMod.injective_stdAddChar (k+1) a).trans
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (tau_ge q) (order_le k)) (by positivity))

theorem saving_unit (a : (ZMod q)ˣ) (h : ℕ) :
    saving q (h*a.val.val) = saving q h := by
  have he : goodSet q (h*a.val.val) = goodSet q h := by
    ext p
    rw [good_iff,good_iff, SimpleAt,SimpleAt]
    by_cases hp : p.Prime
    · by_cases hd : p ∣ q
      · have ht := (ZMod.val_coe_unit_coprime a).coprime_dvd_right hd
        have hn := hp.coprime_iff_not_dvd.mp ht.symm
        simp [hp.dvd_mul,hn]
      · simp [hd]
    · simp [hp]
  rw [saving,saving,he]

/-- The exact zero extension from an integer interval. -/
def packet (m : ℕ) (u : ℤ) (l : ℕ) (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ) :=
  Arc.patch m u l ξ
    (fun n => pulse ZMod.stdAddChar ((h:ZMod q) * a.val) (n:ZMod q))

theorem interval_bound [NeZero m] (hq : q ≤ m) {l : ℕ} (hl : 2*l ≤ m)
    (u : ℤ) (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    gowersNorm k (packet m u l a h ξ) ≤
      2 * Arc.fee (2*m) * (q.divisors.card:ℝ) *
        (saving q h:ℝ)^(-exponent k) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  have hw := pulse_bound j (h*a.val.val) q
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, saving_unit] at hw
  rw [mul_assoc (2 * _)]
  exact (Arc.periodic_patch hl hq u ξ (pulse ZMod.stdAddChar ((h:ZMod q) * a.val)) j).trans
    (mul_le_mul_of_nonneg_left hw
      (mul_nonneg (by norm_num) (le_trans zero_le_one (Arc.fee_one _))))

end Poles

end
end
end Sampling
