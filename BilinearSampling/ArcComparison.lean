module

public import BilinearSampling.ArcSupport
public import BilinearSampling.CubeLinear
public import BilinearSampling.CubeFunctor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring a periodic Gowers estimate to any sufficiently large ambient group -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Arc

variable {q l d h m : ℕ} [NeZero q] {u : ℤ}

open PrimeVariance

/-- An interval in the integers, embedded and extended by zero. -/
def patch (m : ℕ) (u : ℤ) (l : ℕ) (ξ : ℝ) (V : ℤ → ℂ) :=
  imageExtension (embed m) (block u l) (fun n => phase (ξ*n) * V n)

theorem moment_patch [NeZero m] (hl : 2*l ≤ m) (u : ℤ) (ξ : ℝ) (V : ℤ → ℂ) (k : ℕ) :
    gowersNorm (k+2) (patch m u l ξ V) ^ (2^(k+2)) =
      (supportedCubeSum (k+2) (block u l : Set ℤ) (fun _ => V)).re / (m:ℝ)^(k+3) := by
  rw [gowersNorm_pow, patch, gowersMoment_imageExtension_re (reflects hl u),
    Poles.twist_support, ZMod.card]

theorem compare [NeZero m] [NeZero d] (hl : 2*l ≤ m) (hld : 2*l ≤ d)
    (hd : d ≤ 2*m) (u : ℤ) (ξ : ℝ) (V : ℤ → ℂ) (k : ℕ) :
    gowersNorm (k+2) (patch m u l ξ V) ≤ 2 * gowersNorm (k+2) (patch d u l 0 V) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  have he : gowersNorm (k+2) (patch m u l ξ V) ^ (2^(k+2)) =
      ((d:ℝ)/m)^(k+3) * gowersNorm (k+2) (patch d u l 0 V) ^ (2^(k+2)) := by
    rw [moment_patch hl, moment_patch hld, div_pow]
    field_simp
  have hn := gowersNorm_nonneg (k+1) (patch d u l 0 V)
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)^(k+2) ≠ 0) (by positivity)
  rw [he, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hn _)
  have hr : (d:ℝ)/m ≤ 2 := (div_le_iff₀ hm).mpr (by exact_mod_cast hd)
  exact (pow_le_pow_left₀ (by positivity) hr _).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self (n := k+2)))

theorem periodic [NeZero d] (hq : q ∣ d) (hl : 2*l ≤ d)
    (u : ℤ) (V : ZMod q → ℂ) (k : ℕ) :
    gowersNorm (k+2) (patch d u l 0 (fun n => V n)) ≤ fee d * gowersNorm (k+2) V := by
  let W := fun x : ZMod d => V (ZMod.castHom hq (ZMod q) x)
  have he : patch d u l 0 (fun n => V n) = fun x => count (↑u) l x * W x := by
    rw [← lift_eq hl u W, patch]
    simp [W, ZMod.cast_intCast hq]
  have hw : gowersNorm (k+2) W = gowersNorm (k+2) V := by
    unfold gowersNorm
    exact congrArg (fun z : ℂ => z.re ^ (((2^(k+2):ℕ):ℝ)⁻¹))
      (moment_quotient (ZMod.castHom hq (ZMod q)).toAddMonoidHom (ZMod.castHom_surjective hq)
        (k+2) V)
  rw [he, ← hw]
  exact cut_norm k _ (by omega) _

theorem fee_mono {b : ℕ} (h : q ≤ b) : fee q ≤ fee b := by
  have := NeZero.pos q
  unfold fee
  gcongr

theorem fee_one (q : ℕ) [NeZero q] : 1 ≤ fee q := by
  have := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q)
  unfold fee
  linarith

theorem periodic_patch [NeZero m] (hl : 2*l ≤ m) (hq : q ≤ m) (u : ℤ) (ξ : ℝ)
    (V : ZMod q → ℂ) (k : ℕ) :
    gowersNorm (k+2) (patch m u l ξ (fun n => V n)) ≤
      2 * fee (2*m) * gowersNorm (k+2) V := by
  let r := q * (m / q + 1)
  have hr : m < r := Nat.lt_mul_div_succ m (NeZero.pos _)
  have hm : r ≤ 2*m := by
    unfold r
    rw [mul_add,mul_one]
    have := Nat.mul_div_le m q
    omega
  have : NeZero r := ⟨by omega⟩
  refine (compare hl (hl.trans hr.le) hm u ξ _ k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((periodic (dvd_mul_right q _) (hl.trans hr.le) u V k).trans
    (mul_le_mul_of_nonneg_right (fee_mono hm) (gowersNorm_nonneg _ _))) (by norm_num)

end Arc

end
end
end Sampling
