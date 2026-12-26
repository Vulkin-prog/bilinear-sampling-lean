module

public import BilinearSampling.IntervalExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact main term and endpoint error for the principal character -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate

variable {q k r : ℕ} [NeZero q] [NeZero k]

open ArithmeticFunction
open scoped Moebius
variable {d n m : ℕ} {u v J M : ℝ}

def density (q : ℕ) : ℝ := q.totient / (q:ℝ)

theorem density_sum (q : ℕ) [NeZero q] (u v : ℝ) :
    (↑(density q * (v-u)):ℂ) =
      ∑ d ∈ q.divisors, (μ d:ℂ) * (↑(v/d - u/d):ℂ) := by
  have he := DFunLike.congr_fun (coe_moebius_mul_coe_id ℂ) q
  simp only [ArithmeticFunction.mul_apply, natCoe_apply, intCoe_apply, totient_apply,
    id_apply] at he
  rw [Nat.sum_divisorsAntidiagonal (fun d j => (μ d:ℂ)*(j:ℂ))] at he
  unfold density
  push_cast
  rw [← he, sum_div, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  field_simp

omit [NeZero q] in
theorem principal_value (m : ℕ) :
    (1 : DC q) m = if m.Coprime q then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply_coe ((ZMod.isUnit_iff_coprime m q).mpr h).unit
  · exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime m q).mp h)

theorem principal_sum (q : ℕ) [NeZero q] (hu : 0 ≤ u) (hv : 0 ≤ v) :
    character_sum (1 : DC q) u v = ∑ d ∈ q.divisors,
      (μ d:ℂ) * ((segment (u/d) (v/d)).card:ℂ) := by
  unfold character_sum
  simp only [principal_value, ← moebius_coprime (NeZero.ne q), sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, segment_multiples hu hv (Nat.pos_of_mem_divisors hd),sum_const,
    nsmul_eq_mul, mul_comm]

theorem segment_card_error (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖((segment u v).card : ℂ) - ↑(v-u)‖ ≤ 1 := by
  rw [segment,Nat.card_Ioc,← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Nat.cast_sub (Nat.floor_mono huv)]
  have ha := Nat.floor_le hu
  have hb := Nat.floor_le (hu.trans huv)
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one v],by linarith [Nat.lt_floor_add_one u]⟩

theorem norm_mobius_le (d : ℕ) : ‖(μ d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem principal_error (q : ℕ) [NeZero q] (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖character_sum (1 : DC q) u v - ↑(density q * (v-u))‖ ≤ (q.divisors.card:ℝ) := by
  rw [principal_sum q hu (hu.trans huv), density_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← mul_one (q.divisors.card:ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mobius_le _)).trans
    (segment_card_error (by positivity) (div_le_div_of_nonneg_right huv (by positivity)))

end
end
end Sampling
