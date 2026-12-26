module

public import BilinearSampling.ConductorLift
public import PrimeVariance.Ramanujan
public import Mathlib.NumberTheory.ArithmeticFunction.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real endpoints and inclusion-exclusion for induced characters -/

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

/-- The arithmetic interval `u < m ≤ v` with nonnegative lower endpoint. -/
def segment (u v : ℝ) : Finset ℕ := Ioc ⌊u⌋₊ ⌊v⌋₊

theorem mem_segment (hu : 0 ≤ u) (hv : 0 ≤ v) :
    m ∈ segment u v ↔ u < m ∧ (m:ℝ) ≤ v := by
  rw [segment, mem_Ioc, Nat.floor_lt hu, Nat.le_floor_iff hv]

theorem segment_mul (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < d) :
    d*m ∈ segment u v ↔ m ∈ segment (u/d) (v/d) := by
  rw [mem_segment hu hv, mem_segment (by positivity) (by positivity),
    Nat.cast_mul, div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_comm]

theorem segment_multiples {A : Type*} [AddCommMonoid A] (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 < d) (f : ℕ → A) :
    ∑ m ∈ segment u v with d ∣ m, f m = ∑ n ∈ segment (u/d) (v/d), f (d*n) := by
  symm
  refine sum_bij (fun n _ => d*n)
    (fun n hh => mem_filter.mpr ⟨(segment_mul hu hv hd).mpr hh,dvd_mul_right _ _⟩)
    (fun _ _ _ _ he => mul_left_cancel₀ hd.ne' he) ?_ (fun _ _ => rfl)
  intro m hm
  obtain ⟨he,n,rfl⟩ := mem_filter.mp hm
  exact ⟨n,(segment_mul hu hv hd).mp he,rfl⟩

omit [NeZero q] in
theorem induced_value (χ : DC q) (m : ℕ) :
    χ m = (if m.Coprime q then (1:ℂ) else 0) * χ.primitiveCharacter m := by
  split_ifs with h
  · have hu := (ZMod.isUnit_iff_coprime m q).mpr h
    rw [one_mul]
    have he := changeLevel_eq_cast_of_dvd χ.primitiveCharacter χ.conductor_dvd_level hu.unit
    simpa only [changeLevel_primitiveCharacter, IsUnit.unit_spec,
      ZMod.cast_natCast χ.conductor_dvd_level] using he
  · rw [zero_mul]
    exact χ.map_nonunit (mt (ZMod.isUnit_iff_coprime m q).mp h)

def character_sum (χ : DC q) (u v : ℝ) : ℂ := ∑ m ∈ segment u v, χ m

theorem expanded (χ : DC q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    character_sum χ u v = ∑ d ∈ q.divisors, (μ d:ℂ) * χ.primitiveCharacter d *
      character_sum χ.primitiveCharacter (u/d) (v/d) := by
  unfold character_sum
  conv_lhs => enter [2,m]; rw [induced_value, ← moebius_coprime (NeZero.ne q), sum_mul]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, segment_multiples hu hv (Nat.pos_of_mem_divisors hd),mul_sum]
  exact sum_congr rfl fun n _ => by rw [Nat.cast_mul,map_mul, mul_assoc]

end
end
end Sampling
