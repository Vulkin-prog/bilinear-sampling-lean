module

public import BilinearSampling.HarmonicFrequency
public import BilinearSampling.InverseWave
public import BilinearSampling.ShortInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the short representatives of each inverse class -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Selection

open Arc Poles

variable {q d i : ℕ} [NeZero q] {M N J Q H σ : ℝ} {s : Finset ℤ}

def sampled (M : ℝ) (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) : ℂ :=
  ∑ m ∈ observed M (2*M) q,
    ∑ n ∈ s with ((n:ℤ):ZMod q) = a.val * (m:ZMod q)⁻¹, B n

def coprimeSum (q : ℕ) (s : Finset ℤ) (B : ℤ → ℂ) : ℂ :=
  ∑ n ∈ s with IsUnit ((n:ℤ):ZMod q), B n

def center (M : ℝ) (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) :=
  sampled M s a B - ((segment M (2*M)).card:ℂ)/q * coprimeSum q s B

omit [NeZero q] in
theorem short_hit (a : (ZMod q)ˣ) (x : ZMod q) (m : ℕ) :
    (m.Coprime q ∧ x = a.val * (m:ZMod q)⁻¹) ↔
      (IsUnit x ∧ (m:ZMod q) = a.val * x⁻¹) := by
  have he (y z : ZMod q) : IsUnit y → z = a.val * y⁻¹ →
      IsUnit z ∧ y = a.val * z⁻¹ := by
    intro hy hyz
    have hu : IsUnit (y⁻¹) := by
      simpa only [← ZMod.inv_coe_unit, IsUnit.unit_spec] using (hy.unit⁻¹).isUnit
    have hz : IsUnit z := hyz.symm ▸ a.isUnit.mul hu
    refine ⟨hz, ?_⟩
    have he : y * z = a.val := by rw [hyz,mul_left_comm,ZMod.mul_inv_of_unit _ hy,mul_one]
    rw [← he,mul_assoc,ZMod.mul_inv_of_unit _ hz,mul_one]
  rw [← ZMod.isUnit_iff_coprime]
  exact ⟨fun h => he _ _ h.1 h.2, fun h => he _ _ h.1 h.2⟩

def start (q : ℕ) (M : ℝ) : ZMod q := ↑(⌊M⌋₊+1)

omit [NeZero q] in
theorem count_dyad (M : ℝ) (x : ZMod q) :
    count (start q M) (segment M (2*M)).card x =
      ∑ m ∈ segment M (2*M), if (m:ZMod q) = x then 1 else 0 := by
  rw [segment,Nat.card_Ioc,show Finset.Ioc ⌊M⌋₊ ⌊2*M⌋₊ =
      Ico (⌊M⌋₊ + 1) (⌊2*M⌋₊ + 1) by ext; simp]
  rw [sum_Ico_eq_sum_range, Nat.add_sub_add_right]
  simp only [count, start, Nat.cast_add]

theorem sampled_count (M : ℝ) (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) :
    sampled M s a B = ∑ n ∈ s, B n *
      if IsUnit (n : ZMod q) then
        count (start q M) (segment M (2*M)).card (a.val * (n:ZMod q)⁻¹) else 0 := by
  simp only [sampled, observed, sum_filter]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter,count_dyad]
  by_cases hn : IsUnit (n:ZMod q)
  · rw [ite_eq_left hn,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [← ite_and, short_hit a (n:ZMod q) m, hn,true_and,mul_ite,mul_one,mul_zero]
  · rw [ite_eq_right hn,mul_zero]
    refine sum_eq_zero fun m _ => ?_
    simp only [← ite_and, short_hit a (n:ZMod q) m,hn,false_and,ite_false]

end Selection

end
end
end Sampling
