module

public import BilinearSampling.ArrayLemma
public import BilinearSampling.ShiftComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading an array on several consecutive periods -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Repeated

open Shift GridRows Spectrum Arc Poles Selection

variable {N J Q M R C : ℝ} {d q k n l : ℕ} [NeZero q] {D s : Finset ℕ}
  {A : ℕ → ℂ} {I U : Finset ℤ} {V : ZMod q → ℂ}

def periods (q l : ℕ) := Ioc (0:ℤ) ((q*l:ℕ):ℤ)

omit [NeZero q] in
theorem periods_window (h : Scales N J Q) (hq : (q:ℝ) ≤ 2*Q) :
    Window N (periods q ⌊J⌋₊) := by
  constructor
  · intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    have hh : (x:ℝ) ≤ (q:ℝ) * ⌊J⌋₊ := by exact_mod_cast hu
    rw [abs_of_pos (by exact_mod_cast hl : (0:ℝ) < x)]
    have hj := zero_le_one.trans h.j
    exact hh.trans ((mul_le_mul hq (Nat.floor_le hj) (by positivity)
      (by linarith [h.q])).trans_eq (by rw [← h.eq];ring))
  · intro x hx y hy z h1 h2
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1.trans_le h1,h2.trans (mem_Ioc.mp hy).2⟩

theorem copies {α : Type*} [AddCommMonoid α] (l : ℕ) (f : ZMod q → α) :
    (∑ z ∈ periods q l, f z) = l • ∑ y, f y := by
  have he : periods q l = (range (q*l)).image (fun n : ℕ => (n:ℤ)+1) := by
    ext x
    rw [periods,mem_Ioc,mem_image]
    simp only [mem_range]
    exact ⟨fun h => ⟨(x-1).toNat, by omega,by omega⟩,fun ⟨i,hi,hh⟩ => by omega⟩
  rw [he,sum_image (by intro i _ j _ h;exact Int.ofNat_injective (add_right_cancel h))]
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_one]
  clear he
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,sum_range_add,ih,succ_nsmul]
    congr 1
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
    rw [← sum_val q (fun n => f ((n:ZMod q)+1))]
    simpa using Fintype.sum_equiv (Equiv.addRight (1:ZMod q))
      (fun y => f (y+1)) f (by intro y;rfl)

def energy (V : ZMod q → ℂ) (z : ℤ) := ((‖V z‖^2:ℝ):ℂ)

theorem class_energy (V : ZMod q → ℂ) (l : ℕ) (x : ZMod q) :
    (∑ n ∈ periods q l with ((n:ℤ):ZMod q) = x, energy V n) = l * (‖V x‖^2:ℝ) := by
  rw [sum_filter]
  simpa only [energy,sum_ite_eq',mem_univ,ite_true,nsmul_eq_mul] using
    copies l (fun y => if y = x then ((‖V y‖^2:ℝ):ℂ) else 0)

theorem unit_energy (V : ZMod q → ℂ) (l : ℕ) :
    coprimeSum q (periods q l) (energy V) =
      l * ((∑ y : ZMod q with IsUnit y, ‖V y‖^2 : ℝ):ℂ) := by
  have he := copies l (fun y : ZMod q => if IsUnit y then ((‖V y‖^2:ℝ):ℂ) else 0)
  rw [← sum_filter,← sum_filter,nsmul_eq_mul] at he
  rw [coprimeSum,Complex.ofReal_sum]
  refine Eq.trans ?_ he
  unfold energy
  congr 1
  ext i
  simp only [mem_filter]

end Repeated

end
end
end Sampling
