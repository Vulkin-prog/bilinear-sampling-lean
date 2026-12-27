module

public import BilinearSampling.RowProjector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compatibility of the additive projection with the conductor cutoff -/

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

def cellPart (q d : ℕ) (V : ZMod q → ℂ) [NeZero q] (x : ZMod d) :=
  (q:ℂ)⁻¹ * ∑ y : ZMod q, V y * ramanujan d ((x.val:ℤ)-y.val)

theorem proj_components (J : ℝ) (V : ZMod q → ℂ) (x : ZMod q) :
    proj J V x = ∑ d ∈ low q J, cellPart q d V x.cast := by
  simp only [proj,band,cell,mul_sum,cellPart]
  rw [sum_comm]
  refine sum_congr rfl fun d he => ?_
  have hd := (Nat.mem_divisors.mp (low_sub q J he)).1
  let : NeZero d := ⟨Nat.pos_of_mem_divisors (low_sub q J he) |>.ne'⟩
  have hx : (x.val:ZMod d) = ((x.cast : ZMod d).val:ZMod d) := by
    rw [ZMod.natCast_zmod_val,ZMod.cast_eq_val]
  exact sum_congr rfl fun y _ => by rw [translate hx (dvd_refl d)]

theorem high_residual (hl : J ≤ R) (V : ZMod q → ℂ) (a : (ZMod q)ˣ) :
    high R (residual J V) a = high R V a := by
  rw [residual_eq]
  have he : V - proj J V = fun y => V y - ∑ d ∈ low q J, cellPart q d V y.cast :=
    funext fun _ => by rw [Pi.sub_apply,proj_components]
  rw [he]
  exact remove_rows (low q J) id
    (fun _ hd => (Nat.mem_divisors.mp (low_sub q J hd)).1)
    (fun _ hd => (mem_filter.mp hd).2.trans hl) (fun d => cellPart q d V) V a

theorem centered (hl : J ≤ R) (s : Finset ℕ) (A : ℕ → ℂ) :
    Centered R J s A (residual J (row q J s A)) :=
  high_residual hl _

end Spectrum

end
end
end Sampling
