module

public import BilinearSampling.Reprice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Using fewer positions when a factor is projected -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Expansion

open Shift GridRows Repeated Spectrum
open Arc (Window)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G V W : ℤ → ℂ} {I U E : Finset ℤ} {s : Finset ℕ} {A B : ℕ → ℂ}
  {X Y : Column} {α : Type*}

variable {f g x y z u v w : Input Q}
variable {ξ η : ℝ} {β γ : Moduli Q → ℂ} {Z : Slice}

variable {c : ℤ}


theorem Fits.small (h : Scales N J Q) (hf : Fits N J Q (.fixed 0) F C)
    (hd : 0 ≤ D) (hh : C ≤ D * (J^3*√J)) : Fits N J Q .three F D := by
  have hj := zero_lt_one.trans_le h.j
  obtain ⟨X,hx,hc,he⟩ := hf.2
  refine ⟨hd,hj.le,⟨X,Or.inr ⟨hx,?_⟩,he⟩,Or.inl ⟨X,hx,?_,he⟩⟩
  · obtain ⟨x,y,z,hf,hg,hz,hl⟩ := second_of_simple h hc
    exact ⟨x,y,z,hf,hg,hz,hl.trans hh⟩
  obtain ⟨x,y,hf,hg,hl⟩ := hc
  refine ⟨x,y,hf,hg,hl.trans (hh.trans (mul_le_mul_of_nonneg_left ?_ hd))⟩
  have hs : √J ≤ J := sqrt_le_iff.mpr ⟨hj.le,le_self_pow₀ h.j (by decide)⟩
  exact (mul_le_mul_of_nonneg_left (hs.trans (le_self_pow₀ h.j (by decide : 3 ≠ 0)))
    (pow_nonneg hj.le 3)).trans_eq (by ring)

theorem Ready.small (h : Scales N J Q) (hf : Ready N J Q t (.fixed 0) f C)
    (hh : C ≤ J^3*√J) : Ready N J Q t .three f 1 := by
  obtain ⟨ξ,V,hv,hf⟩ := hf
  exact ⟨ξ,V,hv,hf.small h zero_le_one (by rwa [one_mul])⟩

theorem Fits.to_three (h : Scales N J Q) (hf : Fits N J Q (.fixed 0) F C) :
    Fits N J Q .three F (C/J^3) := by
  have hj := zero_lt_one.trans_le h.j
  refine hf.small h (div_nonneg hf.1 (by positivity)) ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact le_mul_of_one_le_right hf.1 (Real.one_le_sqrt.mpr h.j)

theorem Shows.to_three (h : Scales N J Q) (hf : Shows N J Q (.fixed 0) I F C) :
    Shows N J Q .three I F (C/J^3) := by
  induction hf with
  | empty => rw [zero_div]; exact .empty
  | term ξ hu he => exact .term ξ hu (he.to_three h)
  | add _ _ h1 h2 => rw [add_div]; exact h1.add h2
  | scale c _ ih => rw [mul_div_assoc]; exact ih.scale c
  | extend _ he hl ih =>
    have := zero_lt_one.trans_le h.j
    exact ih.extend he (div_le_div_of_nonneg_right hl (by positivity))

theorem Visible.to_three (h : Scales N J Q) (ha : Visible N J Q (.fixed 0) s A C) :
    Visible N J Q .three s A (C/J^3) := by
  have := zero_lt_one.trans_le h.j
  exact ⟨div_nonneg ha.1 (by positivity),fun t I hi hu => (ha.2 t I hi hu).to_three h⟩

theorem Visible.three_array (ha : Visible N J Q .three s A C)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (i : Moduli Q) :
    Shows N J Q .three (periods (num i) ⌊J⌋₊) (fun z : ℤ => T Q J s A i z)
      (11*C + 6*J*√(power N s A)/J^3) := by
  have hw := periods_window h.toScales (num_range h.qp.le i).2
  have hn : ∀ n ∈ periods (num i) ⌊J⌋₊, 0 ≤ n := fun _ he => (mem_Ioc.mp he).1.le
  exact ((ha.row h hs hi hw i).sub ((projected_cost h hs hw hn i (.fixed 0) A).to_three
    h.toScales)).agree (fun _ _ => (T_apply ..).symm)

theorem Visible.three_expands (ha : Visible N J Q .three s A C)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s)
    (hu : 11*C + 6*J*√(power N s A)/J^3 ≤ R) :
    Expands N J Q Plan.three.orders (T Q J s A) (Plan.three.bill J (R^2)) :=
  square_array h.toScales (fun i => (ha.three_array h hs hi i).weaken hu)

end Expansion

end
end
end Sampling
