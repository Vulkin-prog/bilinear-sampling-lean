module

public import BilinearSampling.BlockPresentation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full rate rule on two blocks and any number of further shifts -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Shift

open Arc Directions

variable {N J Q M H C R S T : ℝ} {P k t q : ℕ} {n a b : ℤ} {s : Finset ℤ}

variable {f g : ℤ → ℂ} {F V : ZMod P → ℂ}

variable {W : Slice}

variable {A B : Column} [Fact P.Prime] {D E : Track P} {Y Z : ZMod P → ℂ}

inductive PairRate (N : ℝ) (A B : Column) : ℝ → Prop
  | sup {c d : ℝ} (hc : Uniform N A.g c) (hd : Uniform N B.g d) :
      PairRate N A B (c*d)
  | mixed {c d m : ℝ} (hne : A.b ≠ A.a) (hc : Pay N A.g c) (hd : Pay N B.g d)
      (hm : Uniform N B.g m) : PairRate N A B (c*√(d*m))

theorem PairRate.nonneg (hn : 1 ≤ N) (hr : PairRate N A B C) : 0 ≤ C := by
  cases hr with
  | sup h g => exact mul_nonneg (h.nonneg hn) (g.nonneg hn)
  | mixed _ h _ _ => exact mul_nonneg (h.nonneg hn) (Real.sqrt_nonneg _)

def Price (N : ℝ) (A B : Column) (C : ℝ) :=
  ∃ x y z, Pay N A.f x ∧ Pay N B.f y ∧ PairRate N A B z ∧
    x*y*(z*(A.cost*B.cost)) ≤ C

theorem Price.nonneg (h : Scales N J Q) (ha : Admits N J Q k A) (hb : Admits N J Q k B)
    (hc : Price N A B C) : 0 ≤ C := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := hc
  exact le_trans (mul_nonneg (mul_nonneg (hx.nonneg h.large) (hy.nonneg h.large))
    (mul_nonneg (hz.nonneg h.large) (mul_nonneg (ha.nonneg h) (hb.nonneg h)))) he

theorem PairRate.energy_le (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (ha : Admits N J Q k A) (hb : Admits N J Q k B)
    (hv : Vision N A.g V) (hz : Vision N B.g Z) (hr : PairRate N A B C) :
    energy (diff (tilt (A.a:ZMod P) B.a) (pair (A.b:ZMod P) B.b V Z)) ≤ C^4 := by
  obtain ⟨ha',ha''⟩ := ha.slopes h
  have hb' := (hb.slopes h).2
  cases hr with
  | sup hc hd =>
    have hu := pair_uniform (A.b:ZMod P) B.b (hv.sup hc) (hz.sup hd)
    exact (energy_uniform (uniform_square _ hu)).trans_eq (by ring)
  | mixed he hc hd hm =>
    exact coupled_bound (h.slope_nz hp ha''.size ha''.nz) (h.slope_nz hp hb'.size hb'.nz)
      (h.slope_nz hp ha'.size ha'.nz) (h.slope_ne hp ha''.size ha'.size he)
      _ (hv.pay hc) (hz.pay hd) (hz.sup hm) (hd.nonneg h.large)

theorem Price.control (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (ha : Admits N J Q k A) (hb : Admits N J Q k B)
    (hA : Presents N Q k A F V D) (hB : Presents N Q k B Y Z E)
    (hc : Price N A B C) (K : ZMod P → ℂ) :
    ‖corr (fun _ => K) (joint A B F V Y Z D E)‖ ≤ C * gowersNorm (k+3) K := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := hc
  have hn : 0 ≤ x*y*(z*(A.cost*B.cost)) := mul_nonneg
    (mul_nonneg (hx.nonneg h.large) (hy.nonneg h.large))
    (mul_nonneg (hz.nonneg h.large) (mul_nonneg (ha.nonneg h) (hb.nonneg h)))
  obtain ⟨ha',ha''⟩ := ha.slopes h
  obtain ⟨hb',hb''⟩ := hb.slopes h
  have hl := h.slope_nz hp ha'.size ha'.nz
  have hr := h.slope_nz hp hb'.size hb'.nz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (gowersNorm_nonneg (k+2) _))
  exact conclude (by omega) hn
    (twice (pair_fixed hl hr F Y)
      (pair_fixed (h.slope_nz hp ha''.size ha''.nz) (h.slope_nz hp hb''.size hb''.nz) V Z)
      (hA.tail.combine hB.tail) (pair_bound hl hr (hA.left.pay hx) (hB.left.pay hy))
      (hz.energy_le h hp ha hb hA.right hB.right)) K

end Shift

end
end
end Sampling
