module

public import BilinearSampling.TripleCarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pricing three Cauchy steps with the eighth powers of their norms -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Shift

open Arc Directions

variable {N J Q M H C R S T : ℝ} {P k t q : ℕ} {n a b c : ℤ} {s : Finset ℤ}
variable {f g u : ℤ → ℂ} {F V : ZMod P → ℂ}
variable {W : Slice}
variable {A B : Column} {D E : Track P} {Y Z : ZMod P → ℂ}

variable [Fact P.Prime] {U W' : ZMod P → ℂ}
  {d : ℤ} {x y z p L K₀ B₀ : ℝ}


def eighth (x : ℝ) := √(√(√x))

theorem eighth_pow (hx : 0 ≤ x) : eighth x ^ 8 = x := by
  unfold eighth
  rw [show (8:ℕ) = 2*2*2 from rfl, pow_mul,pow_mul,sq_sqrt (sqrt_nonneg _),
    sq_sqrt (sqrt_nonneg _),sq_sqrt hx]

theorem Carrier.control (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (ha : Admits N J Q 1 A) (hb : Admits N J Q 1 B)
    (hA : Carrier N Q A F V c U D M S R)
    (hB : Carrier N Q B Y Z d W' E H T L)
    (hne : (c:ZMod P) ≠ A.a ∧ (c:ZMod P) ≠ A.b)
    (hx : Pay N A.f x) (hy : Pay N B.f y) (hz : PairRate N A B z)
    (K : ZMod P → ℂ) :
    ‖corr (fun _ => K) (joint A B F V Y Z (atom c U * D) (atom d W' * E))‖ ≤
      x*y*(z*(eighth (M^6*S^2*(H^2*T^6))*(R*L))) * gowersNorm 4 K := by
  obtain ⟨ha',ha''⟩ := ha.slopes h
  obtain ⟨hb',hb''⟩ := hb.slopes h
  have hl := h.slope_nz hp ha'.size ha'.nz
  have hr := h.slope_nz hp hb'.size hb'.nz
  have hu := h.slope_nz hp ha''.size ha''.nz
  have hv := h.slope_nz hp hb''.size hb''.nz
  have he := coupled_four hA.slope hB.slope hl hu hne.1 hne.2
    (B.a:ZMod P) B.b hA.sup hB.sup hA.l2 hB.l2
  have he' : (M^6*S^2*(H^2*T^6)) = eighth (M^6*S^2*(H^2*T^6))^8 :=
    (eighth_pow (by positivity)).symm
  have hn := mul_nonneg (mul_nonneg (hx.nonneg h.large) (hy.nonneg h.large))
    (mul_nonneg (hz.nonneg h.large) (mul_nonneg (show 0 ≤ eighth (M^6*S^2*(H^2*T^6))
      from sqrt_nonneg _) (mul_nonneg hA.tail.nonneg hB.tail.nonneg)))
  rw [joint,cross_mul]
  exact conclude (by decide : 0 < 1+3) hn
    (thrice (pair_fixed hl hr F Y) (pair_fixed hu hv V Z)
      (pair_fixed hA.slope hB.slope U W') (hA.tail.combine hB.tail)
      (pair_bound hl hr (hA.data.left.pay hx) (hB.data.left.pay hy))
      (hz.energy_le h hp ha hb hA.data.right hB.data.right) (he.trans_eq he')) K

/-- A companion can either have three genuine shifts, or use just
the first two positions at the stated bound. -/
def Companion (N J Q : ℝ) (B : Column) (C : ℝ) : Prop :=
  (1 ≤ C ∧ Triple N J Q false B) ∨ (Admits N J Q 0 B ∧
    ∃ x y z, Pay N B.f x ∧ Pay N B.g y ∧ Uniform N B.g z ∧ x*√(y*z)*B.cost ≤ C*(J^3*√J))

theorem Companion.admits (h : Scales N J Q) (hc : Companion N J Q B C) :
    Admits N J Q 1 B := by
  rcases hc with ⟨_,ht⟩|⟨ht,_⟩
  · exact ht.admits
  cases ht with
  | none => exact .none
  | some _ _ ha hb ht => exact .some _ _ ha hb (ht.pad h.j)

theorem Companion.carrier (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (hc : Companion N J Q B C) :
    ∃ (Y Z : ZMod P → ℂ) (d : ℤ) (W' : ZMod P → ℂ) (E : Track P) (H T L x y z : ℝ),
      Carrier N Q B Y Z d W' E H T L ∧ Pay N B.f x ∧ Pay N B.g y ∧ Uniform N B.g z ∧
        (x*√(y*z)*L)^8*(H^2*T^6) ≤ C^8*J^29 := by
  have hj := zero_lt_one.trans_le h.j
  rcases hc with ⟨hc,ht⟩|⟨ht,x,y,z,hx,hy,hz,hb⟩
  · obtain ⟨Y,Z,d,W',E,L,hB,hL,_⟩ := ht.carrier h hp
    obtain ⟨hx,hy,hz,_⟩ := ht.sizes
    refine ⟨Y,Z,d,W',E,_,_,_,_,_,_,hB,hx,hy,hz,?_⟩
    rw [sq_sqrt hj.le,one_mul,one_mul,show J^4 = (J^2)^2 by ring,sqrt_sq (sq_nonneg _)]
    have hl := hB.tail.nonneg
    calc
      _ ≤ (J^2*C)^8*(J*(J^2)^6) := by have := hL.trans hc; gcongr
      _ = _ := by ring
  · obtain ⟨Y,Z,E,hB⟩ := short_carrier h hp ht
    refine ⟨Y,Z,1,1,E,1,1,_,_,_,_,hB,hx,hy,hz,?_⟩
    have hu := mul_nonneg (mul_nonneg (hx.nonneg h.large) (sqrt_nonneg (y*z))) (ht.nonneg h)
    rw [one_pow,one_pow,mul_one,mul_one]
    refine (pow_le_pow_left₀ hu hb 8).trans ?_
    rw [mul_pow,mul_pow,show (√J)^8 = J^4 by rw [show (8:ℕ) = 2*4 from rfl,pow_mul,sq_sqrt hj.le]]
    rw [← pow_mul,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.j (by decide)) (by positivity)

end Shift

namespace Shift

open Arc Directions

variable {N J Q M H C R S T : ℝ} {P k t q : ℕ} {n a b c : ℤ} {s : Finset ℤ}
variable {f g u : ℤ → ℂ} {F V : ZMod P → ℂ}
variable {W : Slice}
variable {A B : Column} {D E : Track P} {Y Z : ZMod P → ℂ}

variable [Fact P.Prime] {U W' : ZMod P → ℂ}
  {d : ℤ} {x y z p L K₀ B₀ : ℝ}


theorem price_from_eighth (hj : 0 < J) (hc : 1 ≤ C) (hp : 0 ≤ p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hh : (x*√(y*z)*L)^8*(H^2*T^6) ≤ p^8*J^29) :
    1*x*(1*√(y*z)*(eighth ((√J)^6*(J^2)^2*(H^2*T^6))*(R*L))) ≤ C*p*(J^4*√J) := by
  have hc' := zero_lt_one.trans_le hc
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  have he : (√J)^6 = J^3 := by rw [show (6:ℕ) = 2*3 from rfl, pow_mul,sq_sqrt hj.le]
  have he' : (√J)^8 = J^4 := by rw [show (8:ℕ) = 2*4 from rfl,pow_mul,sq_sqrt hj.le]
  rw [he,show (1*x*(1*√(y*z)*(eighth (J^3*(J^2)^2*(H^2*T^6))*(R*L)))) =
      (x*√(y*z)*L)*R*eighth (J^3*(J^2)^2*(H^2*T^6)) by ring,
    mul_pow,eighth_pow (by positivity),mul_pow _ R,mul_pow (C*p),mul_pow (J^4),he']
  calc
    _ = R^8 * J^7 * ((x*√(y*z)*L)^8*(H^2*T^6)) := by ring
    _ ≤ C^8 * J^7 * (p^8*J^29) := by have := hr'.trans hc; gcongr
    _ = _ := by ring

theorem Triple.rated (h : Scales N J Q) (ha : Triple N J Q true A)
    (hb : Companion N J Q B p) (hc : 1 ≤ C) (hp' : 0 ≤ p) :
    Rated N Q 1 A B (C*p*(J^4*√J)) := by
  have hj := zero_lt_one.trans_le h.j
  have hc' := zero_lt_one.trans_le hc
  refine ⟨by positivity,fun P _ hp => ?_⟩
  obtain ⟨F,V,c,U,D,R,hA,hR,hs⟩ := ha.carrier h hp
  obtain ⟨Y,Z,d,W',E,H,T,L,x,y,z,hB,hx,hy,hz,hv⟩ := hb.carrier h hp
  obtain ⟨hf,hg,_,hne⟩ := ha.sizes
  refine ⟨_,_,_,_,_,_,hA.data,hB.data,fun K => ?_⟩
  have h₀ := hA.control h hp ha.admits (hb.admits h) hB (hs rfl) hf hx
    (.mixed (hne rfl) hg hy hz) K
  exact h₀.trans (mul_le_mul_of_nonneg_right
    (price_from_eighth hj hc hp' hA.tail.nonneg hR hv) (gowersNorm_nonneg 3 K))

end Shift

end
end
end Sampling
