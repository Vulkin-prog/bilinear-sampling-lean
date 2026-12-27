module

public import BilinearSampling.ThreeShort
public import BilinearSampling.ThreeCollisions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complete three-position comparison, with every phase included -/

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


theorem projected_probe (h : Scales N J Q)
    (ha : Slope J a) (hb : Slope J b)
    (hf : Moving N F (J^4) 1) (hg : Moving N G (J^4) 1)
    (hw : ∀ i, ‖γ i‖ ≤ J*√J) (ξ : ℝ) (hβ : ∀ i, ‖β i‖ ≤ 1) (t : ℤ) :
    Ready N J Q t .three
      (shift Q a F * (shift Q b G * (tone ξ γ * liftWeight β))) 1 := by
  have hj := zero_lt_one.trans_le h.j
  have he := (Packed.weight N J t hβ).phase (by positivity) hw ξ
  rw [mul_one] at he
  obtain ⟨θ,Z,C,hZ,hC,hv⟩ := he.column (shift_slot t ha F) (shift_slot t hb G)
  have ht := Admits.some (slide t F) (slide t G) ha hb hZ
  refine ⟨θ,_,hv,zero_le_one,hj.le,⟨_,Or.inr ⟨ht,1,1,J^4,.two (hf.two t),
    .two (hg.two t),hg.uniform t,?_⟩,rfl⟩,Or.inl ⟨_,ht,
    ⟨1,J^4,.two (hf.two t),hg.uniform t,?_⟩,rfl⟩⟩
  · have hh : √(1*J^4) = J^2 := by rw [one_mul,show J^4 = (J^2)^2 by ring,sqrt_sq (sq_nonneg _)]
    change 1*√(1*J^4)*C ≤ 1*(J^3*√J)
    rw [hh]
    exact (mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 1*J^2)).trans_eq (by ring)
  · change 1*J^4*C ≤ 1*J^6
    have hs : √J ≤ J := sqrt_le_iff.mpr ⟨hj.le,le_self_pow₀ h.j (by decide)⟩
    exact (mul_le_mul_of_nonneg_left (hC.trans (mul_le_mul_of_nonneg_left hs hj.le))
      (by positivity : 0 ≤ 1*J^4)).trans_eq (by ring)

theorem projected_minimum (h : Scales N J Q)
    (hx : Piece N J Q (J^4) 1 J x) (hw : ∀ i, ‖γ i‖ ≤ J) (ξ : ℝ)
    (hv : Piece N J Q (J^2) (√J) (J*√J) v) (hβ : ∀ i, ‖β i‖ ≤ 1) (t : ℤ) :
    Ready N J Q t .three (x*(tone ξ γ*(v*liftWeight β))) 1 := by
  have hj := zero_lt_one.trans_le h.j
  have h₀ := (Packed.weight N J t hβ).phase hj.le hw ξ
  rw [mul_left_comm (tone ξ γ) v]
  cases hx with
  | @move a F ha hf =>
    obtain ⟨b,G,η,δ,hs,hu,_⟩ := hv.slot t h.j (by positivity)
    have h1 : √J ≤ J := sqrt_le_iff.mpr ⟨hj.le,le_self_pow₀ h.j (by decide)⟩
    have h2 : J*√J ≤ J^2 := (mul_le_mul_of_nonneg_left h1 hj.le).trans_eq (sq J).symm
    refine (h₀.plain h (shift_slot t ha F) hs (.two (hf.two t))
      (fun n hn => (hu n hn).trans (max_le le_rfl h2))).small h ?_
    exact le_trans (le_of_eq (by ring : 1*J^2*(J*1) = J^3))
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr h.j))
  | @wave η δ hδ =>
    rw [mul_left_comm (tone η δ) v]
    refine (h₀.fixed h hv (Piece.wave (ξ := η) (S := J) (D := 1) hδ)
      (by positivity) hj (le_mul_of_one_le_left (sqrt_nonneg _) h.j) le_rfl le_rfl le_rfl).small h ?_
    exact le_of_eq (by ring)

theorem three_terms (h : Scales N J Q)
    (hf : Piece N J Q (J^4) 1 J f) (hg : Piece N J Q (J^4) 1 J g)
    (hv : Piece N J Q (J^2) (√J) (J*√J) v) (hβ : ∀ i, ‖β i‖ ≤ 1) (t : ℤ) :
    Ready N J Q t .three (f*(g*(v*liftWeight β))) 1 := by
  cases hf with
  | @wave ξ γ hw =>
    rw [mul_left_comm (tone ξ γ) g]
    exact projected_minimum h hg hw ξ hv hβ t
  | move ha hf =>
    cases hg with
    | wave hw => exact projected_minimum h (.move ha hf) hw _ hv hβ t
    | move hb hg =>
      cases hv with
      | wave hw => exact projected_probe h ha hb hf hg hw _ hβ t
      | move hc hu => exact wholly_moving h ha hb hc hf hg hu hβ t

theorem three_product (h : Scales N J Q)
    (hf : Bundle N J Q s (J^4) 1 J f C) (hv : Bundle N J Q s (J^2) (√J) (J*√J) v D)
    (hβ : ∀ i, ‖β i‖ ≤ 1) :
    Visible N J Q .three s (avg (f*(dual f*(v*liftWeight β)))) (C*(C*(D*1))) :=
  hf.triple hf.conjugate hv (liftWeight β) zero_le_one fun _ _ _ hx hy hz =>
    Ready.visible (three_terms h hx hy hz hβ) s

end Expansion

end
end
end Sampling
