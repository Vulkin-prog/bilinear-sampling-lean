module

public import BilinearSampling.MultiplyBundles
public import BilinearSampling.Reprice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two copies of the minimizer in the mixed comparison -/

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

variable {p : Plan}

variable {x y z c i : ℤ}

variable {S₁ S₂ S₃ D₁ D₂ D₃ P₁ P₂ P₃ : ℝ}

variable {f g r u v w : Input Q}

variable {ξ η : ℝ} {β γ : Moduli Q → ℂ} {Z : Slice}

variable {U : ℝ} {β₀ : Moduli Q → ℂ}

theorem merged_value (Q : ℝ) (a c : ℤ) (F G V : ℤ → ℂ) (C R : ℝ) (Z : Slice) :
    (rowBlock Q a c (F*G) V R Z).value =
    (rowBlock Q a a F G C (Shift.factor c V * Z)).value := by
  funext n
  simp only [rowBlock,Pi.mul_apply,Shift.factor,mul_assoc]

theorem coincident (ha : Slope J a)
    (hf : Uniform N F (J^4)) (hg : Uniform N G (J^4))
    (hz : Tail N J Q 1 C Z) (hc : C ≤ J^2) :
    Represents N J Q 0 (SimpleCost N) (rowBlock Q a a F G C Z).value (1*J^10) := by
  cases hz with
  | @more k c V tail B D hs hv ht =>
    refine ⟨_,.some (F*G) V ha hs ht,
      ⟨J^4*J^4,B,.sup (uniform_product hf hg),hv,?_⟩,merged_value ..⟩
    change J^4*J^4*B*D ≤ 1*J^10
    rw [mul_assoc (J^4*J^4)]
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ J^4*J^4)).trans_eq (by ring)

theorem shifted_pair (ha : Slope J a) (hb : Slope J b)
    (hf : Uniform N F (J^4)) (hg : Uniform N G (J^4))
    (hf' : Pay N F 1) (hg' : Pay N G 1) (hz : Tail N J Q 1 C Z) (hc : C ≤ J^2) :
    Fits N J Q .paired (rowBlock Q a b F G C Z).value 1 := by
  have ht := Admits.some F G ha hb hz
  refine ⟨zero_le_one,⟨_,ht,⟨1,1,J^4,hf',hg',hg,?_⟩,rfl⟩,?_⟩
  · have hh : √(1*J^4) = J^2 := by rw [one_mul,show J^4 = (J^2)^2 by ring,sqrt_sq (sq_nonneg _)]
    change 1*√(1*J^4)*C ≤ 1*J^4
    rw [hh]
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1*J^2)).trans_eq (by ring)
  · by_cases he : b = a
    · subst b
      exact Or.inl (coincident ha hf hg hz hc)
    · exact Or.inr ⟨_,ht,⟨he,1,1,hf',hg',by simpa [rowBlock]⟩,rfl⟩

theorem two_shifts (h : Scales N J Q)
    (ha : Slope J a) (hb : Slope J b)
    (hf : Moving N F (J^4) 1) (hg : Moving N G (J^4) 1)
    (hz : Piece N J Q (J^2) J (J^2) r) (hu : Packed N J Q t 0 u 1) :
    Ready N J Q t .paired (shift Q a F * (shift Q b G * (r*u))) 1 := by
  have hj := zero_lt_one.trans_le h.j
  have he := hu.piece h hz (by positivity) le_rfl le_rfl
  rw [mul_one] at he
  obtain ⟨θ,Z,U,hZ,hh,hh'⟩ := he.column (shift_slot t ha F) (shift_slot t hb G)
  exact ⟨θ,_,hh',shifted_pair ha hb (hf.uniform t) (hg.uniform t) (.two (hf.two t))
    (.two (hg.two t)) hZ hh⟩

end Expansion

namespace Expansion

open Shift GridRows

variable {N J Q C D : ℝ} {β γ : Moduli Q → ℂ} {s : Finset ℕ}
    {f g r u : Input Q} {ξ : ℝ} {t : ℤ}

theorem one_wave (h : Scales N J Q)
    (hf : Piece N J Q (J^4) 1 J f) (hg : ∀ i, ‖γ i‖ ≤ J)
    (hz : Piece N J Q (J^2) J (J^2) r) (hu : Packed N J Q t 0 u 1) :
    Ready N J Q t .paired (f*(tone ξ γ*(r*u))) 1 := by
  have hj := zero_lt_one.trans_le h.j
  obtain ⟨η,V,hv,hv'⟩ := (hu.phase hj.le hg ξ).fixed h hf hz hj (pow_pos hj 2)
    h.j le_rfl le_rfl le_rfl
  have ht := hv'.promote h
  rw [show (J*J^2*(J*1))/J^4 = 1 by field_simp] at ht
  rw [mul_left_comm (tone ξ γ) r]
  exact ⟨η,V,hv,ht⟩

theorem paired_piece (h : Scales N J Q)
    (hf : Piece N J Q (J^4) 1 J f) (hg : Piece N J Q (J^4) 1 J g)
    (hz : Piece N J Q (J^2) J (J^2) r) (hu : Packed N J Q t 0 u 1) :
    Ready N J Q t .paired (f*(g*(r*u))) 1 := by
  cases hf with
  | @wave ξ b hb =>
    rw [mul_left_comm (tone ξ b) g]
    exact one_wave h hg hb hz hu
  | move ha hf =>
    cases hg with
    | move hb hg => exact two_shifts h ha hb hf hg hz hu
    | wave hb => exact one_wave h (.move ha hf) hb hz hu

theorem paired_product (h : Scales N J Q)
    (hf : Bundle N J Q s (J^4) 1 J f C) (hr : Bundle N J Q s (J^2) J (J^2) r D)
    (hβ : ∀ i, ‖β i‖ ≤ 1) :
    Visible N J Q .paired s (avg (f*(dual f*(r*liftWeight β)))) (C*(C*(D*1))) :=
  hf.triple hf.conjugate hr (liftWeight β) zero_le_one fun _ _ _ hx hy hz =>
    Ready.visible (fun t => paired_piece h hx hy hz (Packed.weight N J t hβ)) s

end Expansion

end
end
end Sampling
