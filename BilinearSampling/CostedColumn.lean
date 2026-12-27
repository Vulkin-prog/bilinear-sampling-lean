module

public import BilinearSampling.PackedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading designated positions and a priced tail as one block -/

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

def Evaluates (t : ℤ) (f : Input Q) (ξ : ℝ) (V : ℤ → ℂ) :=
  ∀ n : ℤ, 0 ≤ n+t → avg f (n+t).toNat = phase (ξ*n) * V n

def Ready (N J Q : ℝ) (t : ℤ) (p : Plan) (f : Input Q) (C : ℝ) : Prop :=
  ∃ ξ V, Evaluates t f ξ V ∧ Fits N J Q p V C

theorem Ready.visible (h : ∀ t, Ready N J Q t p f C) (s : Finset ℕ) :
    Visible N J Q p s (avg f) C := by
  obtain ⟨_,_,_,hc⟩ := h 0
  refine ⟨hc.1,fun t I hi hu => ?_⟩
  obtain ⟨ξ,V,he,hv⟩ := h t
  refine (Shows.term ξ hi hv).agree (fun n hn => ?_)
  rw [tile,trim,ite_eq_left hn,he n (mem_domain.mp (hu n hn)).1]

theorem Ready.congr (hh : Ready N J Q t p f C) (he : f = g) (hc : C ≤ D) :
    Ready N J Q t p g D := by
  subst g
  obtain ⟨ξ,V,hv,hf⟩ := hh
  refine ⟨ξ,V,hv,hf.1.trans hc,?_⟩
  cases p with
  | fixed k =>
    obtain ⟨X,hx,⟨x,y,h1,h2,hh⟩,he⟩ := hf.2
    exact ⟨X,hx,⟨x,y,h1,h2,hh.trans hc⟩,he⟩
  | paired =>
    obtain ⟨⟨X,hx,⟨x,y,z,h1,h2,h3,hh⟩,he⟩,hl⟩ := hf.2
    refine ⟨⟨X,hx,⟨x,y,z,h1,h2,h3,hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩,he⟩,?_⟩
    rcases hl with ⟨Y,hy,⟨a,b,ha,hb,hr⟩,hv⟩|⟨Y,hy,⟨hne,a,b,ha,hb,hr⟩,hv⟩
    · exact Or.inl ⟨Y,hy,⟨a,b,ha,hb,hr.trans
        (mul_le_mul_of_nonneg_right hc (by positivity))⟩,hv⟩
    · exact Or.inr ⟨Y,hy,⟨hne,a,b,ha,hb,hr.trans
        (mul_le_mul_of_nonneg_right hc (by positivity))⟩,hv⟩

  | graded R =>
    obtain ⟨hj,hh⟩ := hf.2
    refine ⟨hj,?_⟩
    rcases hh with ⟨X,hx,hb,he⟩|⟨hu,X,hx,hb,he⟩
    · exact Or.inl ⟨X,hx,hb.mono (mul_le_mul_of_nonneg_right hc (by positivity)),he⟩
    · exact Or.inr ⟨hu,X,hx,hb.mono (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)),he⟩

  | three =>
    obtain ⟨hj,⟨X,hx,hX⟩,hl⟩ := hf.2
    refine ⟨hj,⟨X,?_,hX⟩,?_⟩
    · rcases hx with ⟨h1,h2⟩|⟨he,x,y,z,hx,hy,hz,hb⟩
      · exact Or.inl ⟨h1.trans hc,h2⟩
      · exact Or.inr ⟨he,x,y,z,hx,hy,hz,hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩
    · rcases hl with ⟨Y,hy,⟨x,y,h1,h2,hb⟩,ey⟩|⟨he,ht⟩
      · exact Or.inl ⟨Y,hy,⟨x,y,h1,h2,hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩,ey⟩
      · exact Or.inr ⟨he.trans hc,ht⟩

theorem evaluate_sum (he : Displays t f ξ Z) (V : ℤ → ℂ)
    (hv : ∀ n, V n = (Q:ℂ)⁻¹ * ∑ q ∈ segment Q (2*Q), Z n q) :
    Evaluates t f ξ V := by
  intro n hn
  simp only [avg,he n hn,← mul_sum,hv]
  rw [over_moduli Q (Z n)]
  ring

theorem Packed.column (hz : Packed N J Q t k u C) (hf : Slot J t f a F ξ β)
    (hg : Slot J t g b G η γ) :
    ∃ θ Z U, Tail N J Q k U Z ∧ U ≤ C ∧
      Evaluates t (f*(g*u)) θ (rowBlock Q a b F G U Z).value := by
  obtain ⟨θ,Z,U,hZ,hu,he⟩ := hz
  let Z' : Slice := fun n q => amp β q * (amp γ q * Z n q)
  have he' : Displays t (f*(g*u)) (ξ+η+θ) (Shift.factor a F * (Shift.factor b G * Z')) := by
    intro n hn i
    simp only [Pi.mul_apply,hf.repr n hn,hg.repr n hn,he n hn,Z',amp_num,Shift.factor,
      add_mul,phase_add]
    ring
  refine ⟨_,Z',U,unit_tail (unit_tail hZ hg.unit) hf.unit,hu,evaluate_sum he' _ ?_⟩
  intro n
  simp only [rowBlock,Pi.mul_apply,Shift.factor,mul_assoc]

theorem Packed.plain (hz : Packed N J Q t k u C) (h : Scales N J Q)
    (hf : Slot J t f a F ξ β) (hg : Slot J t g b G η γ)
    (hx : Pay N F S) (hy : Uniform N G D) :
    Ready N J Q t (.fixed k) (f*(g*u)) (S*D*C) := by
  obtain ⟨θ,Z,U,hZ,hu,he⟩ := hz.column hf hg
  have hp := mul_nonneg (hx.nonneg h.large) (hy.nonneg h.large)
  exact ⟨θ,_,he,mul_nonneg hp ((hZ.nonneg h).trans hu),
    ⟨_,.some F G hf.slope hg.slope hZ,⟨S,D,hx,hy,mul_le_mul_of_nonneg_left hu hp⟩,rfl⟩⟩

theorem Packed.fixed (hz : Packed N J Q t k u C) (h : Scales N J Q)
    (hf : Piece N J Q S₁ D₁ P₁ f) (hg : Piece N J Q S₂ D₂ P₂ g)
    (hp : 0 < P₁) (hq : 0 < P₂) (hx : D₁ ≤ S) (hx' : P₁ ≤ S)
    (hy : S₂ ≤ D) (hy' : P₂ ≤ D) :
    Ready N J Q t (.fixed k) (f*(g*u)) (S*D*C) := by
  obtain ⟨a,F,ξ,β,hh,_,hx₀⟩ := hf.slot t h.j hp
  obtain ⟨b,G,η,γ,hi,hy₀,_⟩ := hg.slot t h.j hq
  have hx₁ : Pay N F S := by
    cases hx₀ with
    | sup h => exact .sup (fun n hn => (h n hn).trans (max_le hx hx'))
    | two h => exact .two (h.trans (max_le hx hx'))
  exact hz.plain h hh hi hx₁ (fun n hn => (hy₀ n hn).trans (max_le hy hy'))

end Expansion

end
end
end Sampling
