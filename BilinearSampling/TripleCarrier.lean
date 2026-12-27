module

public import BilinearSampling.ActualPrice
public import BilinearSampling.FourArguments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Representatives for the three translated factors -/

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


variable [Fact P.Prime] {U : ZMod P → ℂ}

/-- All three positions move. Only the first block requires pairwise
distinct slopes. The third factor is paid at its actual second moment. -/
inductive Triple (N J Q : ℝ) (left : Bool) : Column → Prop
  | make {a b c : ℤ} {f g u : ℤ → ℂ} {W : Slice} {C : ℝ}
      (ha : Slope J a) (hb : Slope J b) (hc : Slope J c)
      (hs : left = true → b ≠ a ∧ c ≠ a ∧ c ≠ b)
      (hf : ltwo N f ≤ 1) (hg : ltwo N g ≤ 1) (hg' : Uniform N g (J^4))
      (hu : ltwo N u ≤ √J) (hu' : Uniform N u (J^2))
      (hw : Tail N J Q 0 C W) (hw' : C ≤ 1) :
      Triple N J Q left (rowBlock Q a b f g (J^2*C) (factor c u*W))

variable {o : Bool}

theorem Triple.admits (ht : Triple N J Q o A) : Admits N J Q 1 A := by
  cases ht with
  | make ha hb hc _ _ _ _ _ hu hw _ => exact .some _ _ ha hb (.more hc hu hw)

theorem Triple.sizes (ht : Triple N J Q o A) :
    Pay N A.f 1 ∧ Pay N A.g 1 ∧ Uniform N A.g (J^4) ∧ (o = true → A.b ≠ A.a) := by
  cases ht with
  | make _ _ _ hs hf hg hu => exact ⟨.two hf,.two hg,hu,fun h => (hs h).1⟩

/-- A field representation with a distinguished third position and
only the weight left over. -/
structure Carrier (N Q : ℝ) (A : Column) (F V : ZMod P → ℂ)
    (c : ℤ) (U : ZMod P → ℂ) (D : Track P) (M S R : ℝ) : Prop where
  data : Presents N Q 1 A F V (atom c U * D)
  slope : (c:ZMod P) ≠ 0
  l2 : second U ≤ M^2
  sup : ∀ x, ‖U x‖ ≤ S
  tail : Chain 1 R D

theorem Triple.carrier (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ)) (ht : Triple N J Q o A) :
    ∃ (F V : ZMod P → ℂ) (c : ℤ) (U : ZMod P → ℂ) (D : Track P) (R : ℝ),
      Carrier N Q A F V c U D (√J) (J^2) R ∧ R ≤ 1 ∧
        (o = true → (c:ZMod P) ≠ A.a ∧ (c:ZMod P) ≠ A.b) := by
  cases ht with
  | @make a b c f g u W C ha hb hc hs hf hg hg' hu hu' hw hw' =>
    obtain ⟨D,hD,hd⟩ := hw.lift h hp
    let U := imageExtension (embed P) (zone N) u
    have hu₀ := vision h hp u
    have hh := h.slope_nz hp hc.size hc.nz
    have hr : Reads N Q (factor c u*W) (atom c U*D) := by
      intro n hn r
      rw [Pi.mul_apply,hd n hn r]
      split_ifs with hq
      · have he := hu₀.agree _ (h.argument hc.size hn hq)
        push_cast at he
        rw [ZMod.natCast_zmod_val] at he
        exact congrArg (· * W n r.val) he
      · exact mul_zero _
    have Hf := vision h hp f
    have Hg := vision h hp g
    refine ⟨_,_,c,U,D,C,⟨⟨Hf,Hg,.link (atom_fixed hh U) (fun _ => hu₀.sup hu' _) hD,
      ?_⟩,hh,hu₀.pay (.two hu),hu₀.sup hu',hD⟩,hw',fun he =>
        ⟨h.slope_ne hp hc.size ha.size (hs he).2.1,h.slope_ne hp hc.size hb.size (hs he).2.2⟩⟩
    intro n hn
    rw [Fintype.expect_eq_sum_div_card,ZMod.card,hr.evaluate h hp ha hb Hf Hg hn]
    have hn' : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    simp only [rowBlock,pow_one]
    rw [div_mul_div_comm,mul_comm (Q:ℂ),mul_div_mul_left _ _ hn',div_eq_inv_mul]

theorem short_carrier (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (ha : Admits N J Q 0 A) :
    ∃ (F V : ZMod P → ℂ) (D : Track P), Carrier N Q A F V 1 1 D 1 1 A.cost := by
  obtain ⟨F,V,D,hA⟩ := ha.showcase h hp
  refine ⟨F,V,D,⟨hA.left,hA.right,?_,?_⟩,by simp,
    second_bound (fun _ => by simp),fun _ => by simp,hA.tail⟩
  · rw [show atom (P := P) 1 1 = 1 from rfl,one_mul]
    exact hA.tail.pad
  · rw [show atom (P := P) 1 1 = 1 from rfl,one_mul]
    exact hA.value

end Shift

end
end
end Sampling
