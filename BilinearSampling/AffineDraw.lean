module

public import BilinearSampling.RandomMultipliers
public import BilinearSampling.ClassCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairwise independent values of an affine map over a finite field -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Colour

variable {N J Q M R C B : ℝ} {d q k n l P : ℕ} {D s : Finset ℕ}
  {A : ℕ → ℂ} {Ω : Type} [Fintype Ω]

variable {F : Type} [Field F] [Fintype F]

def atPoint (w : F × F) (x : F) := w.1*x + w.2

theorem one_draw {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] (f : F → E) (x : F) :
    (𝔼 w, f (atPoint w x)) = 𝔼 y, f y := by
  rw [← univ_product_univ,expect_product]
  refine Eq.trans ?_ (expect_const (s := (univ : Finset F)) univ_nonempty _)
  exact expect_congr rfl fun a _ => Fintype.expect_equiv (Equiv.addLeft (a*x)) _ _ fun _ => rfl

omit [Fintype F] in
theorem draw_inj {x y : F} (h : x ≠ y) :
    Function.Injective (fun w : F × F => (atPoint w x,atPoint w y)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [atPoint,Prod.mk.injEq] at he
  have ha : a = c := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [mul_sub,mul_sub]
    exact (show a*x - a*y = (a*x+b) - (a*y+b) by ring).trans (by rw [he.1,he.2];ring)
  subst c
  exact Prod.ext rfl (add_left_cancel he.1)

theorem independent {x y : F} (h : x ≠ y) (f g : F → ℂ) :
    (𝔼 w, f (atPoint w x) * g (atPoint w y)) = (𝔼 u, f u) * (𝔼 v, g v) := by
  let e := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨draw_inj h,rfl⟩)
  refine Eq.trans (Fintype.expect_equiv e _ (fun t => f t.1 * g t.2) (fun _ => rfl)) ?_
  rw [← univ_product_univ,expect_product]
  simp only [← mul_expect,← expect_mul]

theorem spread_inj (hs : Spectrum.Span N s) (hP : N < (P:ℝ)) :
    Set.InjOn (Nat.cast : ℕ → ZMod P) (s:Set ℕ) := by
  intro i hi j hj he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub i j P).mp (by simpa using he)
  have he : |(j:ℝ)-i| < P := by
    rw [abs_lt]
    constructor <;> linarith [hs.dist hi hj,hs.dist hj hi]
  have hl : |(j:ℤ)-i| < (P:ℤ) := by exact_mod_cast he
  rw [abs_lt] at hl
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

variable [Fact P.Prime]

def randomize (f : ZMod P → ℂ) (w : ZMod P × ZMod P) (i : ℕ) := f (atPoint w i)

theorem random_orthogonal (hs : Spectrum.Span N s) (hP : N < (P:ℝ))
    {f : ZMod P → ℂ} (hb : 0 ≤ B) (hf : (𝔼 y, f y) = 0) (hd : (𝔼 y, ‖f y‖^2) ≤ B) :
    Orthogonal s (randomize f) B := by
  refine ⟨hb,?_,?_⟩
  · intro i hi j hj hn
    have he : (i:ZMod P) ≠ j := fun hh => hn (spread_inj hs hP hi hj hh)
    exact (independent he f (fun y => star (f y))).trans (by rw [hf,zero_mul])
  · exact fun i _ => (one_draw (fun y => ‖f y‖^2) i).le.trans hd

end Colour

end
end
end Sampling
