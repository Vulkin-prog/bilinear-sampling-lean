module

public import BilinearSampling.Reprice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Costing all tuples of factors before the squared comparison -/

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

variable {S₄ S₅ D₄ D₅ P₄ P₅ C₁ C₂ C₃ C₄ C₅ : ℝ} {e : Input Q}

theorem Bundle.after (hf : Bundle N J Q s S D P f C) (l g : Input Q) (hr : 0 ≤ R)
    (h : ∀ u, Piece N J Q S D P u → Visible N J Q p s (avg (l*(u*g))) R) :
    Visible N J Q p s (avg (l*(f*g))) (C*R) := by
  rw [mul_left_comm l f]
  exact hf.fuse (l*g) hr (fun u he => by rw [mul_left_comm u l]; exact h u he)

theorem Bundle.pair (hf : Bundle N J Q s S₁ D₁ P₁ f C₁)
    (hg : Bundle N J Q s S₂ D₂ P₂ g C₂) (u : Input Q)
    (hr : 0 ≤ R) (h : ∀ x y, Piece N J Q S₁ D₁ P₁ x → Piece N J Q S₂ D₂ P₂ y →
      Visible N J Q p s (avg (x*(y*u))) R) :
    Visible N J Q p s (avg (f*(g*u))) (C₁*(C₂*R)) :=
  hf.fuse _ (mul_nonneg hg.nonneg hr) (fun x hx =>
    hg.after x u hr (fun y hy => h x y hx hy))

theorem Bundle.triple (hf : Bundle N J Q s S₁ D₁ P₁ f C₁)
    (hg : Bundle N J Q s S₂ D₂ P₂ g C₂) (hr : Bundle N J Q s S₃ D₃ P₃ r C₃) (u : Input Q)
    (hc : 0 ≤ R) (h : ∀ x y z, Piece N J Q S₁ D₁ P₁ x → Piece N J Q S₂ D₂ P₂ y →
      Piece N J Q S₃ D₃ P₃ z → Visible N J Q p s (avg (x*(y*(z*u)))) R) :
    Visible N J Q p s (avg (f*(g*(r*u)))) (C₁*(C₂*(C₃*R))) := by
  refine hf.pair hg (r*u) (mul_nonneg hr.nonneg hc) (fun x y hx hy => ?_)
  rw [← mul_assoc x y]
  refine hr.after (x*y) u hc (fun z hz => ?_)
  rw [mul_assoc]
  exact h x y z hx hy hz

theorem Bundle.five (hf : Bundle N J Q s S₁ D₁ P₁ f C₁)
    (hg : Bundle N J Q s S₂ D₂ P₂ g C₂) (hr : Bundle N J Q s S₃ D₃ P₃ r C₃)
    (hv : Bundle N J Q s S₄ D₄ P₄ v C₄) (hw : Bundle N J Q s S₅ D₅ P₅ w C₅)
    (u : Input Q) (hc : 0 ≤ R)
    (h : ∀ x y z m l, Piece N J Q S₁ D₁ P₁ x → Piece N J Q S₂ D₂ P₂ y →
      Piece N J Q S₃ D₃ P₃ z → Piece N J Q S₄ D₄ P₄ m → Piece N J Q S₅ D₅ P₅ l →
      Visible N J Q p s (avg (x*(y*(z*(m*(l*u)))))) R) :
    Visible N J Q p s (avg (f*(g*(r*(v*(w*u)))))) (C₁*(C₂*(C₃*(C₄*(C₅*R))))) := by
  refine hf.triple hg hr (v*(w*u)) (mul_nonneg hv.nonneg (mul_nonneg hw.nonneg hc))
    (fun x y z hx hy hz => ?_)
  rw [← mul_assoc x y,← mul_assoc (x*y) z]
  refine hv.after _ _ (mul_nonneg hw.nonneg hc) (fun m hm => ?_)
  rw [← mul_assoc _ m]
  refine hw.after _ _ hc (fun l hl => ?_)
  simp only [mul_assoc]
  exact h x y z m l hx hy hz hm hl

theorem pair_cost (h : Scales N J Q)
    (hf : Bundle N J Q s S₁ D₁ P₁ f C₁) (hg : Bundle N J Q s S₂ D₂ P₂ g C₂)
    (hp : 0 < P₁) (hq : 0 < P₂) (hx : D₁ ≤ S) (hx' : P₁ ≤ S)
    (hy : S₂ ≤ D) (hy' : P₂ ≤ D) :
    Visible N J Q (.fixed 0) s (avg (f*g)) (C₁*C₂*(S*D)) := by
  have hs := hp.trans_le hx'
  have hd := hq.trans_le hy'
  have he := hf.pair hg 1 (R := S*D*1) (p := .fixed 0) (by positivity)
    (fun _ _ h1 h2 => Ready.visible (fun t =>
      (Packed.one N J Q t).fixed h h1 h2 hp hq hx hx' hy hy') s)
  simpa only [mul_one,mul_assoc] using he

end Expansion

end
end
end Sampling
