module

public import BilinearSampling.GradedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the fully shifted products from projected factors -/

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

variable {S₁ S₂ S₃ : ℝ} {β₀ : Moduli Q → ℂ}

theorem one_projection (h : Scales N J Q) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (ha : Slope J a) (hf : Moving N F S D) (hw : ∀ i, ‖γ i‖ ≤ P)
    (hx : Piece N J Q R 1 J x) (hy : Piece N J Q R 1 J y) (hz : Piece N J Q R 1 J z)
    (hr : R ≤ J) (hp : 0 ≤ P) (hd : D*P = J^4) (ξ : ℝ) (s : Finset ℕ) :
    Visible N J Q (.graded R) s
      (avg (shift Q a F*(x*(y*(z*(tone ξ γ * liftWeight β)))))) 2 := by
  have hj := zero_lt_one.trans_le h.j
  refine Ready.visible (fun t => ?_) s
  have he := (Packed.weight N J t hβ).phase hp hw ξ
  have h1 := (he.piece h hz hj hr le_rfl).piece h hy hj hr le_rfl
  obtain ⟨b,G,η,δ,hs,hu,_⟩ := hx.slot t h.j hj
  obtain ⟨θ,V,hv,hc⟩ := h1.plain h (shift_slot t ha F) hs (.two (hf.two t))
    (fun n hn => (hu n hn).trans (max_le hr le_rfl))
  have hg := hc.short h R
  rw [show D*J*(J*(J*(P*1)))/J^7 = 1 by
    rw [show D*J*(J*(J*(P*1))) = D*P*J^3 by ring,hd]
    field_simp] at hg
  exact Ready.congr ⟨θ,V,hv,hg⟩ rfl (by norm_num)

theorem fully_shifted {a₁ a₂ a₃ a₄ : ℤ} {F₁ F₂ F₃ F₄ : ℤ → ℂ}
    (h : Scales N J Q) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (ha : Slope J a) (hf : Moving N F S (J^3))
    (ha₁ : Slope J a₁) (hf₁ : Moving N F₁ R 1)
    (ha₂ : Slope J a₂) (hf₂ : Moving N F₂ R 1)
    (ha₃ : Slope J a₃) (hf₃ : Moving N F₃ R 1)
    (ha₄ : Slope J a₄) (hf₄ : Moving N F₄ R 1)
    (hr : R ≤ J) (s : Finset ℕ) :
    Visible N J Q (.graded R) s (avg (shift Q a F*(shift Q a₁ F₁*
      (shift Q a₂ F₂*(shift Q a₃ F₃*(shift Q a₄ F₄*liftWeight β)))))) 2 := by
  have hj := zero_lt_one.trans_le h.j
  have hp := (norm_nonneg _).trans (hf₁.sup 0)
  refine Ready.visible (fun t => ?_) s
  have h₄ := (Packed.weight N J t hβ).prefix h (shift_slot t ha₄ F₄) (hf₄.uniform t)
  have h₃ := h₄.prefix h (shift_slot t ha₃ F₃) (hf₃.uniform t)
  have h₂ := h₃.prefix h (shift_slot t ha₂ F₂) (hf₂.uniform t)
  obtain ⟨θ,V,hv,hc⟩ := h₂.plain h (shift_slot t ha F) (shift_slot t ha₁ F₁)
    (.two (hf.two t)) (hf₁.uniform t)
  obtain ⟨X,hx,⟨x,y,h1,h2,he⟩,hex⟩ := hc.2
  refine ⟨θ,V,hv,by norm_num,hj.le,Or.inr ⟨pow_le_pow_left₀ hp hr _,
    X,hx,⟨x,y,h1,h2,he.trans ?_⟩,hex⟩⟩
  rw [abs_of_pos hj]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.j))
  linarith [show 0 ≤ J^3*R^4 by positivity]

end Expansion

end
end
end Sampling
