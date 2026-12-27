module

public import BilinearSampling.InverseImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Five-factor expansion with the spectral preimage in the first position -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable {b : ℕ → ℝ} {a e r : ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1472 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

variable (hg : Part N J Q M Λ ρ s u Z G) (hd : Disjoint Y Z)
variable {E : Set ℤ} {B₁ B₂ B₃ : ℕ → ℂ}
  (ha : Part N J Q M Λ ρ s u E A) (he₁ : Disjoint Y E) (he₂ : Disjoint Z E)

theorem five_costs {v x y : Input Q} {β : Moduli Q → ℂ}
    (h : GridRows.Range N J Q M) (hv : Bundle N J Q s (N*J^3) (J^3) (J^4) v D)
    (hx : Bundle N J Q s J 1 J x C) (hy : Bundle N J Q s J 1 J y C)
    (hβ : ∀ i, ‖β i‖ ≤ 1) :
    Visible N J Q (.fixed 3) s (avg (v*(x*(dual x*(y*(dual y*liftWeight β))))))
      (D*(C*(C*(C*(C*J^8))))) := by
  have hj := h.jp
  refine hv.five hx hx.conjugate hy hy.conjugate (liftWeight β) (by positivity)
    (fun f₀ f₁ f₂ f₃ f₄ h₀ h₁ h₂ h₃ h₄ => ?_)
  refine Ready.visible (fun t => ?_) s
  have he := (Packed.weight N J t hβ).piece h.toScales h₄ hj le_rfl le_rfl
  have he' := (he.piece h.toScales h₃ hj le_rfl le_rfl).piece h.toScales h₂ hj le_rfl le_rfl
  exact (he'.fixed h.toScales h₀ h₁ (pow_pos hj _) hj
    (pow_le_pow_right₀ h.j (by decide : 3 ≤ 4)) le_rfl le_rfl le_rfl).congr rfl
    (le_of_eq (by ring))

theorem double_value (hf : F n = 0) (hg : G n = 0) (J Q : ℝ) (s : Finset ℕ) (g : ℕ → ℂ) :
    let x := Expansion.centered Q J s F
    let y := Expansion.centered Q J s G
    let β := fun i => (Mixed.factor J (T Q J s F) i:ℂ)
    avg (Expansion.centered Q J s g*(x*(dual x*(y*(dual y*liftWeight β))))) n =
      Mixed.leading J (double Q J s F G) (T Q J s g) g n := by
  dsimp only
  rw [avg,Mixed.leading_eq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h1 : Expansion.centered Q J s F n i = T Q J s F i n := by
    simp only [Expansion.centered,GridRows.L,hf,zero_div,sub_zero,T,rows]
  have h2 : Expansion.centered Q J s G n i = T Q J s G i n := by
    simp only [Expansion.centered,GridRows.L,hg,zero_div,sub_zero,T,rows]
  simp only [Pi.mul_apply,dual,h1,h2,liftWeight,double,Mixed.trim,Mixed.mulSquare,
    Complex.ofReal_mul,Complex.ofReal_pow]
  rw [← mul_assoc (T Q J s F i _),← mul_assoc (T Q J s G i _),
    Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,Complex.ofReal_pow]
  unfold Expansion.centered
  ring

end Three

end
end
end Sampling
