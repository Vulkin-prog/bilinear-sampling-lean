module

public import BilinearSampling.ColourAdjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common normalization for the three observed colours -/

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

variable (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
  (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (hw : Normalized N J Q M Λ ρ s u A W)
  (he : power N s (spike M u) ≤ (10 * Λ^14 / J^14)^2)

/-- Properties of each part actually used by the local and spectral tests. -/
structure Part (N J Q M Λ ρ : ℝ) (s : Finset ℕ) (u : Choices Q) (Y : Set ℤ)
    (F : ℕ → ℂ) : Prop where
  pos : 0 < ρ
  lower : 1/J ≤ ρ^2
  upper : ρ^2 ≤ Λ^7
  simple : Colour.Simple N Y
  lives : Lives Y F
  energy : power N s F ≤ Λ^6
  bound : ∀ n : ℕ, ‖F n‖ ≤ Λ^7/ρ
  cost : ∀ g, Lives Y g → ‖dot N s g F‖^2 ≤
    Λ^43 * (sample M u (T Q J s g) + power N s g / J)

structure Trio (N J Q M Λ ρ : ℝ) (s : Finset ℕ) (u : Choices Q) (G : ℕ → ℂ)
    (p : Colour.Painting 3) : Prop extends Colour.Good N p where
  part : ∀ i, Part N J Q M Λ ρ s u (p.group i) (p.part i G)
  compare : ∀ i, sample M u (T Q J s (p.part i G) - T Q J s G) ≤ Λ^9/J
  back : (ρ^2)^2 ≤ Λ^86*(sample M u (T Q J s G) + 1/J^2)

include h hs hl hw he

theorem has_part (hp : Colour.Good N p) (i : Fin 3) :
    Part N J Q M Λ ρ s u (p.group i) (p.part i (kept J M u W)) := by
  refine ⟨hw.pos,hw.lower,hw.upper,hp.simple i,part_lives p i _,?_,?_,
    fun _ hf => part_test h hl hw he hp hf⟩
  · exact (part_power h.np.le hp s _ i).trans ((mul_le_mul_of_nonneg_left
      (kept_power h hs hl hw.sample_eq) (by norm_num : (0:ℝ) ≤ 36)).trans (hl.pay (by norm_num) _))
  · intro n
    refine (part_three hp i _ n).trans ((mul_le_mul_of_nonneg_left
      (hw.small_sup h hl n) (by norm_num : (0:ℝ) ≤ 6)).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hl.pay (by norm_num) _) hw.pos.le

include ha in
theorem has_trio :
    ∃ p, Trio N J Q M Λ ρ s u (kept J M u W) p := by
  let G := kept J M u W
  obtain ⟨p,hp,hc⟩ := lemma_6_3 h hs (by decide : 0 < 3)
    (by norm_num;linarith [h.two]) G u
  refine ⟨p,hp,has_part h hs hl hw he hp,fun i => (hc i).trans ?_,
    hw.return_square h hs hl ha he⟩
  have hj := h.jp
  have ht := hl.pos
  have ho := overhead_pos N
  have hd := kept_power h hs hl hw.sample_eq
  have hb : power N s G + Colour.exposure M J s G u ≤ 6*Λ^5 := by
    have := clean_exposure h (clean_kept J M u W) s
    unfold G
    linarith
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 16*((3:ℕ):ℝ)^2*overhead N^3)).trans ?_) hj.le
  calc
    _ = 864 * overhead N^3 * Λ^5 := by push_cast;ring
    _ ≤ Λ^4 * Λ^5 := mul_le_mul_of_nonneg_right (hl.constant (by norm_num) 3) (by positivity)
    _ = _ := by ring

end Three

end
end
end Sampling
