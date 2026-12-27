module

public import BilinearSampling.BilinearCauchy
public import BilinearSampling.InitialBound
public import BilinearSampling.PrincipalCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bilinear estimate for arbitrary lengths with one admissible decomposition -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Descent

open Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m r p : ℕ} {Y₀ T : ℝ}

variable {B₀ : ℝ} {ξ : Weights}


def usable (η Y M N : ℝ) : Prop :=
  0 ≤ Y ∧ ∃ (k b : ℕ) (L J Q : ℝ), Piece k b η N L J Q M ∧ Y/Q ≤ N^(-η)

def Goal (K : ℕ) (B Y M N D : ℝ) (A : ℕ → ℂ) : Prop :=
  DivisorBound K N A → ∀ ξ : Weights, Admissible Y M ((log (2*N))^K) ξ →
  bilinear Y M N D A ξ ≤ M*N*(log N)^(-B)

theorem required_pos (K : ℕ) (hb : 0 < B₀) : 0 < required K B₀ + 2 := by
  unfold required
  positivity

theorem dyad_transfer (K : ℕ) (B₀ C : ℝ) (he : 0 < η) :
    ∀ᶠ N in atTop, ∀ {k b : ℕ} {Y L J Q M D : ℝ} {A : ℕ → ℂ},
    0 ≤ Y → Piece k b η N L J Q M → Y/Q ≤ N^(-η) →
    1 ≤ D → D ≤ log N ^ C →
    (DivisorBound K N A → meanError Q M N D A ≤ (log N)^(-(required K B₀ + 2))) →
    Goal K B₀ Y M N D A := by
  filter_upwards [large_atTop,initial_bound (required K B₀) C K he] with N hn hl
  intro k b Y L J Q M D A hy h hr hd hd' hs ha ξ hξ
  have hm := ((one_le_div h.mp).mp h.lo).trans (h.modulus hn)
  have he' := hr.trans (rpow_le_one_of_one_le_of_nonpos hn.one (neg_nonpos.mpr he.le))
  have hc := ((div_le_one h.qp).mp he').trans (h.modulus hn)
  exact bilinear_bound hn h.mp hc hξ
    (hl hy h.q (h.modulus hn) hr h.mp hm hd hd' ha (hs ha))

def logCut (K : ℕ) (B : ℝ) := cutoffCost K (required K B + 2)

theorem logCut_pos (K : ℕ) (hb : 0 < B₀) : 0 < logCut K B₀ :=
  cutoffCost_pos (required_pos K hb) K

theorem arbitrary (he : 0 < η) (hb : 0 < B₀) (hc : logCut K B₀ ≤ C) :
    ∀ᶠ N in atTop, ∀ {Y M : ℝ}, usable η Y M N →
      ∀ A : ℕ → ℂ, Goal K B₀ Y M N ((log N)^C) A := by
  filter_upwards [large_atTop,dyad_transfer K B₀ C he,
    logarithmic he (required_pos K hb) hc] with N hn ht hl
  rintro Y M ⟨hy,k,b,L,J,Q,h,hr⟩ A
  exact ht hy h hr (one_le_rpow hn.lo ((logCut_pos K hb).trans_le hc).le)
    le_rfl (hl h)

theorem siegel (K : ℕ) (he : 0 < η) (hb : 0 < B₀) {F : ℝ → ℕ → ℂ}
    (hw : SiegelWalfisz F) :
    ∀ᶠ N in atTop, ∀ {Y M : ℝ}, usable η Y M N →
      Goal K B₀ Y M N 1 (F N) := by
  filter_upwards [dyad_transfer K B₀ 0 he,Reduction.principal K he (required_pos K hb) hw] with N ht hl
  rintro Y M ⟨hy,k,b,L,J,Q,h,hr⟩
  exact ht hy h hr le_rfl (rpow_zero _).symm.le (hl h)

end Descent

end
end
end Sampling
