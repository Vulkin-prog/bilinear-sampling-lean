module

public import BilinearSampling.BlockResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the comparison by a choice of field representatives -/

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


open Selection Poles PrimeVariance

/-- A nonnegative bound attained by some pair of representatives.
The representatives can be chosen to exploit three second moments. -/
def Rated (N Q : ℝ) (k : ℕ) (A B : Column) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (P : ℕ) [Fact P.Prime], 60*N ≤ (P:ℝ) →
    ∃ (F V Y Z : ZMod P → ℂ) (D E : Track P), Presents N Q k A F V D ∧
      Presents N Q k B Y Z E ∧
        ∀ K : ZMod P → ℂ, ‖corr (fun _ => K) (joint A B F V Y Z D E)‖ ≤ C*gowersNorm (k+3) K

theorem Price.rated (h : Scales N J Q) (ha : Admits N J Q k A) (hb : Admits N J Q k B)
    (hc : Price N A B C) : Rated N Q k A B C := by
  refine ⟨hc.nonneg h ha hb,fun P _ hp => ?_⟩
  obtain ⟨F,V,D,hA⟩ := ha.showcase h hp
  obtain ⟨Y,Z,E,hB⟩ := hb.showcase h hp
  exact ⟨F,V,Y,Z,D,E,hA,hB,hc.control h hp ha hb hA hB⟩

theorem Rated.weaken (hc : Rated N Q k A B C) (he : C ≤ R) : Rated N Q k A B R := by
  refine ⟨hc.1.trans he,fun P _ hp => ?_⟩
  obtain ⟨F,V,Y,Z,D,E,hA,hB,hv⟩ := hc.2 P hp
  exact ⟨F,V,Y,Z,D,E,hA,hB,fun K =>
    (hv K).trans (mul_le_mul_of_nonneg_right he (gowersNorm_nonneg (k+2) _))⟩

theorem Rated.response_le [Fact P.Prime] [NeZero q] (h : Scales N J Q)
    (hp : 60*N ≤ (P:ℝ)) (hs : Window N s)
    (hc : Rated N Q k A B C) (a : (ZMod q)ˣ) (l : ZMod q) (ξ : ℝ) :
    ‖response s a (product A B ξ) l‖ ≤
      ((P:ℝ)/Q)^(A.width+B.width) * P * C * gowersNorm (k+3) (K P s a l.val ξ) := by
  obtain ⟨F,V,Y,Z,D,E,hA,hB,hv⟩ := hc.2 P hp
  have hq := zero_le_one.trans h.q
  rw [hA.response_eq h hp hs hB,norm_mul,norm_mul,norm_pow,norm_div,
    Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hv _) (Nat.cast_nonneg P)) (by positivity)).trans_eq (by ring)

end Shift

end
end
end Sampling
