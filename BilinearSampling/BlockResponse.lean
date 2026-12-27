module

public import BilinearSampling.BlockControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identification of the arithmetic response with a cube correlation -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Shift

open Arc Directions

variable {N J Q M H C R S T : ℝ} {P k t q : ℕ} {n a b : ℤ} {s : Finset ℤ}

variable {f g : ℤ → ℂ} {F V : ZMod P → ℂ}

variable {W : Slice}

variable {A B : Column} [Fact P.Prime] {D E : Track P} {Y Z : ZMod P → ℂ}

open Selection Poles PrimeVariance
variable [NeZero q]

def product (A B : Column) (ξ : ℝ) (n : ℤ) := phase (ξ*n) * (A.value n * B.value n)

theorem corr_formula (L : ZMod P → ℂ) (R : Block (ZMod P)) :
    (P:ℂ) * corr (fun _ => L) R =
      ∑ x, L x * 𝔼 r, 𝔼 v, R ((),x,r,v) := by
  have hp : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : corr (fun _ => L) R = 𝔼 x, L x * 𝔼 r, 𝔼 v, R ((),x,r,v) := by
    unfold corr
    rw [← univ_product_univ,expect_product]
    refine Eq.trans ?_ (expect_const (s := (univ : Finset Unit)) univ_nonempty _)
    refine expect_congr rfl fun u _ => ?_
    cases u
    simp only [← univ_product_univ,expect_product,signal,← mul_expect]
  rw [he,Fintype.expect_eq_sum_div_card,ZMod.card,mul_div_cancel₀ _ hp]

theorem period_sum (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ)) (hs : Window N s)
    (a : (ZMod q)ˣ) (l : ℕ) (ξ : ℝ) (L : ZMod P → ℂ) :
    (∑ x, K P s a l ξ x * L x) = ∑ n ∈ s, K P s a l ξ n * L n := by
  have hl := (hs.lift h.large (by linarith [h.large] : 10*N ≤ (P:ℝ))).injOn
  rw [← sum_subset (subset_univ (s.image (embed P))) (by
    intro x _ hx
    rw [K_off a l ξ (by simpa only [← coe_image, mem_coe] using hx),zero_mul]), sum_image hl]
  rfl

theorem Presents.response_eq (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ)) (hs : Window N s)
    (hA : Presents N Q k A F V D) (hB : Presents N Q k B Y Z E)
    (a : (ZMod q)ˣ) (l : ZMod q) (ξ : ℝ) :
    response s a (product A B ξ) l =
    ((P:ℂ)/Q)^(A.width+B.width) *
      (P * corr (fun _ => K P s a l.val ξ) (joint A B F V Y Z D E)) := by
  unfold product
  rw [response_packet _ _ _ h.large hs (by linarith [h.large] : 10*N ≤ (P:ℝ)),
    corr_formula,period_sum h hp hs,mul_sum]
  exact sum_congr rfl fun n hn => by rw [hA.mul hB (hs.size n hn),mul_left_comm]

theorem Price.response_le (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ)) (hs : Window N s)
    (ha : Admits N J Q k A) (hb : Admits N J Q k B)
    (hc : Price N A B C) (a : (ZMod q)ˣ) (l : ZMod q) (ξ : ℝ) :
    ‖response s a (product A B ξ) l‖ ≤
      ((P:ℝ)/Q)^(A.width+B.width) * P * C * gowersNorm (k+3) (K P s a l.val ξ) := by
  obtain ⟨F,V,D,hA⟩ := ha.showcase h hp
  obtain ⟨Y,Z,E,hB⟩ := hb.showcase h hp
  have hq := zero_le_one.trans h.q
  rw [hA.response_eq h hp hs hB,norm_mul,norm_mul,norm_pow,norm_div,
    Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hc.control h hp ha hb hA hB _) (Nat.cast_nonneg P)) (by positivity)).trans_eq (by ring)
end Shift

end
end
end Sampling
