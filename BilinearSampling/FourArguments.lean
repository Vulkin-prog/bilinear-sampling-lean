module

public import BilinearSampling.ThreeArguments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Four independent arguments in the third Cauchy step -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Directions

variable {F : Type} [Field F] [Fintype F] {s t a b c d : F}
  {B C : F → ℂ} {H M S T : ℝ} {k : ℕ}


theorem four (hs : s ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (B C : F → ℂ) :
    (𝔼 k, 𝔼 h, 𝔼 x, 𝔼 r, 𝔼 v, ‖B (x+s*r)‖^2 * ‖B (x+s*r+a*h)‖^2 *
        ‖B (x+s*r+b*k)‖^2 * ‖C (x+t*v)‖^2) = second B ^ 3 * second C := by
  simp only [← mul_expect, linear_second ht, ← expect_mul]
  congr 1
  have hw (h : F) :
      (𝔼 k, 𝔼 x, 𝔼 r, ‖B (x+s*r)‖^2 * ‖B (x+s*r+a*h)‖^2 * ‖B (x+s*r+b*k)‖^2) =
      (𝔼 x, 𝔼 r, ‖B (x+s*r)‖^2 * ‖B (x+s*r+a*h)‖^2) * second B := by
    rw [expect_comm,expect_mul]
    apply expect_congr rfl
    intro x _
    rw [expect_comm]
    simp only [← mul_expect,linear_second hb,← expect_mul]
  rw [expect_comm]
  simp only [hw,← expect_mul]
  rw [expect_comm]
  refine Eq.trans ?_ (expect_const (s := (univ : Finset F)) univ_nonempty _)
  rw [expect_mul]
  apply expect_congr rfl
  intro x _
  rw [expect_comm]
  simp only [← mul_expect,linear_second ha,← expect_mul,linear_second hs]
  ring

omit [Fintype F] in
theorem cube_point (a b c d s t : F) (hB : ∀ x, ‖B x‖ ≤ S) (hC : ∀ x, ‖C x‖ ≤ T)
    (k h x r v : F) (u : Unit) :
    ‖diff (tilt c d) (diff (tilt a b) (pair s t B C)) ((k,h,u),x,r,v)‖^2 ≤
      ‖B (x+s*r)‖^2 * ‖B (x+s*r+(1-s/a)*h)‖^2 * ‖B (x+s*r+(1-s/c)*k)‖^2 *
        ‖C (x+t*v)‖^2 * (S^2*T^6) := by
  let y : Unit × F × F × F := (u,x,r,v)
  let z := y + along Unit (tilt c d) k
  have hh : ((h,u),x,r,v) + along (F × Unit) (tilt c d) k = ((h,u),z.2) := by
    simp [z,y,along_apply]
  have hz : (u,z.2) = z := by simp [z,y,along_apply]
  rw [diff,hh]
  simp only [diff,hz,norm_mul,norm_star,mul_pow]
  change ‖pair s t B C y‖^2*‖pair s t B C (y + along Unit (tilt a b) h)‖^2*
    (‖pair s t B C z‖^2*‖pair s t B C (z + along Unit (tilt a b) h)‖^2) ≤ _
  rw [pair_shift,show pair s t B C z = _ from pair_shift s t c d B C y k]
  have ht := (norm_nonneg _).trans (hC 0)
  have hs := (norm_nonneg _).trans (hB 0)
  have he := pair_uniform s t hB hC (z + along Unit (tilt a b) h)
  refine le_trans (b := ‖pair s t B C y‖^2 * (‖B (x+s*r+(1-s/a)*h)‖^2 * T^2) *
    ((‖B (x+s*r+(1-s/c)*k)‖^2 * T^2) * (S*T)^2)) ?_ ?_
  · simp only [norm_mul,mul_pow,y]
    have hh' := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [mul_pow S] at hh'
    gcongr <;> apply hC
  · simp only [pair,y,norm_mul]
    exact le_of_eq (by ring)

end Directions

namespace Directions

variable {F : Type} [Field F] [Fintype F] {s t a b c d : F}
  {B C : F → ℂ} {H M S T : ℝ} {k : ℕ}


theorem coupled_four (hs : s ≠ 0) (ht : t ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (hsa : s ≠ a) (hsc : s ≠ c) (b d : F)
    (hB : ∀ x, ‖B x‖ ≤ S) (hC : ∀ x, ‖C x‖ ≤ T)
    (hM : second B ≤ M^2) (hH : second C ≤ H^2) :
    energy (diff (tilt c d) (diff (tilt a b) (pair s t B C))) ≤
      (M^6*S^2) * (H^2*T^6) := by
  have he : 1 - s/a ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq ha).mp hsa))
  have hf : 1 - s/c ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq hc).mp hsc))
  let p := fun y : (F × F × Unit) × F × F × F =>
      ‖B (y.2.1+s*y.2.2.1)‖^2 * ‖B (y.2.1+s*y.2.2.1+(1-s/a)*y.1.2.1)‖^2 *
        ‖B (y.2.1+s*y.2.2.1+(1-s/c)*y.1.1)‖^2 * ‖C (y.2.1+t*y.2.2.2)‖^2 * (S^2*T^6)
  have he' : (𝔼 y, p y) = second B^3*second C*(S^2*T^6) := by
    rw [← four hs ht he hf]
    simp only [p,← univ_product_univ,expect_product,expect_const univ_nonempty,← expect_mul]
  refine le_trans (b := 𝔼 y, p y) (expect_le_expect (fun y _ =>
    cube_point a b c d s t hB hC y.1.1 y.1.2.1 y.2.1 y.2.2.1 y.2.2.2 y.1.2.2)) ?_
  rw [he']
  have hb' : 0 ≤ second B := by unfold second; positivity
  have hc' : 0 ≤ second C := by unfold second; positivity
  calc
    _ ≤ (M^2)^3*H^2*(S^2*T^6) := by gcongr
    _ = _ := by ring

end Directions

namespace Directions

variable {G L U : Type} [Fintype G] [AddCommGroup G] [Fintype L] [AddCommGroup L]
  [Fintype U] [AddCommGroup U]
  {D A B R : FieldFn U G L} {z w u : G →+ L} {a b c d : ℝ} {k : ℕ}

theorem thrice (hd : Fixed z D) (ha : Fixed w A) (hb : Fixed u B) (hr : Chain k d R)
    (h1 : energy D ≤ a^2) (h2 : energy (diff z A) ≤ b^4)
    (h3 : energy (diff w (diff z B)) ≤ c^8) :
    Controls (k+3) (a * (b*(c*d))) (D * (A * (B*R))) := by
  apply prepend hd h1
  rw [diff_mul, mul_pow]
  apply prepend (ha.diff_fixed z) (by simpa only [← pow_mul] using h2)
  rw [diff_mul, diff_mul, mul_pow, mul_pow]
  exact prepend ((hb.diff_fixed z).diff_fixed w) (by simpa only [← pow_mul] using h3)
    ((((hr.lift z).lift w).lift u).controls)

end Directions

end
end
end Sampling
