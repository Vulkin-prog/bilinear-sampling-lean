module

public import BilinearSampling.ClassLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A totient-free bound on the absolute sum of a discrepancy row -/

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


variable [NeZero q]

theorem kernel_triangle (hd : 0 ≤ D) (a : (ZMod q)ˣ) (y : ZMod q) :
    ‖kernel (highWeight D) a y‖ ≤ (if a.val = y then 1 else 0) +
      (q.totient:ℝ)⁻¹ * D^2 := by
  have hh : kernel (highWeight D) a y = (if a.val = y then 1 else 0) -
      (q.totient:ℂ)⁻¹ * ∑ χ ∈ shortList q D, conj (χ a.val) * χ y := by
    rw [← kernel_one,kernel,kernel,← mul_sub,shortList,sum_filter,← sum_sub_distrib]
    refine congrArg _ (sum_congr rfl fun χ _ => ?_)
    unfold highWeight
    split_ifs <;> first | linarith | ring
  rw [hh]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  refine add_le_add (by split <;> simp) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) ?_).trans ?_
  · intro χ _
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one χ a.val)).trans (norm_le_one χ y)
  · simpa only [sum_const,nsmul_eq_mul,mul_one] using shortList_sq q hd

theorem kernel_total (hd : 0 ≤ D) (a : (ZMod q)ˣ) :
    ∑ y : ZMod q, ‖kernel (highWeight D) a y‖ ≤ 1 + D^2 := by
  have he : (∑ y : ZMod q, ‖kernel (highWeight D) a y‖) =
      ∑ b : (ZMod q)ˣ, ‖kernel (highWeight D) a b.val‖ := by
    rw [← sum_filter_of_ne (p := IsUnit) (fun y _ h => by
      by_contra ht
      rw [kernel_nonunit _ _ ht,norm_zero] at h
      contradiction)]
    symm
    exact sum_bij (fun b _ => b.val) (fun b _ => mem_filter.mpr ⟨mem_univ _,b.isUnit⟩)
      (fun _ _ _ _ h => Units.ext h) (fun y hy => by
        obtain ⟨b,hb⟩ := (mem_filter.mp hy).2
        exact ⟨b,mem_univ _,hb⟩) (fun _ _ => rfl)
  rw [he]
  refine (sum_le_sum (fun b _ => kernel_triangle hd a b.val)).trans_eq ?_
  have hp : (q.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  simp only [sum_add_distrib,Units.val_inj,sum_ite_eq,mem_univ,ite_true,sum_const,
    nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient,mul_inv_cancel_left₀ hp]

theorem delta_total (hn : 0 ≤ N) (hd : 0 ≤ D) (a : (ZMod q)ˣ) (m : ℕ) :
    ∑ n ∈ box N, ‖delta D a (m*n)‖ ≤ (N/q+1) * (1+D^2) := by
  by_cases hu : IsUnit (m : ZMod q)
  · let b := a * hu.unit⁻¹
    have hh (n : ℕ) : delta D a (m*n) = kernel (highWeight D) b n := by
      dsimp only [b]
      rw [kernel_rotate,IsUnit.unit_spec,delta_kernel,Nat.cast_mul]
      rfl
    simp_rw [hh]
    exact ((span_box hn).periodic hn (fun y => ‖kernel (highWeight D) b y‖)
      (fun _ => norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (kernel_total hd b) (by positivity))
  · rw [sum_eq_zero]
    · positivity
    · intro n _
      rw [delta_kernel,Nat.cast_mul,kernel_nonunit _ _ (fun h => hu (isUnit_of_mul_isUnit_left h)),
        norm_zero]

end Descent

namespace Descent

open Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m r p : ℕ} {Y₀ T : ℝ}


theorem entry_total [NeZero q] (hn : 0 < N) (hd : 1 ≤ D) (hq : (q:ℝ) ≤ N)
    (hu : 0 ≤ U) (ha : ∀ n ∈ box N, ‖A n‖ ≤ U) (a : (ZMod q)ˣ) (m : ℕ) :
    ∑ n ∈ box N, ‖entry N D A a m n‖ ≤ 4 * U * D^2 := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have he (n : ℕ) (h : n ∈ box N) :
      ‖entry N D A a m n‖ ≤ U * ((q:ℝ)/N * ‖delta D a (m*n)‖) := by
    rw [entry,scaled,norm_mul,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,
      Real.norm_of_nonneg hn.le]
    exact mul_le_mul_of_nonneg_right (ha n h) (by positivity)
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,← mul_sum]
  have hc := (delta_total hn.le (zero_le_one.trans hd) a m)
  have hb : (N/q+1) * (1+D^2) ≤ (2*N/q)*(2*D^2) := by
    have hh := (one_le_div hp).mpr hq
    exact mul_le_mul (by linarith [show 2*N/q = 2*(N/q) by ring])
      (by linarith [one_le_pow₀ (n := 2) hd]) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc.trans hb)
      (div_nonneg hp.le hn.le)) hu).trans_eq (by field_simp;ring)

end Descent

end
end
end Sampling
