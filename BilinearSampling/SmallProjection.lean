module

public import BilinearSampling.SmallTwists
public import BilinearSampling.FullInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the removed small conductors without a Fourier twist -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m : ℕ}


def tiny (D : ℝ) (q : ℕ) [NeZero q] := shortList q D \ shortList q 1

theorem tiny_card (hd : 1 ≤ D) (q : ℕ) [NeZero q] : ((tiny D q).card:ℝ) ≤ D^2 :=
  (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (shortList_sq q (zero_le_one.trans hd))

theorem mem_tiny [NeZero q] {χ : DC q} :
    χ ∈ tiny D q ↔ 1 < (χ.conductor:ℝ) ∧ (χ.conductor:ℝ) ≤ D := by
  simp [tiny,shortList,and_comm]

theorem tiny_sum [NeZero q] (hd : 1 ≤ D) (a : (ZMod q)ˣ) (l : ℕ) :
    delta 1 a l - delta D a l =
      (q.totient:ℂ)⁻¹ * ∑ χ ∈ tiny D q, χ l * conj (χ a.val) := by
  have hh : shortList q 1 ⊆ shortList q D :=
    fun χ hχ => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hχ).2.trans hd⟩
  rw [tiny,sum_sdiff_eq_sub hh,shortList,shortList,delta,delta]
  ring

def smallKernel (D N : ℝ) : Kernel :=
  fun q _ a m n => scaled 1 N q a m n - scaled D N q a m n

theorem small_identity [NeZero q] (hd : 1 ≤ D) (N : ℝ) (t : Finset ℕ) (A : ℕ → ℂ)
    (a : (ZMod q)ˣ) (m : ℕ) :
    ∑ n ∈ t, A n * smallKernel D N q a m n =
      ((q:ℂ)/N) * (q.totient:ℂ)⁻¹ *
        ∑ χ ∈ tiny D q, (χ m * conj (χ a.val)) * ∑ n ∈ t, A n * χ n := by
  simp only [smallKernel,scaled,← mul_sub,tiny_sum hd,Nat.cast_mul,map_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun χ _ => sum_congr rfl fun n _ => by ring

theorem Twists.small_peak [NeZero q] (h : Twists N D R K₁ A) (hn : 0 < N)
    (hd : 1 ≤ D) (hr : 0 ≤ R) (hq : (q:ℝ) ≤ 2*N) (a : (ZMod q)ˣ) (m : ℕ) :
    peak (box N) (fun n => A n * smallKernel D N q a m n) ≤
      D^2 * R * (q.divisors.card:ℝ)^(K₁+1) := by
  refine peak_le fun t ht => ?_
  rw [small_identity hd,norm_mul,norm_mul,norm_div,norm_inv,Complex.norm_natCast,
    Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  have hw (χ : DC q) (hχ : χ ∈ tiny D q) :
      ‖(χ m * conj (χ a.val)) * ∑ n ∈ t, A n * χ n‖ ≤ N*R*(q.divisors.card:ℝ)^K₁ := by
    have hh := mem_tiny.mp hχ
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have hb := (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one χ m)).trans (norm_le_one χ a.val)
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (h q hq χ hh.1 hh.2 t ht)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ hw) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tiny_card hd q) (by positivity)) (by positivity)).trans ?_
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (totient_ratio (NeZero.pos q))
    (by positivity : 0 ≤ D^2*R*(q.divisors.card:ℝ)^K₁) |>.trans_eq (by ring))
  exact le_of_eq (by field_simp)

end Reduction

end
end
end Sampling
