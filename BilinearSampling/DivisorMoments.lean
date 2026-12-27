module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary recurrence for every divisor moment -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Moments

def series (k L : ℕ) := ∑ n ∈ Ioc 0 L, (n.divisors.card:ℝ)^k / n

theorem harmonic_sum (L : ℕ) : series 0 L ≤ 1 + log L := by
  have he : ∑ n ∈ range (L + 1), (n : ℝ)⁻¹ = harmonic L := by
    simp [harmonic, sum_range_succ']
  refine le_trans ?_ (harmonic_le_one_add_log L)
  rw [← he]
  simp only [series,pow_zero,one_div]
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Ioc.mp hi).2)) (fun _ _ _ => by positivity)

theorem submul (a b : ℕ) :
    ((a*b).divisors.card:ℝ) ≤ (a.divisors.card:ℝ) * (b.divisors.card:ℝ) := by
  rw [Nat.divisors_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr card_mul_le

theorem convolution_le (L : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ n ∈ Ioc 0 L, ∑ d ∈ n.divisors, f d * f (n/d) ≤ (∑ i ∈ Ioc 0 L, f i)^2 := by
  let T := (Ioc 0 L).sigma Nat.divisors
  let g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he (x : Σ _ : ℕ, ℕ) (hx : x ∈ T) : (g x).1 * (g x).2 = x.1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2)
  have hinj : Set.InjOn g ↑T := by
    intro x hx y hy hxy
    have e : x.1 = y.1 := by rw [← he x hx,← he y hy,hxy]
    cases x
    cases y
    simp only [g,Prod.mk.injEq] at hxy
    congr
    exact hxy.1
  have hi : T.image g ⊆ (Ioc 0 L) ×ˢ (Ioc 0 L) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have hh := mem_Ioc.mp (mem_sigma.mp hx).1
    have hp : 0 < (g x).1 * (g x).2 := (he x hx).symm ▸ hh.1
    have hb := (le_of_eq (he x hx)).trans hh.2
    have ha := Nat.pos_of_mul_pos_right hp
    have hc := Nat.pos_of_mul_pos_left hp
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨ha,(Nat.le_mul_of_pos_right _ hc).trans hb⟩,
      mem_Ioc.mpr ⟨hc,(Nat.le_mul_of_pos_left _ ha).trans hb⟩⟩
  let w : ℕ × ℕ → ℝ := fun x => f x.1 * f x.2
  have hh := sum_le_sum_of_subset_of_nonneg (f := w) hi (fun x _ _ => mul_nonneg (hf _) (hf _))
  rw [sum_image hinj,sum_product] at hh
  rw [sum_sigma',sq,sum_mul]
  simp only [mul_sum,w] at hh ⊢
  exact hh

end Moments

namespace Moments

theorem series_nn (k L : ℕ) : 0 ≤ series k L := by unfold series; positivity

theorem step (k L : ℕ) : series (k+1) L ≤ series k L ^ 2 := by
  let f : ℕ → ℝ := fun d => (d.divisors.card:ℝ)^k / d
  refine le_trans ?_ (convolution_le L f fun _ => by unfold f; positivity)
  unfold series
  refine sum_le_sum fun n _ => ?_
  have h1 : (n.divisors.card:ℝ)^(k+1)/n = ∑ _ ∈ n.divisors, (n.divisors.card:ℝ)^k/n := by
    rw [sum_const,nsmul_eq_mul,pow_succ]
    ring
  rw [h1]
  refine sum_le_sum fun d hd => ?_
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have he' : (d:ℝ)*↑(n/d) = n := by exact_mod_cast he
  have hc := submul d (n/d)
  rw [he] at hc
  dsimp only [f]
  rw [div_mul_div_comm,he',← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc k) (Nat.cast_nonneg _)

/-- No higher divisor functions are needed for this estimate. -/
theorem moment (k L : ℕ) : series k L ≤ (1+log L)^(2^k:ℕ) := by
  induction k with
  | zero => simpa only [pow_zero,pow_one] using harmonic_sum L
  | succ k ih =>
    rw [pow_succ 2, pow_mul]
    exact (step k L).trans (pow_le_pow_left₀ (series_nn _ _) ih 2)

theorem truncated {Y N : ℝ} (hy : 0 ≤ Y) (hn : 2 ≤ N) (hl : 1 ≤ log N)
    (hu : Y ≤ 2*N) (k : ℕ) :
    ∑ n ∈ Ioc 0 ⌊Y⌋₊, (n.divisors.card:ℝ)^k ≤ Y*(3*log N)^(2^k:ℕ) := by
  have h : 0 < N := by linarith
  by_cases he : ⌊Y⌋₊ = 0
  · rw [he,Ioc_self,sum_empty]
    positivity
  have hp : (0:ℝ) < ⌊Y⌋₊ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  have hh := log_le_log hp ((Nat.floor_le hy).trans hu)
  rw [log_mul (by norm_num) h.ne'] at hh
  have hv : 1+log ⌊Y⌋₊ ≤ 3*log N := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw : 0 ≤ 1+log ⌊Y⌋₊ := (series_nn 0 _).trans (harmonic_sum _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((moment k _).trans
    (pow_le_pow_left₀ hw hv _)) hy)
  rw [series,mul_sum]
  refine sum_le_sum fun n hn' => ?_
  have hn₀ := mem_Ioc.mp hn'
  have hn₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀.1
  have hn₂ : (n:ℝ) ≤ Y := (Nat.cast_le.mpr hn₀.2).trans (Nat.floor_le hy)
  rw [← mul_div_assoc,le_div_iff₀ hn₁,mul_comm]
  exact mul_le_mul_of_nonneg_right hn₂ (by positivity)

end Moments

end
end
end Sampling
