module

public import BilinearSampling.ArcCost
public import BilinearSampling.MeanSquarePart
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the loss from nonprimitive Fourier frequencies -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Arc

open FreeNumerator ZMod RML.ExpSum.Weil

variable {q l d h m : ℕ} [NeZero q]

/- Adapted from Brice Pouly's two-prime-residues-lean, d10c6c135cae,
HarmonicGcd and FourierDivisors (Apache-2.0). The extra exponent is variable. -/
theorem divisor_row {q d : ℕ} (hd : d ∈ q.divisors) :
    (∑ n ∈ Icc 1 q with d ∣ n, (d:ℝ) / n) ≤ 1 + log q := by
  have hp := Nat.pos_of_mem_divisors hd
  have he := segment_multiples (le_refl (0:ℝ)) (Nat.cast_nonneg (α := ℝ) q) hp
    (fun n => (d:ℝ)/n)
  have hc : ∀ n : ℕ, (d:ℝ)/(d*n:ℕ) = (n:ℝ)⁻¹ := by
    intro n
    push_cast
    field_simp
  have hs : segment 0 q = Icc 1 q := by
    ext n
    simp [segment,Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [← hs, he]
  simp_rw [hc]
  have hb := harmonic_le_one_add_log q
  rw [harmonic_eq_sum_Icc] at hb
  push_cast at hb
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans hb
  intro n hn
  rw [zero_div] at hn
  have hh := (mem_segment le_rfl (by positivity)).mp hn
  have hq : (n:ℝ) ≤ q :=
    hh.2.trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp))
  exact mem_Icc.mpr ⟨segment_pos hn,by exact_mod_cast hq⟩

theorem harmonic_gcd (q : ℕ) :
    ∑ n ∈ Icc 1 q, (q.gcd n:ℝ) / n ≤ (q.divisors.card:ℝ) * (1 + log q) := by
  by_cases hq : q = 0
  · simp [hq]
  calc
    _ ≤ ∑ n ∈ Icc 1 q, ∑ d ∈ q.divisors, if d ∣ n then (d:ℝ)/n else 0 := by
      refine sum_le_sum fun n _ => ?_
      rw [← sum_filter]
      exact single_le_sum (f := fun d : ℕ => (d:ℝ)/n) (fun _ _ => by positivity)
        (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q n,hq⟩,Nat.gcd_dvd_right q n⟩)
    _ ≤ _ := by
      rw [sum_comm, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun d hd => by rw [← sum_filter]; exact divisor_row hd

def half (h : ZMod q) : ℝ := (q.gcd h.val:ℝ) / h.val

theorem half_sum (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, half h ≤ (q.divisors.card:ℝ) * (1 + log q) := by
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)),show half (0 : ZMod q) = 0 by simp [half],
    add_zero]
  refine le_trans ?_ (harmonic_gcd q)
  refine sum_le_sum_of_injOn ZMod.val (fun _ _ _ _ he => ZMod.val_injective q he) ?_
    (fun h _ => le_rfl) (fun _ _ _ => by positivity)
  intro k hk
  obtain ⟨h,hh,rfl⟩ := mem_image.mp hk
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero h).mpr (ne_of_mem_erase hh)),
    (ZMod.val_lt h).le⟩

theorem halves {h : ZMod q} (hh : h ≠ 0) {σ : ℝ} (hσ : σ ≤ 1) :
    Cut.weight h * (q.gcd h.val:ℝ)^σ ≤ half h + half (-h) := by
  let : NeZero h := ⟨hh⟩
  have hp := Cut.weight_pos h
  have he : (q.gcd h.val:ℝ)^σ ≤ q.gcd h.val :=
    (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.gcd_pos_of_pos_left h.val (NeZero.pos q)) hσ).trans_eq (rpow_one _)
  refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
  rw [half,half,ZMod.val_neg_of_ne_zero, Nat.gcd_self_sub_right (ZMod.val_lt h).le,
    Cut.weight,ite_eq_right hh,zmodFrequencyDistance,mul_comm,←div_eq_mul_inv]
  rcases min_choice h.val (q-h.val) with hm | hm
  · rw [hm]; exact le_add_of_nonneg_right (by positivity)
  · rw [hm]; exact le_add_of_nonneg_left (by positivity)

theorem weighted_mass (z : ZMod q) (l : ℕ) {σ : ℝ} (hσ : σ ≤ 1) :
    (∑ h ∈ Finset.univ.erase (0:ZMod q), ‖coef z l h‖ * (q.gcd h.val:ℝ)^σ) ≤
      2 * ((q.divisors.card:ℝ) * (1 + log q)) := by
  have hn : ∀ h : ZMod q, 0 ≤ half h := fun _ => by unfold half;positivity
  refine (sum_le_sum (fun h hh => (mul_le_mul_of_nonneg_right
    (coef_nonzero z l (ne_of_mem_erase hh)) (by positivity)).trans
      (halves (ne_of_mem_erase hh) hσ))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => add_nonneg (hn _) (hn _))).trans ?_
  rw [sum_add_distrib, show ∑ h : ZMod q, half (-h) = ∑ h : ZMod q, half h from
    Equiv.sum_comp (Equiv.neg _) half, two_mul]
  exact add_le_add (half_sum q) (half_sum q)

end Arc

end
end
end Sampling
