module

public import BilinearSampling.WindowPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform separation of the modulus dependence of low frequencies -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Expansion

open Shift GridRows Repeated Spectrum
open Arc (Window)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G V W : ℤ → ℂ} {I U E : Finset ℤ} {s : Finset ℕ} {A B : ℕ → ℂ}
  {X Y : Column} {α : Type*}

variable {p : Plan}

variable {x y z c i : ℤ}

def coin (N : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (d v : ℕ) :=
  hat s A ((v:ℝ)/d) / (N:ℂ)

def select (Q : ℝ) (d q : ℕ) : ℂ := if d ∣ q then (Q:ℂ)/q else 0

theorem coin_sum (h : GridRows.Range N J Q M) (hs : Span N s) (A : ℕ → ℂ) :
    ∑ d ∈ upto J, ∑ v ∈ units d, ‖coin N s A d v‖ ≤ 6 * J * √(power N s A) := by
  simp only [coin,norm_div,Complex.norm_real,Real.norm_of_nonneg h.np.le]
  exact lone h.large hs h.jp.le h.sq A

theorem select_one (hq : 0 ≤ Q) (d : ℕ) (i : Moduli Q) :
    ‖select Q d (num i)‖ ≤ 1 := by
  unfold select
  split_ifs
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hq,Complex.norm_natCast]
    exact div_le_one_of_le₀ (num_range hq i).1.le (Nat.cast_nonneg _)
  · simp

theorem low_eq (hj : 0 ≤ J) (hq : 0 < q) :
    Spectrum.low q J = (upto J).filter (fun d => d ∣ q) := by
  ext d
  rw [Spectrum.low,mem_filter,mem_filter,mem_upto hj]
  exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1,h.2⟩,(Nat.mem_divisors.mp h.1).1⟩,
    fun h => ⟨Nat.mem_divisors.mpr ⟨h.2,hq.ne'⟩,h.1.2⟩⟩

theorem cell_at [NeZero q] (J : ℝ) (m n : ℕ) :
    cell (Spectrum.low q J) (m:ZMod q).val n = cell (Spectrum.low q J) m n :=
  sum_congr rfl fun _ hd =>
    Spectrum.translate (ZMod.natCast_zmod_val (m:ZMod q))
      (Nat.mem_divisors.mp (low_sub q J hd)).1 n

theorem projection (h : GridRows.Range N J Q M) (s : Finset ℕ) (A : ℕ → ℂ)
    (i : Moduli Q) (m : ℕ) :
    projected Q J s A i m = ∑ d ∈ upto J, ∑ v ∈ units d,
      coin N s A d v * phase (((v:ℝ)/d)*m) * select Q d (num i) := by
  have hp := h.qp
  have hj := h.jp
  have hq : (0:ℂ) ≠ num i := (Nat.cast_ne_zero.mpr (NeZero.ne _)).symm
  rw [projected,rows,proj,band_row (low_sub ..)]
  simp only [cell_at]
  rw [← cell_wave (denominators (low_sub ..)),Spectrum.wave,low_eq hj.le (NeZero.pos _),
    sum_filter,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ num i
  · rw [ite_eq_left hd,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [coin,select,ite_eq_left hd,mul_comm (m:ℝ),← h.eq,Complex.ofReal_mul]
    have hQ : (Q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hJ : (J:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj.ne'
    field_simp
  · simp [hd,select]

end Expansion

end
end
end Sampling
