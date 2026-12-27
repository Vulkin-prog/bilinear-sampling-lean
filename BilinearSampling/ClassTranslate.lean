module

public import BilinearSampling.IntegerTranslate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact translated formulas for the row and its punctured version -/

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

variable [NeZero q]

theorem Aligned.turn (h : Aligned J s q c z) {m : ℕ} (hm : m ∈ s)
    (hi : (m:ℤ)-z = q*i) : i-c ∈ turns J := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (m:ℝ) - z = q*(i:ℝ) := by exact_mod_cast hi
  rw [mem_turns,← mul_le_mul_iff_left₀ hp,← abs_of_pos hp,← abs_mul]
  have hc : (↑(i-c):ℝ)*q = (m:ℝ)-z-c*q := by push_cast;rw [he]; ring
  rw [hc,abs_of_pos hp]
  exact h m hm

theorem Aligned.row (h : Aligned J s q c z) (A : ℕ → ℂ) :
    Sampling.row q J s A z = (J:ℂ)⁻¹ *
      ∑ i ∈ turns J, zeroExt s A (z+(c+i)*q) := by
  let f := fun i : ℤ => z+(c+i)*q
  have he : (∑ i ∈ turns J, zeroExt s A (f i)) =
      ∑ i ∈ turns J with f i ∈ domain s, A (f i).toNat := by rw [sum_filter]; rfl
  change _ = (J:ℂ)⁻¹ * ∑ i ∈ turns J, zeroExt s A (f i)
  rw [he,Sampling.row]
  congr 1
  symm
  refine sum_bij (fun i _ => (f i).toNat) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have hu := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨(mem_domain.mp hu).2,?_⟩
    rw [← Int.cast_natCast,cast_domain hu]
    simp [f]
  · intro i hi j hj hij
    have he' : f i = f j := by
      rw [← cast_domain (mem_filter.mp hi).2,← cast_domain (mem_filter.mp hj).2,hij]
    have hp : (q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
    exact add_left_cancel (mul_right_cancel₀ hp (add_left_cancel he'))
  · intro m hm
    obtain ⟨hm',hz⟩ := mem_filter.mp hm
    obtain ⟨i,hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z (m:ℤ) q).mp (by
      rw [Int.cast_natCast];exact hz)
    have hu : f (i-c) = m := by unfold f;rw [add_sub_cancel, mul_comm,← hi];ring
    exact ⟨i-c,mem_filter.mpr ⟨h.turn hm' hi,by rw [hu]; exact mem_image_of_mem _ hm'⟩,
      by rw [hu,Int.toNat_natCast]⟩

theorem off_translate (h : GridRows.Range N J Q M) (hs : Span N s)
    (i : Moduli Q) (hn : n ∈ s) (A : ℕ → ℂ) :
    off (num i) J s A n = (J:ℂ)⁻¹ *
      ∑ a ∈ jumps J, zeroExt s A ((n:ℤ)+a*(num i)) := by
  have he := (inner_align h hs i hn).row A
  rw [Int.cast_natCast,row_off hn,← sum_erase_add _ _ (zero_turn h.jp.le),mul_add] at he
  simp only [zero_add,zero_mul,add_zero,zeroExt_at hn,← div_eq_inv_mul] at he
  rw [← div_eq_inv_mul]
  exact add_right_cancel he

end Expansion

end
end
end Sampling
