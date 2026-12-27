module

public import BilinearSampling.IntervalMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single Fourier modulus for all subintervals of a translated support -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Maximal

open GridRows Spectrum Expansion
open FreeNumerator (box)
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

def width (N : ℝ) := ⌊N⌋₊+1

instance (N : ℝ) : NeZero (width N) := ⟨Nat.succ_ne_zero _⟩

theorem width_le (hn : 2 ≤ N) : (width N:ℝ) ≤ N^4 := by
  have h1 : 0 ≤ N := by linarith
  rw [width,Nat.cast_add,Nat.cast_one]
  have he : N^2 ≤ N^4 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [Nat.floor_le h1]

theorem width_gap {a b : ℕ} (hs : Span N s) (ha : a ∈ s) (hb : b ∈ s) :
    b - a < width N := by
  obtain ⟨c,hc⟩ := hs
  have h1 := (hc a ha).1
  have h2 := (hc b hb).2
  have hb' : (b:ℝ) ≤ a + N :=
    h2.trans (add_le_add (Nat.cast_le.mpr h1) le_rfl)
  unfold width
  rcases le_total a b with h|h
  · exact Nat.lt_succ_of_le (Nat.le_floor (by rw [Nat.cast_sub h];linarith))
  · omega

theorem injective {a b : ℕ} (hs : Span N s) (ha : a ∈ s) (hb : b ∈ s)
    (he : (a:ZMod (width N)) = b) : a = b := by
  have ht := (ZMod.natCast_eq_natCast_iff a b _).mp he
  let c := min a b
  have hca : c ≤ a := min_le_left ..
  have hcb : c ≤ b := min_le_right ..
  have hc : c ∈ s := by rcases min_choice a b with h|h <;> rw [show c = _ from h] <;> assumption
  have hd : a-c ≡ b-c [MOD width N] := Nat.ModEq.add_left_cancel' c
    (by rw [Nat.add_sub_of_le hca,Nat.add_sub_of_le hcb];exact ht)
  have := hd.eq_of_lt_of_lt (width_gap hs hc ha) (width_gap hs hc hb)
  omega

theorem arc_subinterval (hs : Span N s) (ht : t ∈ cuts s) :
    ∃ (z : ZMod (width N)) (l : ℕ), l ≤ width N ∧
      ∀ n ∈ s, Arc.count z l n = if n ∈ t then 1 else 0 := by
  obtain ⟨hsub,hi⟩ := mem_cuts.mp ht
  rcases t.eq_empty_or_nonempty with h|h
  · subst t
    exact ⟨0,0,Nat.zero_le _,fun _ _ => by simp [Arc.count]⟩
  let a := t.min' h
  let b := t.max' h
  have ha : a ∈ t := min'_mem _ _
  have hb : b ∈ t := max'_mem _ _
  have hl := width_gap hs (hsub ha) (hsub hb)
  have hj (j : ℕ) (hj : j ∈ range (b-a+1)) : a+j ∈ t := by
    have := min'_le t b hb
    change a ≤ b at this
    apply hi _ ha _ hb _ (by omega)
    rw [mem_range] at hj
    omega
  refine ⟨(a:ZMod (width N)),b-a+1,hl,fun n hn => ?_⟩
  have he (j : ℕ) (hh : j ∈ range (b-a+1)) :
      (a:ZMod (width N)) + j = n ↔ a+j = n := by
    rw [← Nat.cast_add]
    exact ⟨injective hs (hsub (hj j hh)) hn,fun h => by rw [h]⟩
  unfold Arc.count
  by_cases hv : n ∈ t
  · have h1 : a ≤ n := min'_le _ _ hv
    have h2 : n ≤ b := le_max' _ _ hv
    have hu : n-a ∈ range (b-a+1) := mem_range.mpr (by omega)
    rw [ite_eq_left hv,sum_eq_single_of_mem (n-a) hu,ite_eq_left ((he _ hu).mpr (by omega))]
    exact fun j hh hn' => ite_eq_right (fun h => hn' (by have := (he _ hh).mp h; omega))
  · rw [ite_eq_right hv]
    exact sum_eq_zero fun j hh => ite_eq_right fun h => hv ((he j hh).mp h ▸ hj j hh)

end Maximal

end
end
end Sampling
