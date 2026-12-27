module

public import BilinearSampling.PairBlocks
public import BilinearSampling.GradientLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Zero extension and all translations meeting the long interval -/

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

def domain (s : Finset ℕ) := s.image (fun m : ℕ => (m:ℤ))

def zeroExt (s : Finset ℕ) (A : ℕ → ℂ) (z : ℤ) := if z ∈ domain s then A z.toNat else 0

def Interval (s : Finset ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k, i ≤ k → k ≤ j → k ∈ s

def turns (J : ℝ) := Icc (-⌊5*J⌋) ⌊5*J⌋

def jumps (J : ℝ) := (turns J).erase 0

theorem mem_domain : z ∈ domain s ↔ 0 ≤ z ∧ z.toNat ∈ s := by
  rw [domain,mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨by omega,by simpa using hn⟩
  · exact fun hz => ⟨_,hz.2,Int.toNat_of_nonneg hz.1⟩

theorem cast_domain (hz : z ∈ domain s) : (z.toNat:ℤ) = z :=
  Int.toNat_of_nonneg (mem_domain.mp hz).1

theorem zeroExt_at (hn : n ∈ s) (A : ℕ → ℂ) : zeroExt s A n = A n := by
  simp [zeroExt,mem_domain,hn]

theorem Interval.cut (hi : Interval s) (hu : Window N I) (t : ℤ) :
    Window N (I.filter fun z => z+t ∈ domain s) := by
  refine ⟨fun _ h => hu.size _ (mem_filter.mp h).1,?_⟩
  intro x hx y hy z h1 h2
  obtain ⟨hxi,hxs⟩ := mem_filter.mp hx
  obtain ⟨hyi,hys⟩ := mem_filter.mp hy
  obtain ⟨hp,hx'⟩ := mem_domain.mp hxs
  obtain ⟨_,hy'⟩ := mem_domain.mp hys
  exact mem_filter.mpr ⟨hu.between _ hxi _ hyi _ h1 h2,
    mem_domain.mpr ⟨by omega,hi _ hx' _ hy' _ (by omega) (by omega)⟩⟩

theorem mem_turns : i ∈ turns J ↔ |(i:ℝ)| ≤ 5*J := by
  rw [turns,mem_Icc,neg_le,
    Int.le_floor,Int.le_floor,Int.cast_neg,abs_le,neg_le (a := 5*J)]

theorem zero_turn (hj : 0 ≤ J) : 0 ∈ turns J := mem_turns.mpr (by simp [hj])

theorem turn_count (hj : 1 ≤ J) : ((turns J).card:ℝ) ≤ 11*J := by
  have hp : (0:ℤ) ≤ ⌊5*J⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [turns,Int.card_Icc,← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (5*J)]

theorem jump_count (hj : 1 ≤ J) : ((jumps J).card:ℝ) ≤ 11*J :=
  (Nat.cast_le.mpr (card_le_card (erase_subset ..))).trans (turn_count hj)

theorem jump_slope (hi : i ∈ jumps J) : Slope J i :=
  ⟨(mem_erase.mp hi).1,mem_turns.mp (mem_erase.mp hi).2⟩

def Aligned (J : ℝ) (s : Finset ℕ) (q : ℕ) (c z : ℤ) :=
  ∀ m ∈ s, |(m:ℝ)-z-c*q| ≤ 5*J*q

theorem inner_align (h : GridRows.Range N J Q M) (hs : Span N s)
    (i : Moduli Q) (hn : n ∈ s) : Aligned J s (num i) 0 n := by
  intro m hm
  rw [Int.cast_zero,zero_mul,sub_zero,Int.cast_natCast,abs_le]
  constructor <;> linarith [hs.dist hm hn,hs.dist hn hm,h.size i,h.np]

theorem outer_align (h : GridRows.Range N J Q M) (hs : Span N s)
    (i : Moduli Q) (hu : Window N I) :
    ∃ c : ℤ, ∀ z ∈ I, Aligned J s (num i) c z := by
  obtain ⟨a,ha⟩ := hs
  have hp : (0:ℝ) < num i := Nat.cast_pos.mpr (NeZero.pos _)
  let c := ⌊(a:ℝ) / num i⌋
  have hl : (c:ℝ) * num i ≤ a := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hr : (a:ℝ) < ((c:ℝ)+1) * num i := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨c,fun z hz m hm => ?_⟩
  have he := abs_le.mp (hu.size z hz)
  have ha' : (a:ℝ) ≤ m := Nat.cast_le.mpr (ha m hm).1
  rw [abs_le]
  constructor <;> linarith [(ha m hm).2,h.cap i,h.size i,h.np]

end Expansion

end
end
end Sampling
