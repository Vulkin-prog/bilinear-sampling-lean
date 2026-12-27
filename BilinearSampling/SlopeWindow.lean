module

public import BilinearSampling.PackedLines
public import BilinearSampling.ModePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interval of integer arguments and its reduction to a finite field -/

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

def zone (N : ℝ) : Finset ℤ := Icc ⌈-(12*N)⌉ ⌊12*N⌋

theorem in_zone : n ∈ zone N ↔ |(n:ℝ)| ≤ 12*N := by
  rw [zone, mem_Icc, Int.ceil_le, Int.le_floor, abs_le]

theorem zone_window (N : ℝ) : Window (6*N) (zone N) := by
  constructor
  · intro x hx
    linarith [in_zone.mp hx]
  · intro x hx y hy z h g
    exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1.trans h,g.trans (mem_Icc.mp hy).2⟩

theorem zone_size (h : 1 ≤ N) : N ≤ ((zone N).card : ℝ) := by
  rw [zone,Int.card_Icc]
  have he : N ≤ ((⌊(12*N)⌋ + 1 - ⌈-(12*N)⌉:ℤ):ℝ) := by
    push_cast
    linarith [Int.lt_floor_add_one (12*N),Int.ceil_lt_add_one (-(12*N))]
  exact he.trans (by exact_mod_cast Int.self_le_toNat _)

structure Scales (N J Q : ℝ) : Prop where
  q : 1 ≤ Q
  j : 1 ≤ J
  eq : Q*J = N

namespace Scales

variable (h : Scales N J Q)
include h

theorem large : 1 ≤ N := h.eq ▸ one_le_mul_of_one_le_of_one_le h.q h.j

theorem qn : Q ≤ N := h.eq ▸ le_mul_of_one_le_right (zero_le_one.trans h.q) h.j

theorem jn : J ≤ N := h.eq ▸ le_mul_of_one_le_left (zero_le_one.trans h.j) h.q

theorem slope (ha : |(a:ℝ)| ≤ 5*J) : a ∈ zone N := in_zone.mpr (by linarith [h.large,h.jn])

theorem argument (ha : |(a:ℝ)| ≤ 5*J) (hn : |(n:ℝ)| ≤ 2*N)
    {r : ℕ} (hr : r ∈ segment Q (2*Q)) : n + a*r ∈ zone N := by
  have hq := zero_le_one.trans h.q
  have he := (mem_segment hq (by positivity)).mp hr
  rw [in_zone,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  refine (abs_add_le _ _).trans (add_le_add hn (show |(a:ℝ)*(r:ℝ)| ≤ 5*J*(2*Q) from ?_) |>.trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    exact mul_le_mul ha he.2 (by positivity) (by linarith [h.j])
  · linarith [h.eq]

theorem inj (hp : 60*N ≤ (P:ℝ)) : Set.InjOn (embed P) (zone N : Set ℤ) :=
  ((zone_window N).lift (by linarith [h.large]) (by linarith)).injOn

theorem slope_ne (hp : 60*N ≤ (P:ℝ)) (ha : |(a:ℝ)| ≤ 5*J)
    (hb : |(b:ℝ)| ≤ 5*J) (hne : a ≠ b) : (a:ZMod P) ≠ b :=
  fun he => hne (h.inj hp (h.slope ha) (h.slope hb) he)

theorem slope_nz (hp : 60*N ≤ (P:ℝ)) (ha : |(a:ℝ)| ≤ 5*J)
    (hne : a ≠ 0) : (a:ZMod P) ≠ 0 := by
  simpa only [Int.cast_zero] using h.slope_ne hp ha
    (by simpa using show 0 ≤ 5*J by linarith [h.j]) hne

end Scales

end Shift

end
end
end Sampling
