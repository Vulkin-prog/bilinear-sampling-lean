module

public import BilinearSampling.CubeSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The literal interval pulse and its unique integer representative -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Arc

open PrimeVariance Poles

variable {q l m : ℕ} [NeZero q] {N : ℝ} {s : Finset ℤ}

/-- The integer points of any subinterval of [-2N,2N], including the empty one. -/
structure Window (N : ℝ) (s : Finset ℤ) : Prop where
  size : ∀ x ∈ s, |(x:ℝ)| ≤ 2*N
  between : ∀ x ∈ s, ∀ y ∈ s, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ s

theorem Window.eq_block (hs : Window N s) (hN : 1 ≤ N) :
    ∃ (u : ℤ) (l : ℕ), s = block u l ∧ (l:ℝ) ≤ 5*N := by
  rcases s.eq_empty_or_nonempty with h|h
  · exact ⟨0,0,by simp [block,h],by simp;linarith⟩
  let u := s.min' h
  let v := s.max' h
  have hu : u ∈ s := min'_mem s h
  have hv : v ∈ s := max'_mem s h
  have huv : u ≤ v := min'_le _ v hv
  refine ⟨u,(v+1-u).toNat,?_,?_⟩
  · ext n
    rw [mem_block]
    exact ⟨fun hn => ⟨min'_le _ n hn,by have : n ≤ v := le_max' s n hn; omega⟩,
      fun hn => hs.between u hu v hv n hn.1 (by omega)⟩
  · have hh : (((v+1-u).toNat:ℕ):ℝ) = (v:ℝ)+1-u := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ v+1-u))
    rw [hh]
    linarith [(abs_le.mp (hs.size _ hu)).1,(abs_le.mp (hs.size _ hv)).2]

def K (m : ℕ) (s : Finset ℤ) (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ) :=
  imageExtension (embed m) s fun n =>
    phase (ξ * n) * if IsUnit (n : ZMod q) then
      ZMod.stdAddChar ((h:ZMod q) * a.val * (n:ZMod q)⁻¹) else 0

theorem K_eq (m : ℕ) (u : ℤ) (l : ℕ) (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ) :
    K m (block u l) a h ξ = packet m u l a h ξ := by
  unfold K packet patch
  congr 1
  funext n
  by_cases hn : IsUnit (n : ZMod q)
  · have he : Ring.inverse (n:ZMod q) = (n:ZMod q)⁻¹ := by
      simpa only [IsUnit.unit_spec,ZMod.inv_coe_unit] using
        (Ring.inverse_unit hn.unit).trans (ZMod.inv_coe_unit hn.unit).symm
    simp [pulse, hn, he]
  · simp [pulse,hn]

theorem Window.lift (hs : Window N s) (hN : 1 ≤ N) (hm : 10*N ≤ (m:ℝ)) :
    ReflectsPairSums (embed m) (s:Set ℤ) := by
  obtain ⟨u,l,rfl,hl⟩ := hs.eq_block hN
  exact reflects (by exact_mod_cast (show (2:ℝ)*l ≤ m by linarith)) u

theorem Window.K_value (hs : Window N s) (hN : 1 ≤ N) (hm : 10*N ≤ (m:ℝ))
    (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ) {n : ℤ} (hn : n ∈ s) :
    K m s a h ξ n = phase (ξ*n) * if IsUnit (n : ZMod q) then
      ZMod.stdAddChar ((h:ZMod q)*a.val*(n:ZMod q)⁻¹) else 0 :=
  imageExtension_apply (hs.lift hN hm).injOn _ hn

theorem K_off (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ)
    {x : ZMod m} (hx : x ∉ embed m '' (s:Set ℤ)) : K m s a h ξ x = 0 :=
  imageExtension_eq_zero _ hx

end Arc

end
end
end Sampling
