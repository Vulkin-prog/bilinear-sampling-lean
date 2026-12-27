module

public import BilinearSampling.ArcCost
public import BilinearSampling.CubeTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Embedding a translated integer interval in a cyclic group -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Arc

variable {q l d h m : ℕ} [NeZero q] {u : ℤ}

def block (u : ℤ) (l : ℕ) := Finset.Ico u (u+l)

def embed (q : ℕ) := Int.castAddHom (ZMod q)

@[simp] theorem embed_int (q : ℕ) (u : ℤ) : embed q u = u := rfl

theorem mem_block {n : ℤ} : n ∈ block u l ↔ u ≤ n ∧ n < u+l := mem_Ico

omit [NeZero q] in
theorem reflects (hl : 2*l ≤ q) (u : ℤ) :
    ReflectsPairSums (embed q) (block u l) := by
  intro a ha b hb c hc d hd he
  rw [← map_add, ← map_add, embed_int, embed_int, ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  simp only [mem_coe,mem_block] at ha hb hc hd
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega))).symm

theorem count_sum (q : ℕ) [NeZero q] (u : ℤ) (l : ℕ) (x : ZMod q) :
    count (↑u) l x = ∑ n ∈ block u l, if embed q n = x then 1 else 0 := by
  rw [block, Int.Ico_eq_finset_map, sum_map]
  simp [count]

theorem lift_eq (hl : 2*l ≤ q) (u : ℤ) (V : ZMod q → ℂ) :
    imageExtension (embed q) (block u l) (fun n => V n) =
      fun x => count (↑u) l x * V x := by
  funext x
  rw [count_sum]
  by_cases hx : x ∈ embed q '' (block u l : Set ℤ)
  · obtain ⟨n,hn,rfl⟩ := hx
    have hi := (reflects hl u).injOn
    rw [imageExtension_apply hi _ hn, sum_eq_single_of_mem n hn]
    · simp
    · intro m hm he
      rw [ite_eq_right (fun h => he (hi hm hn h))]
  · rw [imageExtension_eq_zero _ hx, sum_eq_zero, zero_mul]
    exact fun n hn => ite_eq_right (fun h => hx ⟨n,hn,h⟩)

theorem cut_norm (k : ℕ) (z : ZMod q) (hl : l ≤ q) (V : ZMod q → ℂ) :
    gowersNorm (k+2) (fun x => count z l x * V x) ≤ fee q * gowersNorm (k+2) V := by
  let F (h x : ZMod q) := coef z l h * (mode h x * V x)
  have he : (fun x => count z l x * V x) = fun x => ∑ h, F h x := by
    funext x
    simp only [inversion, sum_mul, mul_assoc, F]
  rw [he]
  refine (gowersNorm_sum (k+1) F).trans ?_
  have h (h : ZMod q) : gowersNorm (k+2) (F h) = ‖coef z l h‖ * gowersNorm (k+2) V := by
    rw [show F h = fun x => coef z l h * (mode h x * V x) by rfl,
      gowersNorm_const_mul, gowersNorm_mul_character k (mode h) V (mode_add h) (mode_norm h)]
  simp_rw [h]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (mass z hl) (gowersNorm_nonneg _ _)

end Arc

end
end
end Sampling
