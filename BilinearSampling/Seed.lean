module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
Selected finite identities for inverse residue classes.
Brice Pouly. CC BY 4.0. Substantial assistance from OpenAI Codex (GPT-6).
Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
These statements do not formalize the estimates from the large sieve,
the Weil bound, the minimization, or the complete analytic theorem.
-/

@[expose] public section
namespace Sampling
open Finset
open scoped ComplexConjugate
noncomputable section

section Adjoints
variable {ι κ : Type*}

/-- Unnormalized finite kernel pairing, linear in the first factor. -/
theorem kernel_pairing (s : Finset ι) (t : Finset κ)
    (K : κ → ι → ℂ) (F : ι → ℂ) (Y : κ → ℂ) :
    ∑ y ∈ t, (∑ n ∈ s, K y n * F n) * conj (Y y) =
      ∑ n ∈ s, F n * conj (∑ y ∈ t, conj (K y n) * Y y) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp only [map_sum, map_mul, starRingEnd_apply, star_star, mul_sum]
  apply sum_congr rfl
  intro y _
  ring

/-- Kernel of a residue sum with coefficient c = 1/J. -/
def cls [DecidableEq κ] (u : ι → κ) (c : ℝ) (n : ι) (y : κ) : ℂ :=
  if u n = y then (c : ℂ) else 0

theorem residue_adj [DecidableEq κ] (u : ι → κ) (s : Finset ι) (t : Finset κ)
    (c : ℝ) (F : ι → ℂ) (Y : κ → ℂ) (h : ∀ n ∈ s, u n ∈ t) :
    ∑ y ∈ t, (∑ n ∈ s, cls u c n y * F n) * conj (Y y) =
      (c : ℂ) * ∑ n ∈ s, F n * conj (Y (u n)) := by
  rw [kernel_pairing, mul_sum]
  apply sum_congr rfl
  intro n hn
  have ha : ∑ y ∈ t, conj (cls u c n y) * Y y = (c : ℂ) * Y (u n) := by
    rw [sum_eq_single (u n)]
    · simp [cls]
    · intro z _ hne
      simp [cls, Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (h n hn))
  rw [ha]
  simp only [map_mul, Complex.conj_ofReal]
  ring

theorem symmetric_kernel (s : Finset ι) (K : ι → ι → ℂ)
    (hk : ∀ n m, conj (K n m) = K m n) (F Y : ι → ℂ) :
    ∑ n ∈ s, (∑ m ∈ s, K n m * F m) * conj (Y n) =
      ∑ m ∈ s, F m * conj (∑ n ∈ s, K m n * Y n) := by
  rw [kernel_pairing]
  simp_rw [hk]

theorem normalization (Q J N : ℝ) (hq : Q ≠ 0) (hj : J ≠ 0)
    (hn : N = Q * J) : N / (Q^2 * J) = 1 / Q := by
  rw [hn]
  field_simp

theorem sampling_density (Q M H : ℝ) (hq : Q ≠ 0) (hm : M ≠ 0)
    (hh : H = Q / M) : H / Q^2 = 1 / (Q*M) := by
  rw [hh]
  field_simp

end Adjoints

section Deleted
variable {ι : Type*} [DecidableEq ι]

/-- At one point in the class, deleting that point is erasure. -/
theorem leave_one_out (s : Finset ι) (n : ι) (hn : n ∈ s)
    (F : ι → ℂ) (c : ℂ) :
    c * (∑ m ∈ s, F m) - c * F n = c * ∑ m ∈ s.erase n, F m := by
  rw [← sum_erase_add _ _ hn]
  ring

/-- The factor left at the origin has a positive sign. -/
theorem deleted_row (s : Finset ι) (n : ι) (F B : ι → ℂ)
    (c v : ℂ) :
    c * (∑ m ∈ s.erase n, B m * (v - c * F m)) =
       (c * ∑ m ∈ s.erase n, B m) * (v - c * F n)
       - c * (c * ∑ m ∈ s.erase n, B m * F m)
       + c * (c * ∑ m ∈ s.erase n, B m) * F n := by
  have h (m : ι) : B m * (v - c * F m) = B m * v - c * (B m * F m) := by ring
  simp_rw [h, sum_sub_distrib, ← sum_mul, ← mul_sum]
  ring

theorem nonnegative_diagonal (s : Finset ι) (n : ι) (B : ι → ℝ)
    (hB : ∀ m, 0 ≤ B m) (c : ℝ) :
    0 ≤ c * (c * ∑ m ∈ s.erase n, B m) := by
  rw [← mul_assoc]
  exact mul_nonneg (mul_self_nonneg c) (sum_nonneg fun m _ => hB m)

/-- Symmetry of the erased summation. The first variation of the
subtracted local sum of squares is read with the two roles interchanged. -/
theorem erase_symmetric (s : Finset ι) (A B : ι → ℝ) :
    ∑ n ∈ s, B n * (∑ m ∈ s.erase n, A m) =
      ∑ n ∈ s, A n * (∑ m ∈ s.erase n, B m) := by
  calc
    _ = ∑ n ∈ s, B n * ((∑ m ∈ s, A m) - A n) := by
      apply sum_congr rfl
      intro n hn
      rw [sum_erase_eq_sub hn]
    _ = ∑ n ∈ s, A n * ((∑ m ∈ s, B m) - B n) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [mul_comm (∑ n ∈ s, B n)]
      congr 1
      apply sum_congr rfl
      intro n _
      ring
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      rw [sum_erase_eq_sub hn]

/-- Subtraction of the diagonal cancels the last term of deleted_row. -/
theorem penalty_cancellation (s : Finset ι) (n : ι) (F B : ι → ℂ)
    (c v : ℂ) :
    c * (∑ m ∈ s.erase n, B m * (v - c * F m))
       - c * (c * ∑ m ∈ s.erase n, B m) * F n =
      (c * ∑ m ∈ s.erase n, B m) * (v - c * F n)
       - c * (c * ∑ m ∈ s.erase n, B m * F m) := by
  rw [deleted_row]
  ring

theorem disjoint_gradient (s : Finset ι) (n : ι) (F B : ι → ℂ)
    (c v : ℂ) (h : ∀ m, B m * F m = 0) :
    c * (∑ m ∈ s.erase n, B m * (v - c * F m))
       - c * (c * ∑ m ∈ s.erase n, B m) * F n =
      (c * ∑ m ∈ s.erase n, B m) * (v - c * F n) := by
  rw [penalty_cancellation]
  simp [h]

end Deleted

section Dual
variable {ι : Type*}

theorem truncate_pairing (s : Finset ι) (h : ι → ℂ) (P : ι → Prop)
    [DecidablePred P] :
    ∑ n ∈ s, (if P n then h n else 0) * conj (h n) =
    ∑ n ∈ s, (if P n then h n else 0) *
      conj (if P n then h n else 0) := by
  apply sum_congr rfl
  intro n _
  split <;> simp

theorem strip_origin (P Z F f c : ℂ) :
    (P - c * F) * (Z - c * f) =
     P*Z - c*F*(Z - c*f) - c*f*P := by ring

/-- Entire expansion in one residue class, including the two origin terms.
Here c is 1/J, p and z refer to the variables with the origin removed. -/
theorem dual_expansion (p z F f : ℂ) (c : ℝ) :
    let P := p + (c : ℂ) * F
    let Z := z + (c : ℂ) * f
    P * conj P * Z =
       p * conj p * z + (c : ℂ)*f*(P * conj P)
       + (c : ℂ)*(F * conj p + conj F * p)*z
       + (c : ℂ)^2 * F * conj F * z := by
  dsimp only
  simp only [map_add, map_mul, Complex.conj_ofReal]
  ring

theorem complex_pair (u v : ℂ) :
    u * conj v + conj u * v = 2 * ((u * conj v).re : ℂ) := by
  apply Complex.ext <;> simp <;> ring

/-- One step of the real first variation of the squared modulus. -/
theorem norm_variation (z w : ℂ) (t : ℝ) :
    Complex.normSq (z + (t : ℂ) * w) =
      Complex.normSq z + 2*t*(w*conj z).re + t^2 * Complex.normSq w := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem absorb_sqrt (X Y R : ℝ) (h : X^2 ≤ Y*X + R) : X^2 ≤ Y^2+2*R := by
  nlinarith [sq_nonneg (X-Y)]

/-- Middle range in the two-colour argument, with an explicit multiplier C.
Here L is H/J^2 and b is 1/J. -/
theorem middle_range (u L b C : ℝ) (hu : 0 < u) (hU : u ≤ 1) (hL : 0 ≤ L)
    (hc : 0 ≤ C) (h0 : b+L ≤ u) (h : u^4 ≤ C*L*(u+b+u^2+L)) :
    u^3 ≤ 3*C*L := by
  have a : u+b+u^2+L ≤ 3*u := by nlinarith
  apply le_of_mul_le_mul_right _ hu
  calc
    u^3*u = u^4 := by ring
    _ ≤ _ := h
    _ ≤ C*L*(3*u) := mul_le_mul_of_nonneg_left a (mul_nonneg hc hL)
    _ = _ := by ring

theorem upper_range (u L b C : ℝ) (hu : 1 ≤ u) (hL : 0 ≤ L) (hl : L ≤ 1)
    (hb : b ≤ 1) (hc : 0 ≤ C) (h : u^4 ≤ C*L*(u+b+u^2+L)) :
    u^2 ≤ 4*C*L := by
  have a : u+b+u^2+L ≤ 4*u^2 := by nlinarith
  apply le_of_mul_le_mul_right _ (by nlinarith : 0 < u^2)
  calc
    u^2*u^2 = u^4 := by ring
    _ ≤ _ := h
    _ ≤ C*L*(4*u^2) := mul_le_mul_of_nonneg_left a (mul_nonneg hc hL)
    _ = _ := by ring

/-- Scalar conclusion of the normalized three-colour estimate. The two
analytic inputs are represented only by inequalities in hypotheses. -/
theorem normalized_witness (S E B : ℝ) (hs : 0 ≤ S)
    (he : S^2 ≤ E) (hh : S*E^3 ≤ B) :
    S^7 ≤ B := by
  calc
    S^7 = S*(S^2)^3 := by ring
    _ ≤ S*E^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg S) he 3) hs
    _ ≤ _ := hh

/-- Restricting a Hermitian finite kernel to a support and subtracting a
real multiplication operator preserves Hermitian symmetry. -/
theorem restricted_kernel [DecidableEq ι] (A : ι → ι → ℂ)
    (hA : ∀ n m, conj (A n m) = A m n) (D : ι → ℝ)
    (P : ι → Prop) [DecidablePred P] (n m : ι) :
    conj (if P n ∧ P m then A n m - (if n = m then (D n : ℂ) else 0) else 0) =
      (if P m ∧ P n then A m n - (if m = n then (D m : ℂ) else 0) else 0) := by
  by_cases he : n = m
  · subst m
    by_cases hn : P n <;> simp [hn, hA]
  · by_cases hn : P n <;> by_cases hm : P m <;> simp [hn, hm, he, Ne.symm he, hA]

theorem affine_pair (K : Type*) [Field K] (x y a b : K) (h : x ≠ y) :
    let u := (a-b)/(x-y)
    let v := a-u*x
    u*x+v = a ∧ u*y+v = b := by
  dsimp only
  constructor
  · ring
  · have hh : x-y ≠ 0 := sub_ne_zero.mpr h
    field_simp
    ring

theorem direction (K : Type*) [Field K] (b : K) (hb : b ≠ 0) (x r h : K) :
    (x+h) + b * (r-h/b) = x+b*r := by
  field_simp
  ring

/-- For distinct nonzero slopes, the two surviving arguments
at the second Cauchy step differ by a nonzero multiple of the first step. -/
theorem different_slopes (K : Type*) [Field K] (b d : K)
    (hb : b ≠ 0) (hd : d ≠ b) (x r h : K) :
    (1 - d/b) ≠ 0 ∧
     (x+h) + d * (r-h/b) = x+d*r+(1-d/b)*h := by
  constructor
  · intro hn
    exact hd ((div_eq_one_iff_eq hb).mp (sub_eq_zero.mp hn).symm)
  · field_simp
    ring

theorem full_length_range (β θ : ℝ) (hb : 3*θ < β)
    (hc : 224*β < 1/2+225*θ) :
    θ < 1/894 ∧ (β+θ) < 2*(β-θ) ∧ 224*(β-θ) < 1/2+θ := by
  constructor
  · linarith
  constructor <;> linarith

/-- The polar exponent at the exceptional points absorbs the crude
uniform bound there. Only the displayed inequalities are hypotheses. -/
theorem penalty_power (J H : ℝ) (hj : 0 < J) (hh : 0 ≤ H) (hu : H ≤ J^2) :
    H^2 / J^7 ≤ 1 / J^3 := by
  have hb : H^2 ≤ J^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by nlinarith : 0 ≤ J^2+H)]
  calc
    _ ≤ J^4 / J^7 := div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

theorem example_parameters (β θ : ℝ) (hb : β = 1/299) (ht : θ = 1/900) :
    0 < 3*θ ∧ 3*θ < β ∧ 224*β < 1/2+225*θ := by
  rw [hb, ht]
  norm_num

theorem second_full_length_range (β θ : ℝ) (hb : 2*θ < β)
    (hc : 1472*β < 1/2+1473*θ) :
    θ < 1/2942 ∧ (β+θ) < 3*(β-θ) ∧ 1472*(β-θ) < 1/2+θ := by
  constructor
  · linarith
  constructor <;> linarith

theorem second_example (β θ : ℝ) (hb : β = 1/1800) (ht : θ = 1/4000) :
    0 < 2*θ ∧ 2*θ < β ∧ β < 3*θ ∧ 1472*β < 1/2+1473*θ ∧
      3*θ-β = 7/36000 ∧ 4*θ-2*β = -1/9000 := by
  rw [hb, ht]
  norm_num

/-- An elementary calculation of the nonempty interval of exponents for
the shorter pieces of the long sum. -/
theorem first_range (β θ : ℝ) (ht : 0 < θ) :
    (3*θ < β ∧ 224*β + 222*θ < 1) ↔
      (∃ j : ℝ, (β+θ)/2 < j ∧ j < β-θ ∧ 224*j < 1/2+θ ∧ β-θ-j < 2*j) := by
  constructor
  · rintro ⟨hb,hc⟩
    let j := ((β+θ)/2 + min (β-θ) ((1/2+θ)/224))/2
    have hu : (β+θ)/2 < β-θ := by linarith
    have hv : (β+θ)/2 < (1/2+θ)/224 := by linarith
    have lo := lt_min hu hv
    refine ⟨j, ?_, ?_, ?_, ?_⟩
    all_goals dsimp [j]
    all_goals linarith [min_le_left (β-θ) ((1/2+θ)/224),
      min_le_right (β-θ) ((1/2+θ)/224)]
  · rintro ⟨j,h1,h2,h3,_⟩
    constructor <;> linarith

theorem second_range (β θ : ℝ) (ht : 0 < θ) :
    (2*θ < β ∧ 1472*β + 1469*θ < 3/2) ↔
      (∃ j : ℝ, (β+θ)/3 < j ∧ j < β-θ ∧ 1472*j < 1/2+θ ∧ β-θ-j < 2*j) := by
  constructor
  · rintro ⟨hb,hc⟩
    let j := ((β+θ)/3 + min (β-θ) ((1/2+θ)/1472))/2
    have hu : (β+θ)/3 < β-θ := by linarith
    have hv : (β+θ)/3 < (1/2+θ)/1472 := by linarith
    have lo := lt_min hu hv
    refine ⟨j, ?_, ?_, ?_, ?_⟩
    all_goals dsimp [j]
    all_goals linarith [min_le_left (β-θ) ((1/2+θ)/1472),
      min_le_right (β-θ) ((1/2+θ)/1472)]
  · rintro ⟨j,h1,h2,h3,_⟩
    constructor <;> linarith

theorem splitting_example (β θ : ℝ) (hb : β = 1/250) (ht : θ = 1/3000) :
    0 < 3*θ ∧ 3*θ < β ∧ 224*β + 222*θ = 97/100 ∧ 1/2+225*θ < 224*β := by
  rw [hb, ht]
  norm_num

end Dual
end
end Sampling

end
