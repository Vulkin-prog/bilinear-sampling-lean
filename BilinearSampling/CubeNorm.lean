module

public import BilinearSampling.CubeDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Gowers seminorm on finite abelian groups

Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Via the Lean 4.35 port in ordinary-chowla and affine-elliott-lean
at 0ab1014590b54c25ad1ccee5bb29ad43281ac785. Extracted, renamed and adapted
to Lean 4.37.1. The source paths and revisions are given in NOTICE.
-/

@[expose] public section
namespace Sampling

section

open scoped BigOperators

namespace Cubes

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def mixedGowersMoment : (j : ℕ) → ((Fin j → Bool) → H → ℂ) → ℂ
  | 0, F => 𝔼 x, F default x
  | j + 1, F => 𝔼 h, mixedGowersMoment j
      (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h)

theorem mixedGowersMoment_const (j : ℕ) (f : H → ℂ) :
    mixedGowersMoment j (fun _ ↦ f) = gowersMoment j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simp only [mixedGowersMoment, crossDerivative_self, ih, gowersMoment]

theorem mixedGowersMoment_one (F : (Fin 1 → Bool) → H → ℂ) :
    mixedGowersMoment 1 F =
      (𝔼 x, F (Fin.cons false default) x) * star (𝔼 x, F (Fin.cons true default) x) :=
  expect_crossDerivative _ _

theorem norm_mixedGowersMoment_le (j : ℕ) (F : (Fin (j + 1) → Bool) → H → ℂ) :
    ‖mixedGowersMoment (j + 1) F‖ ≤ ∏ ω, gowersNorm (j + 1) (F ω) := by
  induction j with
  | zero =>
    rw [mixedGowersMoment_one, norm_mul, norm_star, prod_bool_tuple_succ]
    rw [Fintype.prod_subsingleton _ (default : Fin 0 → Bool),
      Fintype.prod_subsingleton _ (default : Fin 0 → Bool),
      gowersNorm_one, gowersNorm_one]
  | succ j ih =>
    let D (ω : Fin (j + 1) → Bool) (h : H) :=
      crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h
    have hnorm : ‖mixedGowersMoment (j + 2) F‖ ≤
        𝔼 h, ∏ ω, gowersNorm (j + 1) (D ω h) := by
      change ‖𝔼 h, mixedGowersMoment (j + 1) (fun ω ↦ D ω h)‖ ≤ _
      exact (RCLike.norm_expect_le (K := ℂ)).trans
        (Finset.expect_le_expect (fun h _ ↦ ih (fun ω ↦ D ω h)))
    have hholder := expect_prod_boolean_pow_le (j + 1)
      (fun ω h ↦ gowersNorm (j + 1) (D ω h)) (fun ω h ↦ gowersNorm_nonneg j _)
    have hcross : (∏ ω, 𝔼 h, gowersNorm (j + 1) (D ω h) ^ (2 ^ (j + 1))) ≤
        ∏ ω : Fin (j + 1) → Bool,
          (gowersNorm (j + 2) (F (Fin.cons false ω)) *
            gowersNorm (j + 2) (F (Fin.cons true ω))) ^ (2 ^ (j + 1)) := by
      apply Finset.prod_le_prod₀
      · intro ω hω
        exact Finset.expect_nonneg (fun h _ ↦ pow_nonneg (gowersNorm_nonneg j _) _)
      · intro ω hω
        exact expect_cross_gowersNorm_pow_le j _ _
    have hfactor : (∏ ω : Fin (j + 1) → Bool,
          (gowersNorm (j + 2) (F (Fin.cons false ω)) *
            gowersNorm (j + 2) (F (Fin.cons true ω))) ^ (2 ^ (j + 1))) =
        (∏ ω, gowersNorm (j + 2) (F ω)) ^ (2 ^ (j + 1)) := by
      rw [Finset.prod_pow, Finset.prod_mul_distrib,
        ← prod_bool_tuple_succ (fun ω ↦ gowersNorm (j + 2) (F ω))]
    apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
      (Finset.prod_nonneg (fun ω _ ↦ gowersNorm_nonneg (j + 1) _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm _).trans
      (hholder.trans (hcross.trans_eq hfactor))

end Cubes

end

section

open scoped BigOperators

namespace Cubes

def booleanWeight {j : ℕ} (ω : Fin j → Bool) : ℕ :=
  ∑ i, if ω i then 1 else 0

@[simp] theorem booleanWeight_cons_false {j : ℕ} (ω : Fin j → Bool) :
    booleanWeight (Fin.cons false ω) = booleanWeight ω := by
  unfold booleanWeight
  rw [Fin.sum_univ_succ]
  simp

@[simp] theorem booleanWeight_cons_true {j : ℕ} (ω : Fin j → Bool) :
    booleanWeight (Fin.cons true ω) = booleanWeight ω + 1 := by
  unfold booleanWeight
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm]

variable {H : Type*} [AddCommGroup H]

def cubeShift {j : ℕ} (hs : Fin j → H) (ω : Fin j → Bool) : H :=
  ∑ i, if ω i then hs i else 0

@[simp] theorem cubeShift_cons_false {j : ℕ} (h : H) (hs : Fin j → H)
    (ω : Fin j → Bool) : cubeShift (Fin.cons h hs) (Fin.cons false ω) = cubeShift hs ω := by
  simp [cubeShift, Fin.sum_univ_succ]

@[simp] theorem cubeShift_cons_true {j : ℕ} (h : H) (hs : Fin j → H)
    (ω : Fin j → Bool) : cubeShift (Fin.cons h hs) (Fin.cons true ω) = h + cubeShift hs ω := by
  simp [cubeShift, Fin.sum_univ_succ]

def mixedCubeProduct {j : ℕ} (F : (Fin j → Bool) → H → ℂ) (hs : Fin j → H) (x : H) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (F ω (x + cubeShift hs ω))

@[simp] theorem mixedCubeProduct_zero (F : (Fin 0 → Bool) → H → ℂ)
    (hs : Fin 0 → H) (x : H) : mixedCubeProduct F hs x = F default x := by
  unfold mixedCubeProduct
  rw [Fintype.prod_subsingleton _ (default : Fin 0 → Bool)]
  simp [booleanWeight, cubeShift, conjugationPower]

theorem mixedCubeProduct_cons {j : ℕ} (F : (Fin (j + 1) → Bool) → H → ℂ)
    (h : H) (hs : Fin j → H) (x : H) :
    mixedCubeProduct F (Fin.cons h hs) x =
      mixedCubeProduct (fun ω ↦ F (Fin.cons false ω)) hs x *
        star (mixedCubeProduct (fun ω ↦ F (Fin.cons true ω)) hs (x + h)) := by
  simp only [mixedCubeProduct]
  rw [prod_bool_tuple_succ]
  simp only [booleanWeight_cons_false, booleanWeight_cons_true,
    cubeShift_cons_false, cubeShift_cons_true, conjugationPower, RingHom.comp_apply,
    starRingEnd_apply, ← add_assoc]
  change _ = _ * (starRingEnd ℂ) _
  rw [map_prod]
  simp only [starRingEnd_apply]

theorem mixedCubeProduct_crossDerivative {j : ℕ} (F G : (Fin j → Bool) → H → ℂ)
    (h : H) (hs : Fin j → H) (x : H) :
    mixedCubeProduct (fun ω ↦ crossDerivative (F ω) (G ω) h) hs x =
      mixedCubeProduct F hs x * star (mixedCubeProduct G hs (x + h)) := by
  simp only [mixedCubeProduct, crossDerivative, map_mul, conjugationPower_star,
    Finset.prod_mul_distrib]
  change _ = _ * (starRingEnd ℂ) _
  rw [map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro ω hω
  congr 3
  abel

variable [Fintype H]

theorem mixedGowersMoment_eq_expect_cube {j : ℕ} (F : (Fin j → Bool) → H → ℂ) :
    mixedGowersMoment j F = 𝔼 hs : Fin j → H, 𝔼 x, mixedCubeProduct F hs x := by
  induction j with
  | zero => simp [mixedGowersMoment]
  | succ j ih =>
    rw [mixedGowersMoment, expect_fin_cons]
    simp_rw [ih, mixedCubeProduct_crossDerivative, mixedCubeProduct_cons]

theorem mixedGowersMoment_sum {j : ℕ} {κ : (Fin j → Bool) → Type*}
    [∀ ω, Fintype (κ ω)] (F : ∀ ω, κ ω → H → ℂ) :
    mixedGowersMoment j (fun ω x ↦ ∑ k, F ω k x) =
      ∑ q : ∀ ω, κ ω, mixedGowersMoment j (fun ω ↦ F ω (q ω)) := by
  classical
  simp only [mixedGowersMoment_eq_expect_cube, mixedCubeProduct, map_sum,
    Fintype.prod_sum, Finset.expect_sum_comm]

end Cubes

end

section

open scoped BigOperators

namespace Cubes

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem norm_gowersMoment (j : ℕ) (f : H → ℂ) :
    ‖gowersMoment (j + 1) f‖ = (gowersMoment (j + 1) f).re := by
  have he : gowersMoment (j + 1) f = ((gowersMoment (j + 1) f).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp only [gowersMoment_im_zero, Complex.ofReal_im]
  conv_lhs => rw [he]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gowersMoment_re_nonneg j f)]

theorem gowersNorm_sum {ι : Type*} [Fintype ι] (j : ℕ) (f : ι → H → ℂ) :
    gowersNorm (j + 1) (fun x ↦ ∑ i, f i x) ≤ ∑ i, gowersNorm (j + 1) (f i) := by
  classical
  apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
    (Finset.sum_nonneg (fun i _ ↦ gowersNorm_nonneg j _))
  calc
    gowersNorm (j + 1) (fun x ↦ ∑ i, f i x) ^ (2 ^ (j + 1)) =
        ‖mixedGowersMoment (j + 1) (fun _ x ↦ ∑ i, f i x)‖ := by
      rw [mixedGowersMoment_const, norm_gowersMoment, gowersNorm_pow]
    _ = ‖∑ q : (Fin (j + 1) → Bool) → ι,
        mixedGowersMoment (j + 1) (fun ω ↦ f (q ω))‖ := by
      rw [mixedGowersMoment_sum (fun _ i ↦ f i)]
    _ ≤ ∑ q : (Fin (j + 1) → Bool) → ι,
        ‖mixedGowersMoment (j + 1) (fun ω ↦ f (q ω))‖ := norm_sum_le _ _
    _ ≤ ∑ q : (Fin (j + 1) → Bool) → ι,
        ∏ ω, gowersNorm (j + 1) (f (q ω)) :=
      Finset.sum_le_sum (fun q _ ↦ norm_mixedGowersMoment_le j _)
    _ = ∏ _ω : Fin (j + 1) → Bool, ∑ i, gowersNorm (j + 1) (f i) :=
      (Fintype.prod_sum (fun (_ω : Fin (j + 1) → Bool) i ↦
        gowersNorm (j + 1) (f i))).symm
    _ = (∑ i, gowersNorm (j + 1) (f i)) ^ (2 ^ (j + 1)) := by simp

theorem gowersNorm_add (j : ℕ) (f g : H → ℂ) :
    gowersNorm (j + 1) (fun x ↦ f x + g x) ≤
      gowersNorm (j + 1) f + gowersNorm (j + 1) g := by
  simpa [add_comm] using
    (gowersNorm_sum j (fun b : Bool ↦ if b then f else g))

end Cubes

end

section

open scoped BigOperators

namespace Cubes

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem gowersMoment_translate (j : ℕ) (f : H → ℂ) (a : H) :
    gowersMoment j (fun x ↦ f (a + x)) = gowersMoment j f := by
  induction j generalizing f with
  | zero => exact expect_translate f a
  | succ j ih =>
    have hd (h : H) : multiplicativeDerivative (fun x ↦ f (a + x)) h =
        (fun x ↦ multiplicativeDerivative f h (a + x)) := by
      funext x
      simp only [multiplicativeDerivative, add_assoc]
    simp only [gowersMoment, hd, ih]

theorem gowersNorm_translate (j : ℕ) (f : H → ℂ) (a : H) :
    gowersNorm j (fun x ↦ f (a + x)) = gowersNorm j f := by
  simp only [gowersNorm, gowersMoment_translate]

omit [Fintype H] in
theorem multiplicativeDerivative_const_mul (c : ℂ) (f : H → ℂ) (h : H) :
    multiplicativeDerivative (fun x ↦ c * f x) h =
      (fun x ↦ (c * star c) * multiplicativeDerivative f h x) := by
  funext x
  simp only [multiplicativeDerivative, star_mul]
  ring

theorem gowersNorm_const_mul (j : ℕ) (c : ℂ) (f : H → ℂ) :
    gowersNorm (j + 1) (fun x ↦ c * f x) = ‖c‖ * gowersNorm (j + 1) f := by
  induction j generalizing c f with
  | zero =>
    simp only [Nat.zero_add, gowersNorm_one, ← Finset.mul_expect, norm_mul]
  | succ j ih =>
    apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _)
      (mul_nonneg (norm_nonneg _) (gowersNorm_nonneg (j + 1) _))
      (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))).mp
    rw [gowersNorm_derivative, mul_pow, gowersNorm_derivative]
    simp only [multiplicativeDerivative_const_mul, ih, norm_mul, norm_star, mul_pow]
    rw [← Finset.mul_expect]
    congr 1
    rw [← pow_add]
    congr 1
    simp [pow_succ, Nat.mul_two]

theorem gowersNorm_mul_character (j : ℕ) (χ f : H → ℂ)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hunit : ∀ x, ‖χ x‖ = 1) :
    gowersNorm (j + 2) (fun x ↦ χ x * f x) = gowersNorm (j + 2) f := by
  have hcancel (x : H) : χ x * star (χ x) = 1 := by
    change χ x * (starRingEnd ℂ) (χ x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
    norm_num
  have hd (h : H) : multiplicativeDerivative (fun x ↦ χ x * f x) h =
      (fun x ↦ star (χ h) * multiplicativeDerivative f h x) := by
    funext x
    simp only [multiplicativeDerivative, hχ, star_mul]
    calc
      _ =
          (χ x * star (χ x)) * (star (χ h) * (f x * star (f (x + h)))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _)
    (gowersNorm_nonneg (j + 1) _)
    (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))).mp
  rw [gowersNorm_derivative, gowersNorm_derivative]
  simp only [hd, gowersNorm_const_mul, norm_star, hunit, one_mul]

end Cubes

end

section

open scoped BigOperators

namespace Cubes

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

def restrictTo (Q : Finset H) (f : H → ℂ) : H → ℂ :=
  fun x ↦ if x ∈ Q then f x else 0

def groupCubeSet (j : ℕ) (Q : Finset H) : Finset ((Fin j → H) × H) :=
  Finset.univ.filter (fun p ↦ ∀ ω : Fin j → Bool, p.2 + cubeShift p.1 ω ∈ Q)

def groupCubeCount (j : ℕ) (Q : Finset H) : ℕ := (groupCubeSet j Q).card

end Cubes

end

end Sampling
