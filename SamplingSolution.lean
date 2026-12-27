module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.PrimeCounting
public import BilinearSampling

/-! # Proofs of the comparison statements

The auxiliary definitions and elementary facts come from the proof library.
The material claims are proved below.
-/
open Finset Real Filter
open scoped Classical ComplexConjugate BigOperators
@[expose] public section
noncomputable section

namespace SampledPrimes
open PrimeVariance
open FreeNumerator (upto units)
open Sampling (segment)
open Sampling.Expansion (Interval Plan)
open Sampling.Shift (Scales Column Slope Tail Slice blank Price Rated)
open Sampling.Cubes (gowersNorm)
open Sampling.Colour (Painting)
open Sampling.Maximal (threshold Sizes)
/-- The additive phase exp(2πix). -/ def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))
/-- Positive integers in (X,2X]. -/ def box (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
variable {N J Q M U : ℝ} {d q k : ℕ} {s : Finset ℕ}
/-- Every modulus index is positive. -/
theorem segment_pos (hq : q ∈ segment Q U) : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1
/-- Logarithmic and divisor losses at scale N. -/
def overhead (N : ℝ) : ℝ :=
  4 + 2*log (max 1 (N^4)) +
    ((range (⌊N^4⌋₊+1)).sup (fun q => q.divisors.card) : ℕ)
/-- Proportion of invertible residues. -/ def density (q : ℕ) : ℝ := q.totient / (q:ℝ)
/-- Short units modulo q. -/ def observed (u v : ℝ) (q : ℕ) := (segment u v).filter (fun m => m.Coprime q)
/-- Short character sum loss at cutoff J. -/ def cost (J : ℝ) := 2*J*(1 + 2*log J)
/-- Normalized sum in a class y modulo q. -/
def row (q : ℕ) (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (y : ZMod q) : ℂ :=
  (J:ℂ)⁻¹ * ∑ n ∈ s with y = ((n:ℕ):ZMod q), A n
section
variable [NeZero q]
/-- Character kernel with multiplier W, evaluated at the ratio l/a. -/
def kernel (W : DC q → ℂ) (a : (ZMod q)ˣ) (l : ZMod q) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DC q, W χ * (conj (χ a.val) * χ l)
/-- Class indicator minus the contribution from conductors at most D. -/
def delta (D : ℝ) (a : (ZMod q)ˣ) (l : ℕ) : ℂ :=
  (if a.val = (l : ZMod q) then 1 else 0) -
    (q.totient : ℂ)⁻¹ * ∑ χ : DC q with (χ.conductor : ℝ) ≤ D, χ l * conj (χ a.val)
/-- Sum of squares of character combinations at the observations f(m). -/
def test (u v : ℝ) (S : Finset (DC q)) (b : DC q → ℂ) (f : ℕ → ZMod q) :=
  ∑ m ∈ observed u v q, ‖∑ χ ∈ S, b χ * χ (f m)‖^2
/-- Uniform second moment of one row. -/ def fullPower (V : ZMod q → ℂ) : ℝ := (∑ y : ZMod q, ‖V y‖^2) / q
/-- Second moment at a/m over the admissible short arguments, divided by M. -/
def samplePower (M : ℝ) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) : ℝ :=
  (∑ m ∈ observed M (2*M) q, ‖V (a.val * (m:ZMod q)⁻¹)‖^2) / M
end
namespace Spectrum
/-- The support is contained in an interval of diameter N. -/
def Span (N : ℝ) (s : Finset ℕ) := ∃ a : ℕ, ∀ n ∈ s, a ≤ n ∧ (n:ℝ) ≤ a + N
/-- Fourier sum at −θ. -/ def hat (s : Finset ℕ) (A : ℕ → ℂ) (θ : ℝ) := ∑ n ∈ s, A n * conj (phase (n*θ))
/-- Sum of squared absolute values. -/ def mass (s : Finset ℕ) (A : ℕ → ℂ) := ∑ n ∈ s, ‖A n‖^2
/-- Mass normalized by N. -/ def power (N : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) := mass s A / N
/-- Sum over reduced additive frequencies with denominators in D. -/
def cell (D : Finset ℕ) (x y : ℕ) := ∑ d ∈ D, ramanujan d ((x:ℤ)-y)
/-- Divisors through J. -/ def low (q : ℕ) (J : ℝ) := q.divisors.filter (fun d : ℕ => (d:ℝ) ≤ J)
/-- Divisors above J. -/ def retained (q : ℕ) (J : ℝ) := q.divisors.filter (fun d : ℕ => J < (d:ℝ))
/-- Terms in class y. -/ def fibre (s : Finset ℕ) (y : ZMod q) := s.filter (fun n : ℕ => y = (n:ZMod q))
/-- Other terms congruent to n. -/ def near (q : ℕ) (s : Finset ℕ) (n : ℕ) := (fibre s (n:ZMod q)).erase n
variable [NeZero q]
/-- The sampled class a/m. -/ def target (a : (ZMod q)ˣ) (m : ℕ) := a.val * (m:ZMod q)⁻¹
/-- Sample density relative to the row weight. -/
def density (M Q : ℝ) (a : (ZMod q)ˣ) (y : ZMod q) : ℝ :=
  Q/M * ∑ m ∈ observed M (2*M) q, if target a m = y then 1 else 0
/-- Pointwise multiplication by sample density. -/
def weighted (M Q : ℝ) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) (y : ZMod q) := (density M Q a y:ℂ) * V y
/-- Orthogonal projection to the given additive denominators. -/
def band (D : Finset ℕ) (V : ZMod q → ℂ) (x : ZMod q) := (q:ℂ)⁻¹ * ∑ y : ZMod q, V y * cell D x.val y.val
/-- Low additive frequencies. -/ def proj (J : ℝ) (V : ZMod q → ℂ) := band (low q J) V
/-- Remaining additive frequencies. -/ def residual (J : ℝ) (V : ZMod q → ℂ) := band (retained q J) V
end Spectrum
namespace GridRows
open Spectrum
/-- Moduli in (Q,2Q]. -/ abbrev Moduli (Q : ℝ) := ↥(segment Q (2*Q))
/-- The integer modulus. -/ def num (i : Moduli Q) := i.val
/-- Nonzero modulus for residue ring operations. -/
instance num_neZero (i : Moduli Q) : NeZero (num i) := ⟨(segment_pos i.property).ne'⟩
/-- An array indexed by moduli and residues. -/ abbrev Rows (Q : ℝ) := ∀ i : Moduli Q, ZMod (num i) → ℂ
/-- Independent units indexed by modulus. -/ abbrev Choices (Q : ℝ) := ∀ i : Moduli Q, (ZMod (num i))ˣ
/-- Normalized rows. -/ def rows (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Rows Q := fun i => row (num i) J s A
/-- Low-frequency rows. -/
def projected (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Rows Q := fun i => proj J (rows Q J s A i)
/-- Array after subtracting the low frequencies. -/
def T (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Rows Q := fun i => residual J (rows Q J s A i)
/-- Squared norm with weight 1/Q² per entry. -/ def raw (V : Rows Q) := (∑ i, ∑ y, ‖V i y‖^2) / Q^2
/-- Pointwise multiplication by the sampling measure. -/
def mu (M : ℝ) (a : Choices Q) (V : Rows Q) : Rows Q := fun i => weighted M Q (a i) (V i)
/-- Sample energy. -/ def sample (M : ℝ) (a : Choices Q) (V : Rows Q) := (∑ i, samplePower M (a i) (V i)) / Q
/-- Sum of rows at n divided by Q. -/ def average (V : Rows Q) (n : ℕ) := (Q:ℂ)⁻¹ * ∑ i, V i n
/-- Low-frequency adjoint. -/ def viewed (J : ℝ) (V : Rows Q) := average (Q := Q) (fun i => proj J (V i))
/-- Adjoint of T. -/ def Tstar (J : ℝ) (V : Rows Q) := average (Q := Q) (fun i => Spectrum.residual J (V i))
/-- Pointwise bound on every entry. -/ def Bounded (V : Rows Q) (C : ℝ) := ∀ i y, ‖V i y‖ ≤ C
/-- Off-diagonal sum. -/
def off (q : ℕ) (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (n : ℕ) := (J:ℂ)⁻¹ * ∑ l ∈ near q s n, A l
/-- Residual row at n, with the direct contribution of n removed. -/
def L (q : ℕ) [NeZero q] (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (n : ℕ) :=
  Spectrum.residual J (row q J s A) n - A n / J
/-- Second moment in the modulus after removing the diagonal. -/
def spread (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (n : ℕ) := (∑ i : Moduli Q, ‖L (num i) J s A n‖^2) / Q
end GridRows
open GridRows Spectrum
namespace Maximal
/-- Subintervals of s, including the empty set. -/ def cuts (s : Finset ℕ) := s.powerset.filter Interval
/-- Interval membership criterion. -/
theorem mem_cuts {t : Finset ℕ} : t ∈ cuts s ↔ t ⊆ s ∧ Interval t := by simp [cuts]
/-- The empty interval is allowed. -/
theorem empty_cut (s : Finset ℕ) : ∅ ∈ cuts s :=
  mem_cuts.mpr ⟨empty_subset _,fun _ hn => by simp at hn⟩
/-- The interval maximum has a nonempty index set. -/
theorem cuts_nonempty (s : Finset ℕ) : (cuts s).Nonempty := ⟨∅,empty_cut s⟩
/-- Maximum absolute sum over all subintervals. -/
def peak (s : Finset ℕ) (f : ℕ → ℂ) : ℝ := (cuts s).sup' (cuts_nonempty s) fun t => ‖∑ n ∈ t, f n‖
variable {α : Type} [Fintype α] [Nonempty α]
/-- Finite maximum. -/ def best (v : α → ℝ) := univ.sup' univ_nonempty v
/-- Kernel for q, unit a and pair m,n. -/ abbrev Kernel := ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℕ → ℕ → ℂ
/-- Mean square with an independent interval choice at each m for the same class a. -/
def byClass [NeZero q] (M : ℝ) (s : Finset ℕ) (A : ℕ → ℂ)
    (K : Kernel) (a : (ZMod q)ˣ) :=
  (∑ m ∈ segment M (2*M), peak s (fun n => A n * K q a m n)^2)/M
/-- Maximum of this mean square over reduced classes. -/
def rowMax (M : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (K : Kernel) (q : ℕ) [NeZero q] :=
  best (fun a : (ZMod q)ˣ => byClass M s A K a)
/-- Sum of row maxima divided by Q. -/
def maximal (Q M : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (K : Kernel) := (∑ i : Moduli Q, rowMax M s A K (num i)) / Q
/-- The high-conductor discrepancy divided by J. -/
def fixedKernel (D J : ℝ) : Kernel := fun _ _ a m n => (J:ℂ)⁻¹ * delta D a (m*n)
/-- Exponent of the saving. -/ def gamma (k : ℕ) : ℝ := if k = 2 then 1/3 else 1/7
/-- Normalized saving in the mean square. -/ def targetSize (k : ℕ) (J Q M : ℝ) := (Q/M/J^k)^(gamma k)
end Maximal
/-! ## Scales, weights and prime counts -/
open SampledPrimes.Maximal
open Sampling.Reduction (Piece)
namespace Reduction
/-- Discrepancy times q/N. -/ def scaled (D N : ℝ) : Kernel := fun q _ a m n => ((q:ℂ)/N) * delta D a (m*n)
/-- Maximal mean square for one modulus. -/
def error (M N D : ℝ) (A : ℕ → ℂ) (q : ℕ) [NeZero q] := rowMax M (box N) A (scaled D N) q
/-- Average error in the dyadic range of moduli. -/
def meanError (Q M N D : ℝ) (A : ℕ → ℂ) := (∑ i : Moduli Q, error M N D A (num i)) / Q
/-- Primitive nonprincipal twists with the extra condition of coprimality to s. -/
def PrimitiveBound (N D R κ : ℝ) (A : ℕ → ℂ) : Prop :=
  ∀ s : ℕ, 0 < s → (s:ℝ) ≤ 2*N →
    ∀ l : ℕ, [NeZero l] → (l:ℝ) ≤ D → ∀ χ : DC l, χ.IsPrimitive → χ ≠ 1 →
      ∀ t ∈ cuts (box N), ‖∑ n ∈ t with n.Coprime s, A n * χ n‖ ≤
        N * R * (s.divisors.card:ℝ)^κ
/-- All logarithmic savings up to every fixed power of the logarithm. -/
def SiegelWalfisz (F : ℝ → ℕ → ℂ) : Prop :=
  ∃ κ : ℝ, 0 ≤ κ ∧ ∀ B C : ℝ, 0 < B → 0 < C →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      PrimitiveBound N ((log N)^C) (c * (log N)^(-B)) κ (F N)
/-- Uniform logarithmic saving for all admissible dyadic pieces. -/
def Estimate (η N D B κ : ℝ) (A : ℕ → ℂ) : Prop :=
  ∀ {k b : ℕ} {L J Q M : ℝ}, Piece k b η N L J Q M →
  (∀ n ∈ box N, ‖A n‖ ≤ (n.divisors.card:ℝ)^κ * (log (2*N))^κ) →
  meanError Q M N D A ≤ (log N)^(-B)
end Reduction
namespace Descent
/-- Short weights by modulus and class. -/ abbrev Weights := ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℕ → ℂ
/-- Normalized second moment at most V₀ at every modulus and class. -/
def Admissible (Y M V₀ : ℝ) (ξ : Weights) : Prop :=
  ∀ q ∈ upto Y, ∀ [NeZero q], ∀ a : (ZMod q)ˣ,
    ∑ m ∈ segment M (2*M), ‖ξ q a m‖^2 ≤ M*V₀
/-- Maximum over units, set to zero at modulus zero. -/
def worst (f : ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℝ) (q : ℕ) :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    best (f q)
section
variable [NeZero q]
/-- Largest long sum above conductor D, for fixed m. -/
def rawPeak (N D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m : ℕ) := peak (box N) fun n => A n * delta D a (m*n)
/-- Short sum of maxima with absolute weights. -/
def weighted (M N D : ℝ) (A : ℕ → ℂ) (ξ : Weights) (a : (ZMod q)ˣ) :=
  ∑ m ∈ segment M (2*M), ‖ξ q a m‖ * rawPeak N D A a m
end
/-- Sum over the moduli through Y, taking the worst class for each. -/
def bilinear (Y M N D : ℝ) (A : ℕ → ℂ) (ξ : Weights) := ∑ q ∈ upto Y, worst (fun _ _ => weighted M N D A ξ) q
/-- Modulus limit. -/ def edge (θ X : ℝ) := X^(1/2+θ)
/-- Short scale. -/ def short (β X : ℝ) := X^(1/2-β)
/-- Long scale. -/ def long (β X : ℝ) := X^(1/2+β)
/-- Bilinear estimate with exponent B for the given long weights and all admissible short weights. -/
def Applies (β θ κ B X D : ℝ) (A : ℕ → ℂ) : Prop :=
  (∀ n ∈ box (long β X), ‖A n‖ ≤ (n.divisors.card:ℝ)^κ * (log (2*long β X))^κ) →
  ∀ ξ : Weights, Admissible (edge θ X) (short β X) ((log (2*long β X))^κ) ξ →
  bilinear (edge θ X) (short β X) (long β X) D A ξ ≤ X/(log X)^B
/-- The two open regions in the first edition. -/
def OriginalRegion (β θ : ℝ) : Prop :=
  (0 < 3*θ ∧ 3*θ < β ∧ 224*β + 222*θ < 1) ∨
  (0 < 2*θ ∧ 2*θ < β ∧ 1472*β + 1469*θ < 3/2)
/-- Union of the enlarged open regions. -/
def Region (β θ : ℝ) : Prop :=
  (0 < 3*θ ∧ 3*θ < β ∧ 200*β + 198*θ < 1) ∨
  (0 < 2*θ ∧ 2*θ < β ∧ 1024*β + 1021*θ < 3/2)
end Descent
namespace PrimeApplication
open Descent
/-- Prime arguments of t. -/ def primes (t : Finset ℕ) := t.filter Nat.Prime
/-- Number of primes in t in the residue y. -/
def piClass (t : Finset ℕ) (y : ZMod q) := ((primes t).filter fun n : ℕ => (n:ZMod q) = y).card
/-- Absolute error in the class a/m relative to the full prime count divided by φ(q). -/
def deviation (a : (ZMod q)ˣ) (m : ℕ) (t : Finset ℕ) :=
  |(piClass t (a.val * (m:ZMod q)⁻¹):ℝ) - (primes t).card / (q.totient:ℝ)|
/-- Sum over admissible m of maximal errors on the long subintervals. -/
def primeRow [NeZero q] (M N : ℝ) (a : (ZMod q)ˣ) :=
  ∑ m ∈ segment M (2*M) with m.Coprime q,
    (cuts (box N)).sup' (cuts_nonempty _) (deviation a m)
/-- Total prime error. -/ def primeError (Y M N : ℝ) := ∑ q ∈ upto Y, worst (fun _ _ => primeRow M N) q
/-- Subsets of the short primes chosen separately for each modulus and class. -/
abbrev ShortChoice := ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → Set ℕ
/-- Product bound by modulus and class. -/ abbrev ProductLimit := ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℝ
/-- Selected short primes. -/ def chosen (M : ℝ) (P : Set ℕ) := (primes (box M)).filter fun p => p ∈ P
/-- Prime pairs satisfying the selection and product limit. -/
def pairs (M N x : ℝ) (P : Set ℕ) := ((chosen M P) ×ˢ (primes (box N))).filter fun z => ((z.1*z.2:ℕ):ℝ) ≤ x
/-- Absolute error relative to the number of coprime pairs divided by φ(q). -/
def pairError (M N x : ℝ) (P : Set ℕ) (a : (ZMod q)ˣ) :=
  let S := pairs M N x P
  |(((S.filter fun z => a.val = ((z.1*z.2:ℕ):ZMod q)).card:ℝ)) -
      ((S.filter fun z => (z.1*z.2).Coprime q).card:ℝ) / q.totient|
/-- Total of the worst pair discrepancies. -/
def productError (Y M N : ℝ) (P : ShortChoice) (x : ProductLimit) :=
  ∑ q ∈ upto Y, worst (fun r _ a => pairError M N (x r a) (P r a) a) q
/-- Divisor and logarithm bound on the short weight. -/
def ShortBound (Y M N κ : ℝ) (ξ : Descent.Weights) : Prop :=
  ∀ q ∈ upto Y, ∀ [NeZero q], ∀ a : (ZMod q)ˣ, ∀ m ∈ segment M (2*M),
    ‖ξ q a m‖ ≤ (m.divisors.card:ℝ)^κ * (log (2*N))^κ
/-- Weighted analogue of the prime discrepancy. -/
def weightedError (Y M N : ℝ) (ξ : Descent.Weights) :=
  ∑ q ∈ upto Y, worst (fun r _ a =>
    ∑ m ∈ segment M (2*M) with m.Coprime r, ‖ξ r a m‖ *
      (cuts (box N)).sup' (cuts_nonempty _) (deviation a m)) q
/-- Norm of the complex pair discrepancy in one class. -/
def weightedPair [NeZero q] (M N x : ℝ) (P : Set ℕ) (ξ : ℕ → ℂ) (a : (ZMod q)ˣ) :=
  let S := pairs M N x P
  ‖(∑ z ∈ S with a.val = ((z.1*z.2:ℕ):ZMod q), ξ z.1) -
      (∑ z ∈ S with (z.1*z.2).Coprime q, ξ z.1) / (q.totient:ℂ)‖
/-- Total of the worst weighted pair discrepancies. -/
def weightedProducts (Y M N : ℝ) (P : ShortChoice) (x : ProductLimit) (ξ : Descent.Weights) :=
  ∑ q ∈ upto Y, worst (fun r _ a => weightedPair M N (x r a) (P r a) (ξ r a) a) q
end PrimeApplication
/-! ## Reciprocal phases and iterated differences -/
namespace Cubes
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
/-- Sum over a restricted fibre, zero away from the image. -/
noncomputable def imageExtension (φ : A →+ B) (Q : Finset A) (f : A → ℂ) : B → ℂ := by
  classical
  exact fun y ↦ ∑ a ∈ Q, if φ a = y then f a else 0
end Cubes
open Cubes
namespace Poles
/-- Reciprocal of 2ᵏ. -/ def exponent (k : ℕ) := ((2:ℝ)^k)⁻¹
/-- Simple primes avoiding a. -/ def goodSet (q a : ℕ) := q.primeFactors.filter fun p => ¬p*p ∣ q ∧ ¬p ∣ a
/-- Product of the good primes. -/ def saving (q a : ℕ) := ∏ p ∈ goodSet q a, p
/-- Product of the full prime powers with exponent at least two. -/
def heavy (q : ℕ) := ∏ p ∈ q.primeFactors with p*p ∣ q, p ^ q.factorization p
/-- Absolute bound for the normalized mean of the heavy factor to the required power. -/
def meanCost : ℝ := 2 * ∑' n : ℕ, (n:ℝ)^(-(5/4):ℝ)
end Poles
/-- One common bound for the arithmetic losses and the mean of the heavy factors. -/
structure Height (N L : ℝ) : Prop where
  scale : FreeNumerator.Scale ((N^4)^80) L
  tax : overhead N ≤ L
  mean : Poles.meanCost ≤ L
namespace Arc
variable [NeZero q]
/-- Reduction modulo q. -/ def embed (q : ℕ) := Int.castAddHom (ZMod q)
/-- Twisted reciprocal phase on s, zero at nonunits and extended to the group modulo m. -/
def K (m : ℕ) (s : Finset ℤ) (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ) :=
  imageExtension (embed m) s fun n =>
    phase (ξ * n) * if IsUnit (n : ZMod q) then
      ZMod.stdAddChar ((h:ZMod q) * a.val * (n:ZMod q)⁻¹) else 0
end Arc
namespace Selection
variable [NeZero q]
/-- Sum over arguments coprime to q. -/
def coprimeSum (q : ℕ) (s : Finset ℤ) (B : ℤ → ℂ) : ℂ := ∑ n ∈ s with IsUnit ((n:ℤ):ZMod q), B n
/-- Sum in the classes a/m selected by short units m. -/
def sampled (M : ℝ) (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) : ℂ :=
  ∑ m ∈ observed M (2*M) q,
    ∑ n ∈ s with ((n:ℤ):ZMod q) = a.val * (m:ZMod q)⁻¹, B n
/-- Error relative to uniform density in the short interval. -/
def center (M : ℝ) (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) :=
  sampled M s a B - ((segment M (2*M)).card:ℂ)/q * coprimeSum q s B
end Selection
namespace Shift
/-- Averages over moduli with the two displayed factors and a tail. -/
def rowBlock (Q : ℝ) (a b : ℤ) (f g : ℤ → ℂ) (C : ℝ) (W : Slice) : Column :=
  ⟨a,b,f,g,1,C,fun n => (Q:ℂ)⁻¹ *
    ∑ r ∈ segment Q (2*Q), f (n+a*r) * g (n+b*r) * W n r⟩
/-- Either blank or a column with shifts and controlled tail of length k. -/
inductive Admits (N J Q : ℝ) (k : ℕ) : Column → Prop
  | none : Admits N J Q k blank
  | some {a b : ℤ} {W : Slice} {C : ℝ} (f g : ℤ → ℂ)
      (ha : Slope J a) (hb : Slope J b) (hw : Tail N J Q k C W) :
      Admits N J Q k (rowBlock Q a b f g C W)
/-- Twisted pointwise product of two columns. -/
def product (A B : Column) (ξ : ℝ) (n : ℤ) := phase (ξ*n) * (A.value n * B.value n)
end Shift
namespace Repeated
open Shift Poles
open Sampling.Arc (Window)
/-- First l complete periods for the modulus q. -/ def periods (q l : ℕ) := Ioc (0:ℤ) ((q*l:ℕ):ℤ)
/-- Periodic squared modulus. -/ def energy (V : ZMod q → ℂ) (z : ℤ) := ((‖V z‖^2:ℝ):ℂ)
/-- Zero outside U. -/ def trim (U : Finset ℤ) (F : ℤ → ℂ) (n : ℤ) := if n ∈ U then F n else 0
/-- Charge C only to order k. -/ def feeAt (k : ℕ) (C : ℝ) (j : ℕ) := if j = k then C else 0
/-- Finite linear combinations of restricted products with separate costs by order. -/
inductive Expression (N J Q : ℝ) (I : Finset ℤ) (K : Finset ℕ) :
    (ℤ → ℂ) → (ℕ → ℝ) → Prop
  | empty : Expression N J Q I K 0 0
  | term {k : ℕ} {X Y : Column} {U : Finset ℤ} {C : ℝ} (ξ : ℝ)
      (hk : k+3 ∈ K) (hU : Window N U) (hx : Admits N J Q k X) (hy : Admits N J Q k Y)
      (hc : Rated N Q k X Y (C * J^(1-X.width) * J^(1-Y.width))) :
      Expression N J Q I K (trim U (SampledPrimes.Shift.product X Y ξ)) (feeAt (k+3) C)
  | add {F G : ℤ → ℂ} {u v : ℕ → ℝ} (hf : Expression N J Q I K F u)
      (hg : Expression N J Q I K G v) : Expression N J Q I K (F+G) (u+v)
  | scale {F : ℤ → ℂ} {u : ℕ → ℝ} (c : ℂ) (hf : Expression N J Q I K F u) :
      Expression N J Q I K (c • F) (‖c‖ • u)
  | extend {F G : ℤ → ℂ} {u v : ℕ → ℝ} (hf : Expression N J Q I K F u)
      (he : ∀ n ∈ I, F n = G n) (hu : ∀ j ∈ K, u j ≤ v j) : Expression N J Q I K G v
/-- Such a representation for each row energy over the required periods. -/
def Expands (N J Q : ℝ) (K : Finset ℕ) (V : Rows Q) (u : ℕ → ℝ) :=
  ∀ i, Expression N J Q (periods (num i) ⌊J⌋₊) K (energy (V i)) u
/-- Sum of the costs multiplied by the saving at each order. -/
def total (K : Finset ℕ) (u : ℕ → ℝ) (Q : ℝ) := ∑ k ∈ K, u k * Q^(-exponent k)
end Repeated
/-! ## Colours, regularization and mixed moments -/
namespace Colour
variable [NeZero q]
/-- Indicator with a finite Fourier expansion and logarithmically bounded total coefficients. -/
def Simple (N : ℝ) (X : Set ℤ) :=
  ∃ (l : ℕ) (b : ZMod l → ℂ) (ξ : ZMod l → ℝ), ∃ _hl : NeZero l,
    (∀ n : ℤ, (if n ∈ X then (1:ℂ) else 0) = ∑ h, b h * phase (ξ h*n)) ∧
    (∑ h, ‖b h‖) ≤ 3+2*log (120*N)
/-- Partition with simple classes and rates between 1/(2k) and 1. -/
structure Good (N : ℝ) (p : Painting k) : Prop where
  split : ∀ n : ℤ, ∃! i, n ∈ p.group i
  size : ∀ i, 0 < p.rate i ∧ p.rate i ≤ 1 ∧ (p.rate i)⁻¹ ≤ 2*k
  simple : ∀ i, Simple N (p.group i)
/-- Class mass over J. -/ def atRow (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (x : ZMod q) := mass (fibre s x) A / J
/-- Short average of the mass in sampled classes. -/
def single (M J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :=
  (∑ m ∈ observed M (2*M) q, atRow J s A (target a m)) / M
/-- Average of this normalized mass across the array. -/
def exposure (M J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : Choices Q) := (∑ i, single M J s A (a i)) / Q
end Colour
namespace Regularization
/-- Two colours with small sampling errors relative to the original input. -/
structure Split (N J Q M : ℝ) (s : Finset ℕ) (u : Choices Q) (A : ℕ → ℂ)
    (p : Sampling.Colour.Painting 2) : Prop extends Colour.Good N p where
  compare : ∀ i, sample M u (T Q J s (p.part i A) - T Q J s A) ≤ 640*overhead N^3 / J
end Regularization
namespace Dual
/-- Real weights on the array. -/ abbrev Weights (Q : ℝ) := ∀ i : Moduli Q, ZMod (num i) → ℝ
/-- Pointwise nonnegativity. -/ def Positive (w : Weights Q) := ∀ i y, 0 ≤ w i y
/-- Nonnegative weights with mean at most 1/J in every row. -/
structure Cap (J : ℝ) (w : Weights Q) : Prop where
  nn : Positive w
  mean : ∀ i, (∑ y, w i y) / (num i:ℝ) ≤ 1/J
/-- Average of the weights at n. -/ def lifted (w : Weights Q) (n : ℕ) := (∑ i, w i n) / Q
/-- Apply weights. -/ def weigh (w : Weights Q) (V : Rows Q) : Rows Q := fun i y => (w i y:ℂ) * V i y
/-- Weighted energy. -/ def amount (w : Weights Q) (V : Rows Q) := (∑ i, ∑ y, w i y * ‖V i y‖^2) / Q^2
/-- Scaled pairing. -/ def dot (N : ℝ) (s : Finset ℕ) (A B : ℕ → ℂ) := (∑ n ∈ s, A n * conj (B n)) / (N:ℂ)
end Dual
open SampledPrimes.Dual
namespace Variation
/-- Energy and supremum bounds for the input. -/
structure Data (N : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Prop where
  energy : power N s A ≤ 32
  sup : ∀ n ∈ s, ‖A n‖ ≤ 4
/-- Support in X. -/ def Lives (X : Set ℤ) (F : ℕ → ℂ) := ∀ n : ℕ, (n:ℤ) ∉ X → F n = 0
/-- Real inner product of two scalars. -/ def cross (x y : ℂ) := (x * conj y).re
/-- Complex inclusion. -/ def toSeq (b : ℕ → ℝ) (n : ℕ) : ℂ := b n
/-- Restrict to X. -/ def mask (X : Set ℤ) (F : ℕ → ℂ) (n : ℕ) := if (n:ℤ) ∈ X then F n else 0
/-- Sum divided by N. -/ def mean (N : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) := (∑ n ∈ s, b n) / N
/-- Normalized class sums of b. -/
def carry (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) : Weights Q := fun _ y => J⁻¹ * ∑ n ∈ fibre s y, b n
/-- Mean class sum at n. -/ def smooth (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) := lifted (carry Q J s b)
/-- Mean pairing at n. -/ def joint (V W : Rows Q) := lifted (Q := Q) (fun i y => cross (V i y) (W i y))
/-- Average squared modulus at n. -/ def field (V : Rows Q) := lifted (Q := Q) (fun i y => ‖V i y‖^2)
/-- Bilinear form after subtracting the smoothed diagonal. -/
def polar (Q J : ℝ) (s : Finset ℕ) (G F : ℕ → ℂ) (n : ℕ) :=
  joint (T Q J s G) (T Q J s F) n -
    smooth Q J s (fun l => cross (G l) (F l)) n / J
/-- Diagonal-free quadratic form. -/ def corrected (Q J : ℝ) (s : Finset ℕ) (F : ℕ → ℂ) := polar Q J s F F
/-- Squared positive part. -/ def ramp (t : ℝ) := (max t 0)^2
/-- Convex penalty quadratic between 1/J and 2/J, then linear. -/
def penalty (J t : ℝ) := J / 2 * (ramp (t - 1/J) - ramp (t - 2/J))
/-- Derivative of the penalty. -/ def tilt (J t : ℝ) := J * (max (t - 1/J) 0 - max (t - 2/J) 0)
/-- Penalty on Y multiplied by J⁷. -/
def fine (Q J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (F : ℕ → ℂ) (n : ℕ) :=
  if (n:ℤ) ∈ Y then J^7 * penalty J (corrected Q J s F n) else 0
/-- Corresponding derivative on Y, set to zero elsewhere. -/
def pressure (Q J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (F : ℕ → ℂ) (n : ℕ) :=
  if (n:ℤ) ∈ Y then J^7 * tilt J (corrected Q J s F n) else 0
/-- Square distance plus mean penalty. -/
def objective (N Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (Y : Set ℤ) (F : ℕ → ℂ) :=
  power N s (F-A) + mean N s (fine Q J s Y F)
/-- Global minimizer among inputs supported on X. -/
structure Minimum (N Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (X Y : Set ℤ) (F : ℕ → ℂ) :
    Prop where
  lives : Lives X F
  best : ∀ G, Lives X G → objective N Q J s A Y F ≤ objective N Q J s A Y G
/-- Points in Y where the corrected form exceeds 2/J. -/
def bad (Q J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (F : ℕ → ℂ) : Finset ℕ :=
  s.filter (fun n => (n:ℤ) ∈ Y ∧ 2/J < corrected Q J s F n)
/-- Low projection term in the first variation. -/
def bandTerm (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (F : ℕ → ℂ) := viewed J (weigh (carry Q J s b) (T Q J s F))
/-- Off-diagonal term in the first variation. -/
def jointTerm (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (F : ℕ → ℂ) (n : ℕ) :=
  (Q:ℂ)⁻¹ * ∑ i : Moduli Q, off (num i) J s (toSeq b) n * GridRows.L (num i) J s F n
/-- Minimizer satisfying the gradient identity, bounds on the pressure and the exceptional set estimates. -/
structure Regular (N Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (X Y : Set ℤ)
    (F : ℕ → ℂ) : Prop where
  minimum : Minimum N Q J s A X Y F
  formula : ∀ n ∈ s, let b := pressure Q J s Y F
    (A-F) n = mask X (jointTerm Q J s b F - bandTerm Q J s b F) n
  pressure : ∀ n, 0 ≤ Variation.pressure Q J s Y F n ∧ Variation.pressure Q J s Y F n ≤ J^7
  mean_bound : mean N s (Variation.pressure Q J s Y F) ≤ 64*J
  weighted : mean N s (fun n => Variation.pressure Q J s Y F n * spread Q J s F n) ≤
    16384*overhead N
  sup : ∀ n ∈ s, ‖F n‖ + ‖(A-F) n‖ ≤ 12288*overhead N^2*J^4
  exceptional : ((bad Q J s Y F).card:ℝ) / N ≤ 64 / J^6
  exceptional_sum : mean N (bad Q J s Y F) (spread Q J s F) ≤ 16384*overhead N/J^7
  elsewhere : ∀ n ∈ s, (n:ℤ) ∈ Y → n ∉ bad Q J s Y F → spread Q J s F n ≤ 130*overhead N/J
end Variation
open Variation
namespace Mixed
/-- Weighted diagonal. -/ def diag (J : ℝ) (w : Weights Q) (F : ℕ → ℂ) (n : ℕ) := (lifted w n:ℂ) * F n / J
/-- Weight times square norm. -/
def mulSquare (w : Weights Q) (V : Rows Q) : Weights Q := fun i y => w i y * ‖V i y‖^2
/-- Restricted weighted normal operator with its diagonal term removed. -/
def test (J : ℝ) (s : Finset ℕ) (X : Set ℤ) (w : Weights Q) (F : ℕ → ℂ) :=
  mask X (Tstar J (weigh w (T Q J s F)) - diag J w F)
/-- One plus J times row energy. -/ def rate (J : ℝ) (V : Rows Q) (i : Moduli Q) := 1 + J * fullPower (V i)
/-- Damping multiplier. -/ def factor (J : ℝ) (V : Rows Q) (i : Moduli Q) := (rate J V i)⁻¹
/-- Damped row energy. -/ def trim (J : ℝ) (V : Rows Q) := mulSquare (Q := Q) (fun i _ => factor J V i) V
end Mixed
namespace Incidence
/-- Density for one modulus with coprimality imposed. -/
def regular (M Q : ℝ) (q : ℕ) (n : ℕ) : ℝ := if n.Coprime q then Q/M * (segment M (2*M)).card / q else 0
/-- Average of these densities. -/ def bulk (M Q : ℝ) (n : ℕ) := (∑ i : Moduli Q, regular M Q (num i) n) / Q
/-- Mean weight. -/ def weight (M : ℝ) (a : Choices Q) (n : ℕ) := (∑ i, Spectrum.density M Q (a i) n) / Q
/-- Excess over regular density. -/ def error (M : ℝ) (a : Choices Q) (n : ℕ) := weight M a n - bulk M Q n
/-- Complex form of this excess. -/ def spike (M : ℝ) (a : Choices Q) : ℕ → ℂ := fun n => error M a n
end Incidence
namespace Three
/-- Input on one colour with energy, size and dual correlation bounds at the given scales. -/
structure Part (N J Q M Λ ρ : ℝ) (s : Finset ℕ) (u : Choices Q) (Y : Set ℤ)
    (F : ℕ → ℂ) : Prop where
  pos : 0 < ρ
  lower : 1/J ≤ ρ^2
  upper : ρ^2 ≤ Λ^7
  simple : Colour.Simple N Y
  lives : Lives Y F
  energy : power N s F ≤ Λ^6
  bound : ∀ n : ℕ, ‖F n‖ ≤ Λ^7/ρ
  cost : ∀ g, Lives Y g → ‖dot N s g F‖^2 ≤
    Λ^43 * (sample M u (T Q J s g) + power N s g / J)
/-- Three normalized parts with sampling comparisons and a lower bound at scale ρ. -/
structure Trio (N J Q M Λ ρ : ℝ) (s : Finset ℕ) (u : Choices Q) (G : ℕ → ℂ)
    (p : Sampling.Colour.Painting 3) : Prop extends Colour.Good N p where
  part : ∀ i, Part N J Q M Λ ρ s u (p.group i) (p.part i G)
  compare : ∀ i, sample M u (T Q J s (p.part i G) - T Q J s G) ≤ Λ^9/J
  back : (ρ^2)^2 ≤ Λ^86*(sample M u (T Q J s G) + 1/J^2)
/-- Damped first energy times the second energy, entry by entry. -/
def double (Q J : ℝ) (s : Finset ℕ) (F G : ℕ → ℂ) := Mixed.mulSquare (Mixed.trim J (T Q J s F)) (T Q J s G)
end Three
namespace Spectral
open scoped InnerProductSpace
open WithLp
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {K : Module.End ℂ E} {Y : Set ℤ}
/-- Divide by each eigenvalue of absolute value above τ, setting every other coordinate to zero. -/
def divided (τ : ℝ) (μ : ι → ℝ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  toLp 2 fun i => if τ < |μ i| then x i / (μ i:ℂ) else 0
/-- Linear endomorphism defined by a symmetric action. -/
def operator (f : E → E) (h : ∀ x y, ⟪f x,y⟫_ℂ = ⟪x,f y⟫_ℂ) : Module.End ℂ E where
  toFun := f
  map_add' x y := ext_inner_right ℂ fun z => by
    rw [h,inner_add_left,inner_add_left,h,h]
  map_smul' c x := ext_inner_right ℂ fun z => by
    change ⟪f (c • x),z⟫_ℂ = ⟪c • f x,z⟫_ℂ
    rw [h,inner_smul_left,inner_smul_left,h]
/-- Partial inverse in an orthonormal eigenbasis. -/
def solve (hK : K.IsSymmetric) (τ : ℝ) (x : E) :=
  let U := (hK.eigenvectorBasis rfl).repr
  U.symm (divided τ (hK.eigenvalues rfl) (U x))
/-- Selected indices. -/ def ground (s : Finset ℕ) (Y : Set ℤ) := s.filter (fun n : ℕ => (n:ℤ) ∈ Y)
/-- Colour subspace. -/ abbrev Space (s : Finset ℕ) (Y : Set ℤ) := EuclideanSpace ℂ ↥(ground s Y)
/-- Restrict a sequence to the selected indices. -/
def vector (s : Finset ℕ) (Y : Set ℤ) (F : ℕ → ℂ) : Space s Y := toLp 2 fun i => F i.val
/-- Zero extension. -/ def extend (x : Space s Y) (n : ℕ) := if hn : n ∈ ground s Y then x ⟨n,hn⟩ else 0
/-- Restricted weighted normal operator with the diagonal removed. -/
def action (J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q) (x : Space s Y) :=
  vector s Y (Mixed.test J s Y w (extend x))
end Spectral
open Descent PrimeApplication Reduction
/-! ## Main results and applications -/
/-- Prime estimate beyond the square-root level in either region. -/
theorem theorem_1_1 {β θ B : ℝ} (h : Region β θ) (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (edge θ X) (short β X) (long β X) ≤ X/(log X)^B :=
  Sampling.theorem_1_1 h hb
/-- Maximal mean square for arbitrary long coefficients with the conductor cutoff. -/
theorem theorem_1_2 {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : ℕ} {N Q M X x : ℝ} {A : ℕ → ℂ},
      (k = 2 ∨ k = 3) → 2 ≤ N → 1 ≤ Q → 1 ≤ M → 1 ≤ N/Q →
      (N/Q)^(threshold k) ≤ Q → 1 ≤ Q/M → Q/M ≤ (N/Q)^k →
      N ≤ X → X ≤ N*(N/Q)^2 → X ≤ x → x+N ≤ 2*X →
      (∀ n ∈ segment x (x+N), ‖A n‖ ≤ 1) →
      maximal Q M (segment x (x+N)) A (fixedKernel (N/Q) (N/Q)) ≤
        C*N^ε * (Q/M/(N/Q)^k)^(gamma k) :=
  Sampling.theorem_1_2 he
/-- Bilinear estimate with a logarithmic cutoff or, under Siegel–Walfisz, the principal cutoff. -/
theorem corollary_1_3 {β θ B κ : ℝ} (h : Region β θ) (hb : 0 < B) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ᶠ X in atTop, ∀ A : ℕ → ℂ,
      Applies β θ κ B X ((log (long β X))^C) A) ∧
    (∀ F : ℝ → ℕ → ℂ, SiegelWalfisz F →
      ∀ᶠ X in atTop, Applies β θ κ B X 1 (F (long β X))) :=
  Sampling.corollary_1_3 h hb
/-- Prime pairs with a variable product constraint and a choice of short primes. -/
theorem prime_products {β θ B : ℝ} (h : Region β θ) (hb : 0 < B) :
    ∀ᶠ X in atTop, ∀ P : ShortChoice, ∀ x : ProductLimit,
      productError (edge θ X) (short β X) (long β X) P x ≤ X/(log X)^B :=
  Sampling.prime_products h hb
/-- The same estimate for complex short weights with a divisor bound. -/
theorem weighted_products {β θ B : ℝ} (h : Region β θ) (hb : 0 < B) (κ : ℝ) :
    ∀ᶠ X in atTop, ∀ ξ : Descent.Weights, ShortBound (edge θ X) (short β X) (long β X) κ ξ →
      ∀ P : ShortChoice, ∀ x : ProductLimit,
      weightedProducts (edge θ X) (short β X) (long β X) P x ξ ≤ X/(log X)^B :=
  Sampling.weighted_products h hb κ
/-- Maximal prime estimate with absolute short weights. -/
theorem weighted_primes {β θ B : ℝ} (h : Region β θ) (hb : 0 < B) (κ : ℝ) :
    ∀ᶠ X in atTop, ∀ ξ : Descent.Weights, ShortBound (edge θ X) (short β X) (long β X) κ ξ →
      weightedError (edge θ X) (short β X) (long β X) ξ ≤ X/(log X)^B :=
  Sampling.weighted_primes h hb κ
/-- First example of the paper, with β = 1/299. -/
theorem example_900 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/900:ℝ)) (X^(1/2-1/299:ℝ))
      (X^(1/2+1/299:ℝ)) ≤ X/(log X)^B :=
  Sampling.example_900 hb
/-- Second example, with β = 1/1800. -/
theorem example_4000 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/4000:ℝ)) (X^(1/2-1/1800:ℝ))
      (X^(1/2+1/1800:ℝ)) ≤ X/(log X)^B :=
  Sampling.example_4000 hb
/-- Prime bound with β = 1/250 and θ = 1/3000. -/
theorem example_3000 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/3000:ℝ)) (X^(1/2-1/250:ℝ))
      (X^(1/2+1/250:ℝ)) ≤ X/(log X)^B :=
  Sampling.example_3000 hb
/-- Prime estimate at level 1/2 + 1/800, with β = 1/266. -/
theorem example_800 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/800:ℝ)) (X^(1/2-1/266:ℝ))
      (X^(1/2+1/266:ℝ)) ≤ X/(log X)^B :=
  Sampling.example_800 hb
/-- Prime estimate at level 1/2 + 1/2100, with β = 1/1030. -/
theorem example_2100 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/2100:ℝ)) (X^(1/2-1/1030:ℝ))
      (X^(1/2+1/1030:ℝ)) ≤ X/(log X)^B :=
  Sampling.example_2100 hb
namespace Descent
/-- Inclusion of the two published regions. -/
theorem OriginalRegion.subset {β θ : ℝ} (h : OriginalRegion β θ) : Region β θ :=
  Sampling.Descent.OriginalRegion.subset h
/-- The new pair (1/266, 1/800) was outside both published ranges. -/
theorem first_strict : Region (1/266) (1/800) ∧ ¬ OriginalRegion (1/266) (1/800) :=
  Sampling.Descent.first_strict
/-- The new pair (1/1030, 1/2100) was outside both published ranges. -/
theorem second_strict : Region (1/1030) (1/2100) ∧ ¬ OriginalRegion (1/1030) (1/2100) :=
  Sampling.Descent.second_strict
/-- Exact range of θ allowing some β in the two-colour region. -/
theorem first_range (θ : ℝ) :
    (∃ β : ℝ, 0 < 3*θ ∧ 3*θ < β ∧ 200*β + 198*θ < 1) ↔
      0 < θ ∧ θ < 1/798 :=
  Sampling.Descent.first_range θ
/-- Exact range of θ allowing 2θ < β < 3θ in the three-colour region. -/
theorem second_range (θ : ℝ) :
    (∃ β : ℝ, 0 < 2*θ ∧ 2*θ < β ∧ β < 3*θ ∧ 1024*β + 1021*θ < 3/2) ↔
      0 < θ ∧ θ < 1/2046 :=
  Sampling.Descent.second_range θ
end Descent
namespace Maximal
/-- Theorem 1.2 with J ≤ D ≤ M^(1/4) and an arbitrary translated interval for two colours. -/
theorem extended {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : ℕ} {N J Q M X D : ℝ} {s : Finset ℕ} {A : ℕ → ℂ},
      Sizes k N J Q M → Span N s → Interval s →
      (k = 3 → Sampling.Incidence.Dyad N J X ∧ s ⊆ box X) →
      J ≤ D → D^4 ≤ M → (∀ n ∈ s, ‖A n‖ ≤ 1) →
      maximal Q M s A (fixedKernel D J) ≤ C*N^ε * targetSize k J Q M :=
  Sampling.Maximal.extended he
end Maximal
/-! ## The additive comparison -/
open Poles Arc Shift Selection Repeated
open Colour Regularization Three Incidence
open Sampling.Incidence (Dyad)
/-- Global, row, projection and sample bounds. -/
theorem lemma_4_1 {N J Q M : ℝ} {s : Finset ℕ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (A : ℕ → ℂ) (a : Choices Q) :
    raw (T Q J s A) ≤ 88 / J * power N s A ∧
    (∑ d ∈ upto J, ∑ v ∈ units d, ‖hat s A ((v:ℝ)/d)‖ / N) ≤ 6*J*√(power N s A) ∧
    (∀ C : ℝ, 0 ≤ C → (∀ n ∈ s, ‖A n‖ ≤ C) → Bounded (T Q J s A) (4*overhead N^2*C)) ∧
    (∀ (V : Rows Q) (C : ℝ), 0 ≤ C → Bounded V C → ∀ n : ℕ,
      ‖Tstar J V n‖ ≤ 4*overhead N^2*C) ∧
    sample M a (projected Q J s A) ≤ 16*overhead N^4 * power N s A ∧
    (∀ (V : Rows Q) (C : ℝ), 0 ≤ C → Bounded V C → ∀ n : ℕ,
      ‖viewed J (mu M a V) n‖ ≤ 4*overhead N^2*C) ∧
    (∀ i : Moduli Q, fullPower (T Q J s A i) ≤ 2 * power N s A) :=
  Sampling.lemma_4_1 h hs A a
/-- Off-diagonal pointwise and mean estimates. -/
theorem lemma_4_2 {N J Q M : ℝ} {s : Finset ℕ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (A : ℕ → ℂ) :
    (∀ n ∈ s, (∑ i : Moduli Q, ‖off (num i) J s A n‖) / Q ≤
      overhead N * ((∑ l ∈ s, ‖A l‖) / N)) ∧
    (∀ n ∈ s, spread Q J s A n ≤ 132 * overhead N * power N s A) ∧
    (∑ n ∈ s, spread Q J s A n) / N ≤ 356/J * power N s A :=
  Sampling.lemma_4_2 h hs A
/-- Reciprocal phases on intervals, simultaneously for all orders at least two. -/
theorem lemma_5_1 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {P q k : ℕ} [NeZero P] [NeZero q] {s : Finset ℤ},
    10*N ≤ (P:ℝ) → (P:ℝ) ≤ 400*N → (q:ℝ) ≤ 2*N → 2 ≤ k →
    Sampling.Arc.Window N s → ∀ (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ),
      gowersNorm k (K P s a h ξ) ≤ N^ε * (saving q h:ℝ)^(-exponent k) :=
  Sampling.lemma_5_1 hε

/-! ## Conversions to the library presentations

The statements use the library's data types for columns and colourings, and restate
the numerical definitions directly. The predicates below are converted field by
field. For expansions the conversion preserves every term and its cost.
-/
section
variable {N J Q M R L : ℝ} {a : Column} {I : Finset ℤ} {K : Finset ℕ}
    {f : ℤ → ℂ} {v : ℕ → ℝ} {A F : ℕ → ℂ} {X Y : Set ℤ} {u : Choices Q}

private theorem toColumn (h : Admits N J Q k a) : Sampling.Shift.Admits N J Q k a := by
  cases h with
  | none => exact .none
  | some f g ha hb hw => exact .some f g ha hb hw

private theorem fromColumn (h : Sampling.Shift.Admits N J Q k a) : Admits N J Q k a := by
  cases h with
  | none => exact .none
  | some f g ha hb hw => exact .some f g ha hb hw


private theorem toExpression (h : Expression N J Q I K f v) : Sampling.Repeated.Expression N J Q I K f v := by
  induction h with
  | empty => exact .empty
  | @term l A B U C ξ hk ht ha hb hc =>
    exact .term (k := l) (X := A) (Y := B) (U := U) (C := C) ξ hk ht (toColumn ha) (toColumn hb) hc
  | add _ _ ih ig => exact .add ih ig
  | scale c _ ih => exact .scale c ih
  | extend _ hh hu ih => exact .extend ih hh hu

private theorem fromExpression (h : Sampling.Repeated.Expression N J Q I K f v) : Expression N J Q I K f v := by
  induction h with
  | empty => exact .empty
  | @term l A B U C ξ hk ht ha hb hc =>
    exact .term (k := l) (X := A) (Y := B) (U := U) (C := C) ξ hk ht (fromColumn ha) (fromColumn hb) hc
  | add _ _ ih ig => exact .add ih ig
  | scale c _ ih => exact .scale c ih
  | extend _ hh hu ih => exact .extend ih hh hu

private theorem fromGood {p : Painting k} (h : Sampling.Colour.Good N p) : Good N p :=
  ⟨h.split,h.size,h.simple⟩

private theorem toData (h : Data N s A) : Sampling.Variation.Data N s A :=
  ⟨h.energy,h.sup⟩

private theorem toHeight (h : Height N L) : Sampling.Height N L :=
  ⟨h.scale,h.tax,h.mean⟩

private theorem toMinimum (h : Minimum N Q J s A X Y F) : Sampling.Variation.Minimum N Q J s A X Y F :=
  ⟨h.lives,h.best⟩

private theorem toRegular (h : Regular N Q J s A X Y F) : Sampling.Variation.Regular N Q J s A X Y F :=
  ⟨toMinimum h.minimum,h.formula,h.pressure,h.mean_bound,h.weighted,h.sup,h.exceptional,
    h.exceptional_sum,h.elsewhere⟩

private theorem fromRegular (h : Sampling.Variation.Regular N Q J s A X Y F) : Regular N Q J s A X Y F :=
  ⟨⟨h.minimum.lives,h.minimum.best⟩,h.formula,h.pressure,h.mean_bound,h.weighted,h.sup,h.exceptional,
    h.exceptional_sum,h.elsewhere⟩

private theorem toPart (h : Part N J Q M L R s u Y F) : Sampling.Three.Part N J Q M L R s u Y F :=
  ⟨h.pos,h.lower,h.upper,h.simple,h.lives,h.energy,h.bound,h.cost⟩

private theorem toTrio {p : Painting 3} (h : Trio N J Q M L R s u F p) :
    Sampling.Three.Trio N J Q M L R s u F p :=
  ⟨⟨h.split,h.size,h.simple⟩,fun i => toPart (h.part i),h.compare,h.back⟩

end

/-- Sample discrepancy for two columns and the mean cost of the heavy factors. -/
theorem lemma_6_1 {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ N : ℝ in atTop, ∀ {M J Q C : ℝ} {k q : ℕ} [NeZero q] {s : Finset ℤ}
        {A B : Column}, 0 < M → Scales N J Q → Sampling.Arc.Window N s → (q:ℝ) ≤ 2*N →
        Admits N J Q k A → Admits N J Q k B → Price N A B C →
        ∀ (a : (ZMod q)ˣ) (ξ : ℝ),
        ‖center M s a (product A B ξ)‖ / (M*J) ≤
        N^ε * (Q/M) * J^(A.width+B.width) * C * ((heavy q:ℝ)/q)^exponent (k+3)) ∧
    (∀ Q : ℝ, 0 ≤ Q → ∀ k : ℕ,
      (∑ q ∈ segment Q (2*Q), (heavy q:ℝ)^exponent (k+3)) ≤ meanCost * Q) := by
  obtain ⟨hu,hv⟩ := Sampling.lemma_6_1 hε
  refine ⟨?_,hv⟩
  filter_upwards [hu] with N h M J Q C k q hn s A B hm hs hw hq ha hb hc a ξ
  exact h hm hs hw hq (toColumn ha) (toColumn hb) hc a ξ
/-- Sampling a full array with row energies given by costed expansions. -/
theorem corollary_6_2 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {M J Q : ℝ} {K s : Finset ℕ}
      {A : ℕ → ℂ} {u v : ℕ → ℝ}, Scales N J Q → 0 < M → Span N s →
      (∀ k ∈ K, 3 ≤ k) → (∀ k ∈ K, 0 ≤ v k) → (∀ k ∈ K, u k ≤ N^(ε/2)*v k) →
      Expands N J Q K (T Q J s A) u → ∀ a : Choices Q,
      sample M a (T Q J s A) ≤
        176/J * power N s A + N^ε * (Q/M) * J^2 * total K v Q := by
  filter_upwards [Sampling.corollary_6_2 hε] with N h M J Q K s A u v hs hm hn hk hv hu he a
  exact h (A := A) (u := u) hs hm hn hk hv hu (fun i => toExpression (he i)) a
/-- A normalized partition controlling every colour simultaneously. -/
theorem lemma_6_3 {N J Q M : ℝ} {k : ℕ} {s : Finset ℕ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s)
    (hk : 0 < k) (hl : (k:ℝ) ≤ 60*N) (A : ℕ → ℂ) (a : Choices Q) :
    ∃ p : Painting k, Good N p ∧ ∀ i,
      sample M a (T Q J s (p.part i A) - T Q J s A) ≤
        (16 * (k:ℝ)^2 * overhead N^3 / J) * (power N s A + exposure M J s A a) := by
  obtain ⟨p,hp,hb⟩ := Sampling.lemma_6_3 h hs hk hl A a
  exact ⟨p,fromGood hp,hb⟩
/-- Existence of a minimizer with the gradient identity and local bounds. -/
theorem lemma_7_1 {N J Q M : ℝ} {s : Finset ℕ} {X Y : Set ℤ} {A : ℕ → ℂ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (hd : Disjoint X Y) (hx : Lives X A)
    (ha : Data N s A) : ∃ F, Regular N Q J s A X Y F := by
  obtain ⟨F,hF⟩ := Sampling.lemma_7_1 h hs hd hx (toData ha)
  exact ⟨F,fromRegular hF⟩
/-- Two-colour approximation and sample error for every minimizer. -/
theorem proposition_7_2 {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N J Q M : ℝ} {s : Finset ℕ} {A : ℕ → ℂ},
      Sampling.GridRows.Range N J Q M → J^168 ≤ Q → Q/M ≤ J^2 → Span N s → Interval s →
      (∀ n ∈ s, ‖A n‖ ≤ 1) → ∀ u : Choices Q, ∃ p : Sampling.Colour.Painting 2,
        Split N J Q M s u A p ∧
        (∃ F, Regular N Q J s (p.part 0 A) (p.group 0) (p.group 1) F) ∧
        ∀ F, Minimum N Q J s (p.part 0 A) (p.group 0) (p.group 1) F →
          sample M u (T Q J s A - T Q J s F) ≤ C*N^ε/J := by
  obtain ⟨C,hC,hc⟩ := Sampling.proposition_7_2 he
  refine ⟨C,hC,?_⟩
  intro N J Q M s A h hq hm hs hi ha u
  obtain ⟨p,hp,⟨F,hF⟩,hb⟩ := hc h hq hm hs hi ha u
  exact ⟨p,⟨fromGood hp.toGood,hp.compare⟩,⟨F,fromRegular hF⟩,fun G hG => hb G (toMinimum hG)⟩
/-- Weighted low-frequency bound with a cap on each row mean. -/
theorem lemma_8_1 {N J Q M : ℝ} {s : Finset ℕ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s)
    (w : Dual.Weights Q) (hw : Cap J w) (Z : Rows Q) :
    power N s (viewed J (weigh w Z)) ≤ 128 * overhead N / J * amount w Z :=
  Sampling.lemma_8_1 h hs w ⟨hw.nn,hw.mean⟩ Z
/-- Second moment of the mixed test after the diagonal subtraction. -/
theorem lemma_8_2 {N J Q M C : ℝ} {s : Finset ℕ} {A F f : ℕ → ℂ} {X Y : Set ℤ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (hd : Disjoint X Y)
    (ha : Data N s A) (hr : Regular N Q J s A X Y F)
    (hf : Lives Y f) (hf' : ∀ n ∈ s, ‖f n‖ ≤ C) (ht : Bounded (T Q J s f) C) :
    let w := Mixed.trim J (T Q J s F)
    power N s (Mixed.test J s Y w f) ≤ 2^33*overhead N^2 *
      (Dual.amount w (T Q J s f) / J + power N s f / J^4 + C^2/J^7) :=
  Sampling.lemma_8_2 h hs hd (toData ha) (toRegular hr) hf hf' ht
/-- Order-three and order-four representation for the second comparison. -/
theorem lemma_9_1 {N J Q M C Λ : ℝ} {k₀ : ℕ} {F A f : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s)
    (hr : Regular N Q J s A X Y F) (ha : Data N s A) (hx : Lives X A) (hd : Disjoint X Y)
    (hy : Colour.Simple N Y) (hl : Height N Λ) (hc : 0 < C) (hc' : C ≤ Λ^k₀)
    (hf : Lives Y f) (hf' : ∀ n ∈ s, ‖f n‖ ≤ C*J^2)
    (ht : Bounded (T Q J s f) (C*J^2)) (he : √(power N s f) ≤ C*J) :
    SampledPrimes.Repeated.Expands N J Q Plan.paired.orders
      (T Q J s (Mixed.test J s Y (Mixed.trim J (T Q J s F)) f))
        (Plan.paired.bill J ((Λ^(k₀+8))^2)) :=
  fun i => fromExpression (Sampling.lemma_9_1 h hs hi (toRegular hr) (toData ha) hx hd hy (toHeight hl)
    hc hc' hf hf' ht he i)
/-- The two-colour estimate on every interval of diameter at most N at level 200. -/
theorem additive {N J Q M Λ : ℝ} {s : Finset ℕ} {A : ℕ → ℂ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hq : J^200 ≤ Q) (hh : Q/M ≤ J^2) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (u : Choices Q) :
    sample M u (T Q J s A) ≤ Λ^88*(Q/M/J^2)^((1:ℝ)/3) :=
  Sampling.additive h hs hi (toHeight hl) hq hh ha u
/-- Incidence decomposition with a power saving for the nonuniform part. -/
theorem lemma_10_1 {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N J Q M X : ℝ} {s : Finset ℕ},
      Sampling.GridRows.Range N J Q M → Dyad N J X → s ⊆ box X →
      ∀ a : Choices Q,
      (∀ n, average (mu M a (fun _ _ => 1)) n = bulk M Q n + spike M a n) ∧
      √(power N s (spike M a)) ≤ C*N^ε * (Q/M) * J * Q^(-(1/80):ℝ) ∧
      (J^1440 ≤ Q → Q/M ≤ J^3 → √(power N s (spike M a)) ≤ C*N^ε / J^14) :=
  Sampling.lemma_10_1 he
/-- Local estimate against any bounded sequence vanishing on the selected colour. -/
theorem lemma_10_2 {N J Q M Λ ρ C : ℝ} {F g : ℕ → ℂ} {s : Finset ℕ}
    {u : Choices Q} {Y : Set ℤ} (h : Sampling.GridRows.Range N J Q M) (hs : Span N s)
    (hi : Interval s) (hl : Height N Λ) (hn : 10 ≤ N) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hf : Part N J Q M Λ ρ s u Y F) (hg : ∀ n ∈ s, ‖g n‖ ≤ C)
    (hz : ∀ n ∈ s, (n:ℤ) ∈ Y → g n = 0) :
    mean N s (fun n => ‖g n‖^2 * field (T Q J s F) n) ≤
      Λ^80 * (power N s g/J + C^2/J^20) :=
  Sampling.lemma_10_2 h hs hi (toHeight hl) hn hq hh (toPart hf) hg hz
/-- Cross moment for every ordered pair of distinct colours. -/
theorem lemma_11_1 {N J Q M Λ ρ : ℝ} {F : ℕ → ℂ} {s : Finset ℕ}
    {u : Choices Q} {p : Sampling.Colour.Painting 3} {i j : Fin 3}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hn : 10 ≤ N) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hp : Trio N J Q M Λ ρ s u F p) (hij : i ≠ j) :
    amount (Mixed.trim J (T Q J s (p.part i F))) (T Q J s (p.part j F)) ≤ Λ^474 / J^2 :=
  Sampling.lemma_11_1 h hs hi (toHeight hl) hn hq hh (toTrio hp) hij
namespace Spectral
open scoped InnerProductSpace
variable {N J Q M : ℝ}
/-- Symmetry of the actual weighted action on the colour subspace. -/
theorem symmetry (h : Sampling.GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ)
    (w : Weights Q) (x y : Space s Y) :
    ⟪action J s Y w x,y⟫_ℂ = ⟪x,action J s Y w y⟫_ℂ :=
  Sampling.Spectral.symmetry h s Y w x y
/-- The associated linear map. -/
def kernel (h : Sampling.GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q) :=
  operator (action J s Y w) (symmetry h s Y w)
/-- This map has a real spectral decomposition. -/
theorem hermitian (h : Sampling.GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q) :
    (kernel h s Y w).IsSymmetric := symmetry h s Y w
/-- Partial inverse on the eigenspaces of absolute eigenvalue above 1/J³. -/
def source (h : Sampling.GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q)
    (F : ℕ → ℂ) :=
  extend (solve (hermitian h s Y w) (1/J^3) (vector s Y F))
/-- Orthogonal projection to those eigenspaces, extended by zero. -/
def removed (h : Sampling.GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q)
    (F : ℕ → ℂ) :=
  Mixed.test J s Y w (source h s Y w F)
end Spectral
/-- Energy and sample bounds for the projected part at level 1216. -/
theorem lemma_11_2 {N J Q M Λ ρ : ℝ} {F : ℕ → ℂ} {s : Finset ℕ}
    {u : Choices Q} {p : Sampling.Colour.Painting 3}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hn : 10 ≤ N) (hh : Q/M ≤ J^3) (hp : Trio N J Q M Λ ρ s u F p) (hq : J^1216 ≤ Q) :
    let w := Three.double Q J s (p.part 0 F) (p.part 1 F)
    let G := Spectral.removed h s (p.group 2) w (p.part 2 F)
    power N s G ≤ Λ^148/J ∧ sample M u (T Q J s G) ≤ Λ^150/J^2 :=
  Sampling.lemma_11_2 h hs hi (toHeight hl) hn hh (toTrio hp) hq
/-- The three-colour estimate at level 1024. -/
theorem additive_three {N J Q M Λ X : ℝ} {s : Finset ℕ} {A : ℕ → ℂ}
    (h : Sampling.GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3) (hd : Dyad N J X) (hb : s ⊆ box X)
    (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (u : Choices Q) :
    sample M u (T Q J s A) ≤ Λ^176*(Q/M/J^3)^((1:ℝ)/7) :=
  Sampling.additive_three h hs hi (toHeight hl) hq hh hd hb ha u
/-! ## Character estimates and passage to smaller moduli -/
variable {q r : ℕ} [NeZero q] [NeZero r] {J M u v : ℝ} {S : Finset (DC q)}
/-- Short-interval quasi-orthogonality with direct or inverse argument. -/
theorem lemma_12_1 (hJ : 1 ≤ J) (hS : ∀ χ ∈ S, (χ.conductor:ℝ) ≤ J) (b : DC q → ℂ)
    (hM : 0 < M) (f : ℕ → ZMod q)
    (hf : f = Nat.cast ∨ ∃ a : (ZMod q)ˣ, f = fun m : ℕ => a.val * (m:ZMod q)⁻¹) :
    |(∑ m ∈ segment M (2*M) with m.Coprime q, ‖∑ χ ∈ S, b χ * χ (f m)‖^2) / M -
      (q.totient:ℝ) / q * ∑ χ ∈ S, ‖b χ‖^2| ≤
      4 * (J^2 * (q.divisors.card:ℝ) / M) * (∑ χ ∈ S, ‖b χ‖)^2 :=
  Sampling.lemma_12_1 hJ hS b hM f hf
/-- Uniform translated version with error proportional to 2J(1+2 log J). -/
theorem translated (hS : ∀ χ ∈ S, (χ.conductor:ℝ) ≤ J) (b : DC q → ℂ)
    (hu : 0 ≤ u) (huv : u ≤ v) (f : ℕ → ZMod q)
    (hf : f = Nat.cast ∨ ∃ a : (ZMod q)ˣ, f = fun m : ℕ => a.val * (m:ZMod q)⁻¹) :
    |test u v S b f - SampledPrimes.density q * (v-u) * ∑ χ ∈ S, ‖b χ‖^2| ≤
      (q.divisors.card:ℝ) * SampledPrimes.cost J * (∑ χ ∈ S, ‖b χ‖)^2 :=
  Sampling.translated hS b hu huv f hf
/-- Dyadic conductor reduction for both cutoffs. -/
theorem proposition_13_1 {B κ : ℝ} (hb : 0 < B) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C η : ℝ, C₀ ≤ C → 0 < η →
      ∀ᶠ N in atTop, ∀ A : ℕ → ℂ, Estimate η N ((log N)^C) B κ A) ∧
    (∀ η : ℝ, 0 < η → ∀ F : ℝ → ℕ → ℂ, SiegelWalfisz F →
      ∀ᶠ N in atTop, Estimate η N 1 B κ (F N)) :=
  Sampling.proposition_13_1 hb
/-- Lifting the character discrepancy to an arbitrary multiple. -/
theorem lemma_14_1 (D : ℝ) (a : (ZMod q)ˣ) (l : ℕ) :
    (∑ b : (ZMod (q*r))ˣ with ZMod.unitsMap (dvd_mul_right q r) b = a, delta D b l) =
      if l.Coprime r then delta D a l else 0 :=
  Sampling.lemma_14_1 D a l
/-- Lifting with an arbitrary complex function of the conductor. -/
theorem lift_weight (w : ℕ → ℂ) (a : (ZMod q)ˣ) (l : ℕ) :
    (∑ b : (ZMod (q*r))ˣ with ZMod.unitsMap (dvd_mul_right q r) b = a,
      kernel (fun χ => w χ.conductor) b l) =
    if l.Coprime r then kernel (fun χ => w χ.conductor) a l else 0 :=
  Sampling.lift_weight w a l
end SampledPrimes
end
end
