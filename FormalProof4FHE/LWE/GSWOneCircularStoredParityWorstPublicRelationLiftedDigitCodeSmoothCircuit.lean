import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothBranches

/-! # Compiling a subset sum test into an ordinary binary LWE test -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
variable (n : ℕ)
local notation "S" => Prediction.Bits n
local notation "W" => width k
local notation "AType" => Matrix (Fin (D)) (Fin (n+1)) R
local notation "V" => Fin (n+1) → R
local notation "X" => (AType) × (V)
local notation "Coins" => Fin n → Fin (M) × Fin (M)
local notation "Raw" => Fin n → Y
local notation "Out" => (Y) × R
local notation "lwe" => binary (D) (n+1) (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective (avg_close)
local notation "realX" => LearningWithErrors.distr lwe
local notation "randX" => LearningWithErrors.uniformDistr lwe
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "err" => ProbComp.sampleIID (n+1) chi
local notation "src" => batch (modulus k) (D) (n+1) W
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

def packInput (x : X) (v : Out) : BatchTranscript R (D) (n+2) :=
  (Matrix.of fun i ↦ Fin.cons (v.1 i) (x.1 i),Fin.cons v.2 x.2)

def readsSum (f : Observer k n) (c : ℕ) :=
  ∃ d, Builds (batch (modulus k) (D) (n+2) W) {d} c ∧
    ∀ x v, f x v = d (packInput k n x v)

def wordCost (n w : ℕ) :=
  (n+1)*(adder w+w*(2*adder w)+adder w) + adder w

theorem sum_gates (b : Bool) (s : S) (F : (X) → V)
    (h : ∀ i, Has src W (fun x ↦ F x i) (adder W)) :
    Has src W (fun x ↦ F x ⬝ᵥ coeff k n b s) (wordCost n W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hu := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ times hq (h i) (coeff k n b s i)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hu
  simp only [dotProduct,mul_comm (F _ _)]
  exact hu.budget (Nat.le_add_right _ _)

def prepare (b : Bool) (a : Coins) (s : S) (x : X) :=
  packInput k n (padded k n a x) (syndrome k n (padded k n a x) b s)

theorem prepare_cost (b : Bool) (a : Coins) (s : S) :
    BatchSize src W (prepare k n b a s) (wordCost n W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hb (i : Fin (n+1)) : Has src W (fun x ↦ (padded k n a x).2 i) (adder W) := by
    have hi : Has src W (fun x ↦ x.2 i) 0 :=
      Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.body i
    simpa only [padded,Pi.add_apply,zero_add] using plus hq hi (constant
      ((Fin.cons (α := fun _ : Fin (n+1) ↦ R) 0 (fun j ↦ pad (a j))) i))
  constructor
  · intro i l
    cases l using Fin.cases with
    | zero =>
      simp only [prepare,packInput,Matrix.of_apply,Fin.cons_zero,syndrome,padded]
      exact sum_gates k n b s (fun x ↦ x.1 i) (fun r ↦ (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.mask i r).budget (Nat.zero_le _))
    | succ l =>
      simp only [prepare,packInput,Matrix.of_apply,Fin.cons_succ,padded]
      exact (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input.mask i l).budget (Nat.zero_le _)
  intro l
  cases l using Fin.cases with
  | zero =>
    simp only [prepare,packInput,Fin.cons_zero,syndrome]
    exact sum_gates k n b s (fun x ↦ (padded k n a x).2) hb
  | succ l =>
    simp only [prepare,packInput,Fin.cons_succ]
    exact (hb l).budget (Nat.le_add_left _ _)

noncomputable def testCost (P : Polynomial ℕ) :=
  let N' := 2 * (Polynomial.X + 1)^5
  let d := (Polynomial.X + 1)^3
  let w := (Polynomial.X + 1)^2
  let a := w*(4*w+2)
  (d+1)*(N'+2)*w*((N'+1)*(a+w*(2*a)+a)+a)+P

theorem answer_build (hu : n ≤ N) (f : Observer k n) (P : Polynomial ℕ)
    (hf : readsSum k n f (P.eval k)) (b : Bool) (a : Coins) (s : S) :
    Builds src {answer k n f b a s} ((testCost P).eval k) := by
  obtain ⟨d,hd,he⟩ := hf
  have hi := hd.subst (prepare k n b a s)
  unfold pull at hi
  rw [Set.image_singleton] at hi
  have h := (bundle (prepare_cost k n b a s)).series hi
  have heq : answer k n f b a s = d ∘ prepare k n b a s := funext fun _ ↦ he _ _
  rw [heq]
  apply h.budget
  have hn : N = 2*(k+1)^5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  rw [hn] at hu
  simp only [testCost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,wordCost,adder,size,width,scale]
  gcongr
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
