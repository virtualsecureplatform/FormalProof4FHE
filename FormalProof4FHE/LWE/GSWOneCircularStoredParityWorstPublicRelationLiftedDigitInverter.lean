import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitHint

/-! # Ordinary binary preimage solvers compile to matrix-only ternary SIS solvers -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

open TFHE.NoiseBounds LatticeCrypto
local notation "D" => scale k
local notation "Mat" => Matrix (Fin D) (Fin N) R
local notation "Vec" => Fin N → R
local notation "DD" => Fin (size k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag half close)
open LeftoverHash
local notation "χ" => RecursiveQuadraticParameters.narrow k
local notation "challenge" => binary D N χ
local notation "boundN" => N * narrowPrecision k
local notation "In" => Mat × Vec
local notation "inputsN" => batch (modulus k) D N W


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open Tangent.Clique.Direct.Flip.Original (size_eq)

open Disclosure.Selective (codeWires feedPoly extractPoly decodeAt)
local notation "liftBits" => fun A : Mat ↦ embedRows k (bits k A)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "Ct" => Matrix (Fin N) DD R

local notation "RangeY" => Fin D → R
local notation "Key" => Mat × RangeY
local notation "coinsA" => ($ᵗ Mat)

abbrev Inverter (j : ℕ) :=
  Matrix (Fin (scale j)) (Fin (dimension j)) (ZMod (modulus j)) ×
    (Fin (scale j) → ZMod (modulus j)) → Secret j

def syndromeWires : Signals Key :=
  pull Prod.fst (matrixSignals k) ∪ state W (fun j (p : Key) ↦ p.2 j)

def inverterFits (F : Inverter k) (a : ℕ) :=
  ∀ i, Builds (syndromeWires k) {fun p ↦ F p i} a

def expose (s : Secret k) (A : Mat) : Key := (A,syndrome k A s)

noncomputable def exposeCost : Polynomial ℕ :=
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let a := w*(w*(0+(0+v)+1)+u)
  (Polynomial.X+1)*w*(Tangent.Clique.Direct.Flip.Original.size*(a+u))

theorem expose_gates (s : Secret k) :
    Builds (matrixSignals k) (pull (expose k s) (syndromeWires k)) (exposeCost.eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have ha (j : Fin D) (i : Fin N) : Has (matrixSignals k) W (fun A ↦ A j i) 0 := by
    apply Builds.wires
    rintro _ ⟨l,rfl⟩
    exact ⟨(j,i,l),rfl⟩
  have hb (j : Fin D) : Has (matrixSignals k) W (fun A ↦ syndrome k A s j)
      (dotCost N W 0 0) := dot hq (ha j) (fun i ↦ constant (binaryEmbed s i))
  have hc := collect hb
  rw [Fintype.card_fin] at hc
  have he : exposeCost.eval k = D * W * dotCost N W 0 0 := by
    simp only [exposeCost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_ofNat,size_eq]
    rfl
  rw [he]
  refine (hc.series (Builds.wires ?_)).budget (Nat.le_refl _)
  rintro _ ⟨_,(⟨v,hv,rfl⟩|⟨t,rfl⟩),rfl⟩
  · exact Or.inl hv
  exact Or.inr ⟨t,rfl⟩

def subtractSecret (F : Inverter k) (s : Secret k) : KernelSolver k :=
  fun A ↦ binaryEmbed (F (expose k s A)) - binaryEmbed s

theorem subtract_gates (F : Inverter k) (s : Secret k) (B : Polynomial ℕ)
    (hf : inverterFits k F (B.eval k)) :
    kernelFits k (subtractSecret k F s) ((extractPoly (exposeCost+B)).eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  intro i
  have ht := (hf i).subst (expose k s)
  unfold pull at ht
  rw [Set.image_singleton] at ht
  have ha := (expose_gates k s).series ht
  have hb := select (w := W) ha (constant (1:R))
  have hs := plus hq hb (constant (-(binaryEmbed s i : R)))
  simp only [subtractSecret,Pi.sub_apply,sub_eq_add_neg]
  apply hs.budget
  simp only [extractPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X]
  unfold adder width scale
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
