import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterMatching

/-! # Rotating the random bits for a geometric offset -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

abbrev Coin (n : ℕ) := Bool × (Fin n → Bool)

def run : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, x => if x 0 then run n (Fin.tail x) + 1 else 0

def spin : (n : ℕ) → Coin n → Coin n
  | 0, z => z
  | n+1, (a,x) =>
    let z := spin n (x 0, Fin.tail x)
    (z.1, Fin.cons a z.2)

theorem inj (n : ℕ) : Function.Injective (spin n) := by
  induction n with
  | zero => exact fun _ _ h ↦ h
  | succ n ih =>
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have ha := congrFun (congrArg Prod.snd he) 0
    simp only [spin,Fin.cons_zero] at ha
    have hv : spin n (x 0, Fin.tail x) = spin n (y 0, Fin.tail y) := by
      apply Prod.ext
      · simpa only [spin] using congrArg Prod.fst he
      funext i
      have hh := congrFun (congrArg Prod.snd he) i.succ
      simpa only [spin,Fin.cons_succ] using hh
    have hh := ih hv
    refine Prod.ext ha ?_
    funext i
    refine Fin.cases (congrArg Prod.fst hh) (fun j ↦ ?_) i
    exact congrFun (congrArg Prod.snd hh) j

def power (n : ℕ) (x : Fin n → Bool) : Z := 2 ^ run n x

theorem rotate (n : ℕ) (z : Coin n) (a : Z) (ha : a * 2^n = 0) :
    a * power k n (spin n z).2 =
      if z.1 then a * 2 * power k n z.2 else a := by
  induction n generalizing a with
  | zero => simp [power,run,show a = 0 by simpa using ha]
  | succ n ih =>
    obtain ⟨b,x⟩ := z
    have ht : a * 2 * 2^n = 0 := by rw [mul_assoc,← pow_succ']; exact ha
    have h := ih (x 0,Fin.tail x) (a * 2) ht
    cases b
    · simp [spin,power,run]
    simp only [power,run,spin,Fin.cons_zero,Fin.tail_cons,ite_true] at h ⊢
    rw [pow_succ',← mul_assoc,h]
    split <;> simp_all [pow_succ',mul_assoc]

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
