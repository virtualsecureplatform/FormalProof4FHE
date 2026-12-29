import FormalProof4FHE.LWE.GSWOneCircularExactProjectionSecurity

/-! # Cancellation and circuit cost for ordinary modular products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ModularProduct
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open VectorOnly (useRange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWQuadraticPreimageGSW
open PhaseContinuity (Near stable)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Correction (multiply mulCost)

open ExactColumns (clean evaluate)

/-! ## Cancelling both linear error terms in a modular product -/

section

variable {p d E L : ℕ}
local notation "J" => Fin (Nat.choose d 2) × Fin (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "Plan" => Fin (Nat.choose d 2) →
  Fin (Nat.choose d 2) × Fin (Nat.choose d 2) → ZMod p
local notation "phase" s:arg t:arg => TableShift.phase s t

/-- Weights can depend on the output coordinate and both source coordinates. -/
def square (R : Plan) (b : Body) : Body :=
  fun c ↦ ∑ j : J, R c j * (b j.1 * b j.2)

def cross (Y : Tri) (i : Fin d) (j : J) :=
  Y.1 i j.1 * Y.2 j.2 + Y.1 i j.2 * Y.2 j.1

def correction (R : Plan) (Y : Tri) : Tri :=
  (of fun i c ↦ ∑ j, R c j * cross Y i j,square R Y.2)

def transform (U : Tri → Tri) (R : Tri → Plan) (Y : Tri) :=
  U Y + correction (R Y) Y

theorem product (s : Bits d) (Y : Tri) (j : J) :
    Y.2 j.1 * Y.2 j.2 - ∑ i, (bits s) i * cross Y i j =
      (phase s Y) j.1 * (phase s Y) j.2 -
        ((bits s) ᵥ* Y.1) j.1 * ((bits s) ᵥ* Y.1) j.2 := by
  simp only [TableShift.phase,Pi.sub_apply,cross,mul_add,Finset.sum_add_distrib,vecMul,dotProduct,
    ← mul_assoc,← Finset.sum_mul]
  ring

theorem exact_product (s : Bits d) (R : Plan) (Y : Tri) :
    phase s (correction R Y) = square R (phase s Y) - square R ((bits s) ᵥ* Y.1) := by
  funext c
  simp only [square,Pi.sub_apply,← Finset.sum_sub_distrib,← mul_sub,← product]
  rw [TableShift.phase,Pi.sub_apply]
  simp only [vecMul,dotProduct,correction,square,of_apply,Finset.mul_sum,
    mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem formula (s : Bits d) (U : Tri → Tri) (R : Tri → Plan) (Y : Tri) :
    phase s (transform U R Y) =
      phase s (U Y) - square (R Y) ((bits s) ᵥ* Y.1) + square (R Y) (phase s Y) := by
  have ht : phase s (transform U R Y) = phase s (U Y) + phase s (correction (R Y) Y) := by
    simp only [transform,TableShift.phase,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  rw [ht,exact_product]
  abel

end

/-! ## Circuits for the modular product and its cross terms -/

section

variable {p d E L : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "r" => Nat.choose d 2
local notation "C" => Fin (Nat.choose d 2)
local notation "J" => Fin (Nat.choose d 2) × Fin (Nat.choose d 2)
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "Plan" => Fin (Nat.choose d 2) →
  Fin (Nat.choose d 2) × Fin (Nat.choose d 2) → ZMod p

variable {w a : ℕ}

def work (w d a : ℕ) :=
  let t := mulCost w 0 0
  a + (d.choose 2)^2 * (mulCost w a (t+t+adder w) + adder w) + adder w

theorem build (hp : p = 2^w) (U : Tri → Tri) (R : Tri → Plan)
    (hu : BatchSize (batch p d r w) w U a)
    (hr : ∀ c j, Has (batch p d r w) w (fun Y ↦ R Y c j) a) :
    BatchSize (batch p d r w) w (transform U R) (work w d a) := by
  have sum (c : C) (f : Tri → J → P) (hf : ∀ j, Has (batch p d r w) w (fun Y ↦ f Y j)
      (mulCost w 0 0 + mulCost w 0 0 + adder w)) :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hp _
      (fun j ↦ multiply hp (hr c j) (hf j)) Finset.univ
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,← sq] at sum
  constructor
  · intro i c
    refine plus hp (hu.mask i c) (sum c (fun Y ↦ cross Y i) ?_)
    exact fun j ↦ plus hp (multiply hp (input.mask i j.1) (input.body j.2))
      (multiply hp (input.mask i j.2) (input.body j.1))
  intro c
  refine plus hp (hu.body c) (sum c (fun Y j ↦ Y.2 j.1 * Y.2 j.2) ?_)
  intro j
  exact (multiply hp (input.body j.1) (input.body j.2)).budget (by omega)

end

section

variable (m : DimFamily) (k : ℕ) {c : ℕ}
local notation "idx" => atRoot k
local notation "Tr" => NativeTriangle.Table m k
local notation "Wire" => NativeTriangle.signals m k

local notation "W" => width (atRoot k)
local notation "forms" => Fin (Nat.choose (m.len k) 2) →
  Fin (Nat.choose (m.len k) 2) × Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "d" => DimFamily.len m k

noncomputable def budget (T : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let a := w * (4*w+2)
  let t := w*(w*(w*(2*a)+1)+a)
  let b := w*(w*(T+(t+t+a+w*(2*a))+1)+a)
  T + (size^2)^2*(b+a)+a

theorem work_le (hk : idx ≤ k) (T : Polynomial ℕ) :
    work W d (T.eval k) ≤ (budget T).eval k := by
  have hn := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left (m.upper k) _)
  have hw : W ≤ (k+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2
  simp only [budget,work,mulCost,scaleCost,adder,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq,
    zero_add]
  gcongr

def Feasible (T L : ℕ) (U : Tr → Tr) (R H : Tr → forms) :=
  ScaledProduct.Feasible m k T L U H ∧ ∀ i j, Has Wire W (fun Y ↦ R Y i j) T

theorem cost (hk : idx ≤ k) (T : Polynomial ℕ) {L : ℕ} {U : Tr → Tr} {R H : Tr → forms}
    (h : Feasible m k (T.eval k) L U R H) :
    ScaledProduct.Feasible m k ((budget T).eval k) L (transform U R) H := by
  have ht := work_le m k hk T
  have hu : T.eval k ≤ (budget T).eval k := le_trans
    (by simp only [work]; omega) ht
  have hx := build (show modulus idx = 2^W by unfold modulus; rfl) U R h.1.1 h.2
  exact ⟨⟨fun i j ↦ (hx.mask i j).budget ht,fun j ↦ (hx.body j).budget ht⟩,
    fun i j ↦ (h.1.2.1 i j).budget hu,h.1.2.2⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ModularProduct
