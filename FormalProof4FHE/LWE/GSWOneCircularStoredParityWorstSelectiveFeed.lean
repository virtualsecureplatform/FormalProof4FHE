import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCollision

/-! # Compiling the decoder with a fixed secret and residual batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R



local notation "M" => count k
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)
variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)

def feed (H : HType) (E : AType) (x : Body k) (X : Batch k) (s : Secret k) (C : CType) : Batch k :=
  fill k I (C*H+E - P (tag s)) (((binaryEmbed s ᵥ* C) ᵥ* H) + (x + out (tag s))) X

def decodeAt (H : HType) (E : AType) (x : Body k) (X : Batch k) (s : Secret k) : Finder k :=
  fun C ↦ f (save (feed k I tag P out H E x X s C))

def feedCost (n d w : ℕ) :=
  let a := d*(0+scaleCost w + adder w)+0+adder w
  a + (n*(d*(0+scaleCost w+adder w)+scaleCost w+adder w)+0+adder w)

theorem feed_gates (H : HType) (E : AType) (x : Body k) (X : Batch k) (s : Secret k) :
    BatchSize (codeWires k) W (feed k I tag P out H E x X s) (feedCost N D W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hc (i j) : Has (codeWires k) W (fun C ↦ C i j) 0 := by
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨((i,j),u),rfl⟩
  have hm (i j) : Has (codeWires k) W (fun C ↦ (C*H) i j)
      (D*(0+scaleCost W + adder W)) := by
    have h := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
      (fun l ↦ times hq (hc i l) (H l j)) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at h
    simpa only [Matrix.mul_apply,mul_comm (H _ j),scaleCost] using h
  constructor
  · intro i j
    by_cases h : I j = true
    · simp only [feed,fill,mix,Matrix.of_apply,h,ite_true,Matrix.sub_apply,Matrix.add_apply,
        sub_eq_add_neg,add_assoc]
      exact (plus hq (hm i j) (constant _)).budget (Nat.le_add_right _ _)
    simp only [feed,fill,mix,Matrix.of_apply,ite_eq_right h]
    exact (constant _).budget (Nat.zero_le _)
  intro j
  by_cases h : I j = true
  · simp only [feed,fill,joinBody,h,ite_true,Pi.add_apply,vecMul_vecMul]
    have hv := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
      (fun i ↦ times hq (hm i j) (binaryEmbed s i)) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hv
    exact (plus hq hv (constant _)).budget (Nat.le_add_left _ _)
  simp only [feed,fill,joinBody,ite_eq_right h]
  exact (constant _).budget (Nat.zero_le _)


noncomputable def feedPoly : Polynomial ℕ :=
  let w := (Polynomial.X+1)^2
  let d := (Polynomial.X+1)^3
  let n := Tangent.Clique.Direct.Flip.Original.size
  let u := w*(4*w+2)
  let v := w*(2*u)
  let a := d*(0+v+u)
  (n+1)*rowPolynomial*w*((a+0+u)+(n*(a+v+u)+0+u))

theorem decode_gates (H : HType) (E : AType) (x : Body k) (X : Batch k) (s : Secret k)
    (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    SmallFinder k (decodeAt k I f tag P out H E x X s) ((feedPoly+B).eval k) := by
  have hp : feedPoly.eval k = (N+1)*M*W*feedCost N D W := by
    simp only [feedPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
      Tangent.Clique.Direct.Flip.Original.size_eq,rowPolynomial_eval]
    rfl
  have hg : Builds (codeWires k) (pull (fun C ↦ save (feed k I tag P out H E x X s C))
      (StoredParity.Circuit.wires k)) (feedPoly.eval k) := by
    unfold StoredParity.Circuit.wires stored pull
    rw [Set.image_image,hp]
    simp only [Function.comp_def,readView_storeTranscript]
    exact bundle (feed_gates k I tag P out H E x X s)
  intro i
  have ht := (hf i).subst (fun C ↦ save (feed k I tag P out H E x X s C))
  unfold pull at ht
  rw [Set.image_singleton] at ht
  rw [Polynomial.eval_add]
  exact hg.series ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
