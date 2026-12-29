import FormalProof4FHE.LWE.GSWOneCircularVectorOnlyCost

/-! # One noisy vector in place of two auxiliary tables -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VectorOnly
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
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open AnchoredHint (attachOne)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open NativeTriangle (split_low split_large bits_fit scale_power)
open HelperEntropy (modulus_split)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## One vector with a scalar error and errors in all mask positions -/

section

variable {p d : ℕ} [NeZero p]
local notation "C" => Triangle.Index d
local notation "P" => ZMod p
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Plan" => Oriented.Plan d

def increment (a : ℕ) (o : Plan) (s : Bits d) (tag : Bool) : Mask :=
  if tag then ((2:P)^a) • MaskLift.linear s o else 0

def assemble (a : ℕ) (o : Plan) (s : Bits d) (f : Body) (G A : Mask) (tag : Bool) : Tri :=
  (rows (A + G + increment a o s tag),(bits s) ᵥ* rows A + f)

def effective (s : Bits d) (f : Body) (G : Mask) : Body :=
  f - (bits s) ᵥ* rows G

theorem small {L : ℕ} (s : Bits d) (f : Body) (G : Mask)
    (hf : ∀ c, (mag (f c)).natAbs ≤ L) (hg : ∀ c i, (mag (G c i)).natAbs ≤ L)
    (c : C) : (mag (effective s f G c)).natAbs ≤ (d+1)*L := by
  rw [effective,Pi.sub_apply,add_mul,one_mul,add_comm (d*L)]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hf _)
    (HelperEntropy.inner_bound s (rows G) _ (fun i j ↦ hg j i) c))

omit [NeZero p] in
theorem adjusted (a : ℕ) (o : Plan) (s : Bits d) (f : Body) (G A : Mask) :
    assemble a o s f G A true =
      TableSeed.entry a (A + G + increment a o s true) s (effective s f G) true := by
  have h := MaskLift.common a s (A+G) (MaskLift.linear s o) (MaskLift.linear_fits s o)
    (effective s f G)
  simp only [increment,ite_true,MaskLift.add] at h ⊢
  unfold assemble
  simp only [increment,ite_true]
  rw [h]
  refine Prod.ext rfl ?_
  simp only [TableSeed.entry,encode,Recycle.batch,Bool.false_eq_true,ite_false,
    add_zero,effective,show rows (A+G) = rows A + rows G by ext; rfl,vecMul_add]
  abel

end

/-! ## The law of the noisy linear vectors alone -/

section

variable {p d : ℕ} [NeZero p]
local notation "I" => Fin d
local notation "C" => Triangle.Index d
local notation "P" => ZMod p
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "vec" => Fin (d.choose 2) → Fin (d+1) → ZMod p
local notation "Box" => Fin (d.choose 2) → Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "Square" => Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "Plan" => Oriented.Plan d
local notation "key" s:arg => binaryEmbed (R := ZMod p) (attachOne s)

open AnchoredHint (headRow raw)

/-- The two endpoints are free coordinates. The constant coordinate is unused. -/
def unit (o : Plan) (c : C) : Square := Matrix.of fun i j ↦
  if i = (Oriented.other o c).succ ∧ j = (Oriented.owner o c).succ then 1 else 0

def matrix (a : ℕ) (o : Plan) (T : Box) (tag : Bool) (c : C) :=
  T c - (T c)ᵀ - if tag then ((2 : P)^a) • unit (p := p) o c else 0

def read (f : Body) (G : Mask) (Y : vec) : Tri :=
  (Matrix.of fun i c ↦ -Y c i.succ + G c i,fun c ↦ Y c 0 + f c)

def response (a : ℕ) (o : Plan) (s : Bits d) (f : Body) (G : Mask) (T : Box) (tag : Bool) : Tri :=
  read f G (fun c ↦ (matrix a o T tag c) *ᵥ (key s))

omit [NeZero p] in
theorem first (o : Plan) (s : Bits d) (c : C) :
    ((unit o c) *ᵥ (key s)) 0 = 0 := by
  simp [mulVec,dotProduct,unit,(Fin.succ_ne_zero (Oriented.other o c)).symm]

omit [NeZero p] in
theorem later (o : Plan) (s : Bits d) (c : C) (i : I) :
    ((unit o c) *ᵥ (key s)) i.succ = MaskLift.linear s o c i := by
  simp only [mulVec,dotProduct,unit,of_apply,ite_mul,one_mul,zero_mul,MaskLift.linear,
    Fin.succ_inj]
  split
  · rename_i h
    simp [h,AnchoredHint.tail]
  · rename_i h
    simp [h]

omit [NeZero p] in
theorem factor (a : ℕ) (o : Plan) (s : Bits d) (f : Body) (G : Mask) (T : Box) (tag : Bool) :
    response a o s f G T tag = read f (G + increment a o s tag) (raw s T) := by
  refine Prod.ext ?_ ?_
  · ext i c
    cases tag <;> simp [response,matrix,read,raw,sub_mulVec,smul_mulVec,later,increment]
    abel
  · funext c
    cases tag <;> simp [response,matrix,read,raw,sub_mulVec,smul_mulVec,first]

theorem law (a : ℕ) (o : Plan) (s : Bits d) (f : Body) (G : Mask) (tag : Bool) (F : Tri → ℝ) :
    (𝔼 T, F (response a o s f G T tag)) =
      𝔼 A, F (assemble a o s f G A tag) := by
  simp_rw [factor]
  rw [AnchoredHint.average s (fun X ↦ F (read f (G + increment a o s tag) X))]
  refine Fintype.expect_equiv rows.symm _ _ fun A ↦ congrArg F (Prod.ext ?_ ?_)
  · ext i c
    change -headRow ((bits s) ᵥ* A) (-A) c i.succ + (G + increment a o s tag : Mask) c i =
      (rows.symm A + G + increment a o s tag : Mask) c i
    simp only [headRow,Fin.cons_succ,show (-A) i c = -A i c by rfl,
      neg_neg,Pi.add_apply,add_assoc]
    rfl
  · funext c
    simp [read,headRow,assemble]

end

end FormalProof4FHE.LWE.GSWOneCircular.VectorOnly
