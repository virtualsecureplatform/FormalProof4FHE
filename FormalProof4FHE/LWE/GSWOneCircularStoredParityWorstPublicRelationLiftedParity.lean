import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedPartition

/-! # Messages computed from relative parities across disjoint secret blocks -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub

abbrev Links {r : ℕ → ℕ} (k : ℕ) := Fin (dimension k - r k) → Option (Fin (r k))
variable (links : Links (r := r) k)

def changeBits (a : U) (y : Y) : Y := fun j ↦
  y j ^^ ((links j).elim false a)

theorem cancel (a : U) (y : Y) :
    changeBits k links a (changeBits k links a y) = y := by
  funext j
  unfold changeBits
  cases y j <;> cases (links j).elim false a <;> rfl

def relabel (a : U) : Equiv.Perm (Y) :=
  ⟨changeBits k links a,changeBits k links a,cancel k links a,cancel k links a⟩

def labelOf (s : Secret k) : Y :=
  let z := (merge).symm s
  changeBits k links z.1 z.2

theorem label_join (a : U) (y : Y) :
    labelOf k e links (merge (a,changeBits k links a y)) = y := by
  simp only [labelOf,Equiv.symm_apply_apply,cancel]

def linear (y : Y) : Coefficients k (r k) := fun i j ↦
  Sum.elim (fun l ↦ (Pi.single l (1:R) : Fin (r k) → R) i)
    (fun l ↦ (links l).elim 0 (fun h ↦ (Pi.single h (if y l then (-1:R) else 1) : Fin (r k) → R) i)) (e.symm j)

def bias (y : Y) : V := fun j ↦
  Sum.elim (fun _ ↦ 0) (binaryEmbed y) (e.symm j)

theorem parity_affine (y : Y) (a : U) :
    binaryEmbed (merge (a,changeBits k links a y)) = binaryEmbed a ᵥ* linear k e links y +
      bias k e y := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i with
  | inl i =>
    simp only [Pi.add_apply,vecMul,linear,bias,Equiv.symm_apply_apply,Sum.elim_inl,
      dotProduct_single,mul_one,add_zero]
    simp [binaryEmbed,Restriction.join]
  | inr j =>
    cases hj : links j with
    | none => simp [linear,bias,vecMul,binaryEmbed,Restriction.join,changeBits,hj,dotProduct]
    | some i =>
      cases hy : y j <;> cases ha : a i <;>
        simp [linear,bias,vecMul,binaryEmbed,Restriction.join,changeBits,hj,ha,hy,dotProduct_single]

def LabelList (q : ℕ) (m : Secret k → Secret k) :=
  ∃ (book : Y → Fin q → Secret k) (pick : Secret k → Fin q),
    ∀ s, m s = book (labelOf k e links s) (pick s)

theorem parity_partition {q : ℕ} {m : Secret k → Secret k} (h : LabelList k e links q m) :
    Partitioned k e q m := by
  obtain ⟨book,pick,hp⟩ := h
  refine ⟨relabel k links,fun y ↦ ⟨fun _ ↦ linear k e links y,fun _ ↦ bias k e y,book y,
    fun a ↦ pick (merge (a,changeBits k links a y)),fun a ↦ ⟨parity_affine k e links y a,?_⟩⟩⟩
  change m (merge (a,changeBits k links a y)) = _
  rw [hp,label_join]

theorem parity_secure (hl : Hard r) (B P : Polynomial ℕ) (G : ∀ j, Algorithm j)
    (hg : ∀ j, FitsAll j (G j) (B.eval j)) (D : ∀ j, LayoutAt r j)
    (J : ∀ j, Links (r := r) j) (m : ∀ j, Secret j → Secret j)
    (hm : ∀ᶠ j in Filter.atTop, LabelList j (D j) (J j) (P.eval j) (m j)) :
    negligible (fun j ↦ ENNReal.ofReal (attempt j (G j)
      (fun s ↦ gadgetBlock j *ᵥ message j (m j s) s))) := by
  apply partition_secure hl B P G hg D m
  filter_upwards [hm] with j hj
  exact parity_partition j (D j) (J j) hj

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
