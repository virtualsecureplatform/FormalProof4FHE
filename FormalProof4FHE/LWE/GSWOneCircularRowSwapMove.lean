import FormalProof4FHE.LWE.GSWOneCircularRowSwapSecurity

/-! # Changing the order of whole control rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open WordSwap (Apart side opposite)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Col" => Fin (count k)
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)
local notation "O" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)
local notation "Which" => Fin u ↪ Fin l
local notation "SmallKey" => Bits l
local notation "Block" => Matrix (Fin u) (Fin (count k)) (ZMod (modulus k))

noncomputable def exterior (P : Pool) (X : Obs) : Obs :=
  (fun i j ↦ if Control k j ∧ (∃ a, P a = i) then 0 else X.1 i j,
   fun j ↦ if Control k j then 0 else X.2 j)

noncomputable def row (X : Obs) (i : Fin N) : Body :=
  fun j ↦ if Control k j then X.1 i j else 0

def Moves (P : Pool) (m : SmallKey) (X Y : Obs) :=
  exterior k P X = exterior k P Y ∧ X.2 = Y.2 ∧
    ∀ i t, row k X (P (i,t)) = row k Y (P (i,t ^^ m i))

/-- The partition may be selected after seeing all unpaired masks
and the full public key. Equal labels allow the corresponding flips. -/
def Codes (b : ℕ) (P : Pool) (D : offer) :=
  ∀ E : Obs, ∃ z : SmallKey → Fin b, ∀ x y, z x = z y →
    ∀ X Y, exterior k P X = E → Moves k P (Parity.combine x y) X Y →
      accept (rawTest D) X = accept (rawTest D) Y

noncomputable def expand (a : Which) (x : Tickets) : SmallKey :=
  Function.extend a x (fun _ ↦ false)

theorem expand_at (a : Which) (x : Tickets) (i : Fin u) : expand a x (a i) = x i :=
  a.injective.extend_apply _ _ _

theorem expand_out (a : Which) (x : Tickets) (i : Fin l) (hi : ¬ ∃ j, a j = i) :
    expand a x i = false := by
  simp [expand,Function.extend,hi]

variable (P : Fin l × Bool ↪ Fin (dimension k)) (a : Fin u ↪ Fin l) (p : Bits u)
local notation "L" => side P a p
local notation "R" => side P a (opposite p)

noncomputable def showAt (Y : O) (A : Mask) (T : Block) (v : Body) (x : Tickets) : Obs :=
  Affine.Digits.Splice.select k (active k)
    (place L R A T x,v) (unpack g pub Y)

theorem visible (Y : O) (A : Mask) (T : Block) (v : Body) (x : Tickets) (i : Fin N) (j : Col) :
    (showAt k P a p Y A T v x).1 i j =
      if Control k j then place L R A T x i j else (unpack g pub Y).1 i j := by
  simp [showAt,Affine.Digits.Splice.select,active]

theorem seen (Y : O) (A : Mask) (T : Block) (v : Body) (x : Tickets) :
    exterior k P (showAt k P a p Y A T v x) =
      exterior k P (Affine.Digits.Splice.select k (active k) (A,0) (unpack g pub Y)) := by
  apply Prod.ext
  · apply Matrix.ext
    intro i j
    simp only [exterior,visible]
    by_cases hj : Control k j
    · by_cases hi : ∃ z, P z = i
      · simp [hj,hi]
      have ha (b) : i ≠ L b ∧ i ≠ R b :=
        ⟨fun h ↦ hi ⟨_,h.symm⟩,fun h ↦ hi ⟨_,h.symm⟩⟩
      simp [hj,hi,other L R A T x i ha,Affine.Digits.Splice.select,active]
    simp [hj,Affine.Digits.Splice.select,active]
  funext j
  by_cases hj : Control k j <;> simp [hj,exterior,showAt,Affine.Digits.Splice.select,active]

theorem placed (A : Mask) (T : Block) (x : Tickets) (i : Fin u) (t : Bool) (j : Col) :
    place L R A T x (P (a i,t)) j =
      A (L i) j + (if t ^^ p i ^^ x i then T i j else 0) := by
  by_cases ht : t = p i
  · subst t
    simpa only [Bool.xor_self,Bool.false_xor] using!
      first L R (WordSwap.apart P a p) A T x i j
  have ho : t = opposite p i := by
    cases t <;> cases hp : p i <;> simp [WordSwap.opposite,hp] at ht ⊢
  rw [ho,← WordSwap.side_apply,second L R (WordSwap.apart P a p)]
  cases hp : p i <;> cases hx : x i <;> simp [WordSwap.opposite,hp]

theorem moves (Y : O) (A : Mask) (T : Block) (v : Body) (x y : Tickets) :
    Moves k P (Parity.combine (expand a x) (expand a y))
      (showAt k P a p Y A T v x) (showAt k P a p Y A T v y) := by
  refine ⟨(seen k P a p Y A T v x).trans (seen k P a p Y A T v y).symm,rfl,?_⟩
  intro i t
  funext j
  simp only [row,visible,Parity.combine]
  by_cases hi : ∃ b, a b = i
  · obtain ⟨b,rfl⟩ := hi
    rw [expand_at,expand_at,placed,placed]
    have he : (t ^^ p b ^^ x b) = (t ^^ (x b ^^ y b) ^^ p b ^^ y b) := by
      cases t <;> cases p b <;> cases x b <;> cases y b <;> rfl
    by_cases hj : Control k j <;> simp [hj,he]
  have hh (b) : P (i,t) ≠ L b ∧ P (i,t) ≠ R b := by
    constructor <;> intro h <;> exact hi ⟨b,(Prod.mk.inj (P.injective h)).1.symm⟩
  simp only [expand_out _ _ _ hi,Bool.xor_false,other L R _ _ _ _ hh]

theorem combined_value (D : offer) (Y : O) (A : Mask) (T : Block) (v : Body) (x : Tickets) :
    accept (rawTest (combined k (active k) D Y)) (place L R A T x,v) =
      accept (rawTest D) (showAt k P a p Y A T v x) := by
  simp only [NativeParity.accept,liftObserver,combined,NativeAux.combine,showAt,
    unpack,readView_storeTranscript]

theorem local_of_codes (D : offer) {b : ℕ} (h : Codes k b P D) :
    Local k b L R D := by
  intro Y A
  obtain ⟨z,hz⟩ := h
    (exterior k P (Affine.Digits.Splice.select k (active k) (A,0) (unpack g pub Y)))
  let r := z ∘ expand a
  refine ⟨r,Function.invFun r,?_⟩
  intro x T v
  rw [combined_value,combined_value]
  exact hz _ _ (Function.invFun_eq (f := r) ⟨x,rfl⟩).symm _ _
    (seen k P a p Y A T v x) (moves k P a p Y A T v x _)

end

end FormalProof4FHE.LWE.GSWOneCircular.RowSwap
