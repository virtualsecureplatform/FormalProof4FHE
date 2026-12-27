import FormalProof4FHE.LWE.GSWOneCircularFieldBlocksDesign

/-! # The freely accessible part of a packed family of GSW blocks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedBlocks
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open FieldBlocks (Design allowance)
open FreshBlockMean (shift move)
open PairCertificates (Admits Reads)
open FieldBlocks (edges)
open PairPacking (Packing)
open SummaryPairs (reaction)

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

local notation "Edge" => Fin (dimension k) × Fin (dimension k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable {s m : ℕ} (H : Fin s → Finset (Fin (dimension k)))

def away := (edges H Finset.univ)ᶜ

def free (v w : Y) := same k v w ∧ ∀ p ∈ away k H, detail k w p = detail k v p

noncomputable def chunk (v : Y) (i : Fin s) (p : Edge) :=
  if Meets (H i) p then detail k v p else 0

def event (i : Fin s) : Set (Fin s × Table) := {j | j.1 = i}

theorem untouched (v : Y) (i : Fin s) (u : Table) (p : Edge) (hp : ¬Meets (H i) p) :
    detail k (v + shift k (H i) u) p = detail k v p := by
  rw [detail,Pi.add_apply,FreshCertificates.ref,ite_eq_right hp,add_zero]
  rfl

theorem off (v : Y) (i : Fin s) (u : Table) (p : Edge) (hp : p ∈ away k H) :
    detail k (v + shift k (H i) u) p = detail k v p :=
  untouched k H v i u p fun he ↦ Finset.mem_compl.mp hp
    (FieldBlocks.mem.mpr ⟨i,Finset.mem_univ _,he⟩)

theorem constant_elsewhere (hp : Packing H m) (v : Y) (i j : Fin s) (hne : j ≠ i)
    (u : Table) : chunk k H (v + shift k (H j) u) i = chunk k H v i := by
  funext p
  unfold chunk
  split
  · next h =>
      apply untouched
      exact fun g ↦ hne (hp.2 j i _ _ h.2.2 g.1 g.2.1 h.1 h.2.1)
  rfl

theorem stable (v w : Y) (i : Fin s) (u : Table) :
    free k H v (w + shift k (H i) u) ↔ free k H v w := by
  have he : same k v (w + shift k (H i) u) ↔ same k v w := by
    rw [same,NativeHints.expose_add,FreshCertificates.hidden,add_zero]
    rfl
  rw [free,free,he]
  exact and_congr_right fun _ ↦ forall_congr' fun p ↦ forall_congr' fun h ↦
    by rw [off k H w i u p h]

theorem admits (hp : Packing H m) : Admits (free k H) (chunk k H) (event k) (move k H) :=
  ⟨fun _ ↦ ⟨rfl,fun _ _ ↦ rfl⟩,fun x y j ↦ stable k H x y j.1 j.2,
   fun y j i h ↦ constant_elsewhere k H hp y i j.1 h j.2⟩

theorem full {v w : Y} (hf : free k H v w) {S : Finset (Fin s)}
    (ha : ∀ i ∈ S, chunk k H w i = chunk k H v i) :
    PairPaths.Same k (away k H ∪ edges H S) w v := by
  apply FreshCertificates.full k hf.1
  intro p hp
  rcases Finset.mem_union.mp hp with h|h
  · exact hf.2 p h
  obtain ⟨i,hi,hp⟩ := FieldBlocks.mem.mp h
  simpa only [chunk,ite_eq_left hp] using congrFun (ha i hi) p

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedBlocks
