module
public import FormalProof4FHE.HasteBoots.HayateDeferredPadding

@[expose] public section
/-!
# Interpreting the deferred row layout

Eight logical rows of a lifted table may use a physical row
several times or select a zero row. Before using low-variable
weights, check the three high-variable matrix folds against the
parent's top-level values. The plain opening has one row.
-/
namespace FormalProof4FHE.HasteBoots.HayateDeferredLayout

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open TranscriptFrame (Frame decodeAll)
open NativePrefixCodec (Codec usize fixed product readCount)
open NativeUsizeMessage (Usize)
open NativeExactCodec (read)
open WhirMultiProof (Raw raw array baseValue)
open WhirProofBytes (word)
open HayateLeaves (Sextic decode)
open HayateGoldSix (K basis)
open HayateProfiles (Tape)
open HayateHistory (Page)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


open HayateMessageBytes (tuple extension)
open HayatePayload (Stream child parent fields atSlot get found collect collected prefixed ordinal)
open HayateMessageRead (Supplied supplied both both_eq pair_eq whenReady ready mask masked slots)
open NativeByteCodec (digest)
open NativeRootMessage (Digest)
open WhirProofBytes (index Vec Index)
open NativePrefixCodec (vector)
open HayateOpeningScript (Replies)
open HayateBatchFold (Requests)
open HayateBatchScript (Batch bill)
open HayateBatchPrefix (visible)
open HayateStageMessages (published)
open HayateWhirMessages (atTime)
open HayateReadRows (Plan)
open HayateReadBatch (stage)
open HayateStagePrefix (Size)
open HayateOpeningMessages (lift plain)
open HayateAnnouncements (Body Lift Plain)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirEnvelope (optional)
open HayateBase (up)
open HayateAtomic (F)

open HayateDeferredBytes (Question Questions Tables Evaluations Transforms)
open HayateMatrix (Point Table)
open WhirSharedSumcheck (dot)
open WhirAuxLinear (combine)
open Finset
open HayateDeferredWeights (coefficient)
variable {r : ℕ}
open HayateReadOpening (Entry)

open HayateDeferredOrder (Column Stage Stages)
open HayateDeferredBytes (Layout)
open HayateDeferredWeights (point)
variable {p : Plan r}

variable {A : Type}

def item (v : Vec A) (i : ℕ) (d : A) := v.val[i]?.getD d

def empty : Vec A := ⟨[],by simp⟩

def sub (v : Vec (Vec A)) (i : ℕ) := item v i empty

theorem at_index (v : Vec A) (i : ℕ) (d : A) (h : i < v.val.length) :
    item v i d = v.val[i] := by simp [item,h]

def expands (l : Layout) (flat : Vec Raw) : Table 3 :=
  fun cell lane =>
    match item l.2 (FlatMatrixFold.index 3 cell).val none with
    | none => 0
    | some j => baseValue (item flat (8*j.val+lane.val) 0)

def Fits (n : ℕ) (l : Layout) :=
  l.1.val = n ∧ 0 < n ∧ n ≤ 8 ∧ l.2.val.length = 8 ∧
    (∀ j, some j ∈ l.2.val → j.val < n) ∧
    (∀ j : Fin n, ∃ k, some k ∈ l.2.val ∧ k.val = j.val)

theorem selected (n : ℕ) (l : Layout) (flat : Vec Raw) (size : flat.val.length = 8*n)
    (fit : Fits n l) (cell : MatrixFold.Cube 3) (lane : Fin 8) (j : Usize)
    (h : l.2.val[(FlatMatrixFold.index 3 cell).val]? = some (some j)) :
    ∃ i : Fin flat.val.length, i.val = 8*j.val+lane.val ∧
      expands l flat cell lane = baseValue flat.val[i.val] := by
  have bound := fit.2.2.2.2.1 j (List.mem_of_getElem? h)
  have hi : 8*j.val+lane.val < flat.val.length := by omega
  refine ⟨⟨_,hi⟩,rfl,?_⟩
  simp only [expands,item,h,Option.getD_some,List.getElem?_eq_getElem hi]

theorem zero (l : Layout) (flat : Vec Raw) (cell : MatrixFold.Cube 3) (lane : Fin 8)
    (h : l.2.val[(FlatMatrixFold.index 3 cell).val]? = some none) :
    expands l flat cell lane = 0 := by
  simp only [expands,item,h,Option.getD_some]

def Top (q : Question) (l : Layout) (phys parent : Vec Raw) :=
  ∀ lane : Fin 8, (point q 3 15).fold (expands l phys) lane = baseValue (item parent lane.val 0)

def QueryOK (lift : Bool) (q : Question) :=
  q.val.length = (if lift then 18 else 8) ∧ ∀ pair ∈ q.val, ∀ i : Fin 64,
    (pair.1 i).val < NativeFields.goldilocksModulus ∧
    (pair.2 i).val < NativeFields.goldilocksModulus

def Canonical (v : Vec Raw) :=
  ∀ x ∈ v.val, x.val < NativeFields.goldilocksModulus

def Values (layout : Option Layout) (n : ℕ) (q : Question) (phys top : Vec Raw) :=
  phys.val.length = 8*n ∧ top.val.length = 8 ∧ Canonical phys ∧ Canonical top ∧
    match layout with
    | none => n = 1 ∧ phys = top
    | some l => Top q l phys top

structure Source (p : Plan r) where
  claim : HayateDeferredBytes.Claim
  transforms : Option Transforms
  layout : Option (Fin p.count → Layout)
  physical : Evaluations

def readSource (p : Plan r) (ctx : Digest) (lift : Bool) (z : Page) : Option (Source p) :=
  (HayateDeferredBytes.claims p ctx (if lift then 0 else 1) z).bind fun claim =>
    (HayateDeferredBytes.virtual z).bind fun transforms =>
      if lift then
        both (fun layout rows => ⟨claim,transforms,some layout,rows⟩)
          (HayateDeferredBytes.rowMaps p z) (HayateDeferredBytes.rows z)
      else some ⟨claim,transforms,none,claim.2.2⟩

theorem main (p : Plan r) (ctx : Digest) (z : Page) (c : HayateDeferredBytes.Claim)
    (t : Option Transforms) (l : Fin p.count → Layout) (w : Evaluations) :
    readSource p ctx true z = some ⟨c,t,some l,w⟩ ↔
      HayateDeferredBytes.claims p ctx 0 z = some c ∧ HayateDeferredBytes.virtual z = some t ∧
      HayateDeferredBytes.rowMaps p z = some l ∧ HayateDeferredBytes.rows z = some w := by
  simp only [readSource,ite_true,both,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    Source.mk.injEq,Option.some.injEq]
  constructor
  · rintro ⟨c',hc,t',ht,l',hl,w',hw,rfl,rfl,rfl,rfl⟩
    exact ⟨hc,ht,hl,hw⟩
  rintro ⟨hc,ht,hl,hw⟩
  exact ⟨c,hc,t,ht,l,hl,w,hw,rfl,rfl,rfl,rfl⟩

theorem key (p : Plan r) (ctx : Digest) (z : Page) (c : HayateDeferredBytes.Claim)
    (t : Option Transforms) :
    readSource p ctx false z = some ⟨c,t,none,c.2.2⟩ ↔
      HayateDeferredBytes.claims p ctx 1 z = some c ∧ HayateDeferredBytes.virtual z = some t := by
  simp only [readSource,Bool.false_eq_true,ite_false,Option.bind_eq_some_iff,Source.mk.injEq,
    Option.some.injEq]
  constructor
  · rintro ⟨c',hc,t',ht,rfl,rfl,_⟩
    exact ⟨hc,ht⟩
  rintro ⟨hc,ht⟩
  exact ⟨c,hc,t,ht,rfl,rfl,trivial,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateDeferredLayout
