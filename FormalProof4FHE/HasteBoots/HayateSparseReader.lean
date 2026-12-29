module
public import FormalProof4FHE.HasteBoots.HayateParsed
public import FormalProof4FHE.HasteBoots.HayateDeferredParser

@[expose] public section
/-!
# Building both opening plans from the observed messages

The verifier context contains the matrix context identifier,
row plan and lookup information. Its sparse requests can only
come from successful decoding at the current transcript page.
-/
namespace FormalProof4FHE.HasteBoots.HayateSparseReader

open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Early Late Seen)
open HayateStage (Stage)
open HayateStagePrefix (Format)
open HayateNamed (Schema)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update pool)
open HayateParcel (Parcel)
open HayateGkr (Output)
open HayateLabels (printer)
open HayatePublication (Policy project Index)
open HayateHistory (Page)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateNative (Batch Fused Prefixed Switching)
open HayateNativePrefix
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000


open HayateAnnouncements (Header Body Lift Plain)
open HayateSubmissions (Fields presented jobs)
open HayatePublicMessages (Contents Decoder Public sent)
open HayatePayload (parent child)
open HayateMessageRead (both pair_eq)
open HayateMultiplicity (lookup Provided)
open HayateBranches (announced)
open HayateReadProducts (Tables Maps Final start afterMain one common readProduct readGate readPrefix
  readGates readKeys)
open HayateHadamard (Data)
open HayateMatrix (Source)
open HayateEquality (Track)
open HayateReadOpening (Entry)
open NativeRootMessage (Digest)

open HayateReadPhases (Parts Registry)
open HayateSubmissions (single16 single17 singleKey fusedData prefixData keyData)
open HayatePublicMessages (main key)

open HayateNativeReader (Context rotate switch)
open HayateDeferredParser (readEntry Issued decoded)
open HayateAuthenticated (Main Key)
variable {r g : ℕ} {prof : Protocol16BlowupProfile}

structure Rotation (r : ℕ) where
  rows : HayateReadRows.Plan r
  inner : Digest
  lookup : Option (Registry r 17)
  matrix : Digest

structure Switch (r : ℕ) where
  rows : HayateReadRows.Plan r
  size : rows.count = r
  lookup : Option (Registry r 12)
  matrix : Digest

abbrev FusedPlan (b : Batch) := Rotation b.rows16 × Data b.rows16 18 17 16 b.pred ×
  (Fin b.gates → Maps b.rows16)
abbrev PrefixPlan (b : Batch) := Rotation b.rows17 × Data b.rows17 18 17 16 b.pred ×
  Final b.rows17 b.gates b.bits
abbrev KeyPlan (b : Batch) := Switch b.keyRows ×
  (Fin b.gates → Source b.keyRows 11 (Track.full 8).vars) ×
  Data b.keyRows 11 7 13 b.pred × (Fin b.gates → Tables b.keyRows 11 7)
abbrev One16 := Rotation 162 × Data 162 18 17 16 0 × Maps 162
abbrev One17 := Rotation 156 × Data 156 18 17 16 0 × Final 156 1 0
abbrev OneKey := Switch 39 × Source 39 11 (Track.full 8).vars × Data 39 11 7 13 0 × Tables 39 11 7

def Rotation.decode (a : Rotation r) (gates : ℕ) (z : Page) :
    HayateNativeReader.Rotation r :=
  ⟨a.rows,a.inner,a.lookup,readEntry a.rows a.matrix true gates z⟩

def Switch.decode (a : Switch r) (gates : ℕ) (z : Page) :
    HayateNativeReader.Switch r :=
  ⟨a.rows,a.size,a.lookup,readEntry a.rows a.matrix false gates z⟩

def fill {A : Type} (gates : ℕ) (provide : Context (Rotation r × A)) :
    Context (HayateNativeReader.Rotation r × A) :=
  fun z l => (provide z l).map fun a => (a.1.decode gates z,a.2)

def fillKey {A : Type} (gates : ℕ) (provide : Context (Switch r × A)) :
    Context (HayateNativeReader.Switch r × A) :=
  fun z l => (provide z l).map fun a => (a.1.decode gates z,a.2)

theorem rotation (a : Rotation r) (gates : ℕ) (z : Page) (u : Main prof r) (i : ℕ) :
    rotate (a.decode gates z) z i = some (HayateAnnouncements.main u i) ↔
      Issued a.rows a.matrix true gates z ⟨u.size,u.batch.req⟩ ∧
      HayateReadBatch.Sent (child z) u.batch.sent i ∧
      (20 ≤ i → a.rows.Opened (child z) u.batch.opened ∧
        (2 ≤ i-20 → a.rows.Sent (child z) "LiftWHIR batch DEEP evals" u.replies.first ∧
          a.rows.Sent (child z) "LiftWHIR batch DEEP evals round 2" u.replies.second) ∧
        (2+(r+2) ≤ i-20 → HayateReadWhir.Rotation (child z) u.y u.tail (i-20-2-(r+2)))) := by
  simp only [rotate, Rotation.decode, Option.bind_eq_some_iff, HayateReadOpening.main,
    and_assoc, ← decoded]
  constructor
  · rintro ⟨_,h,rfl,rest⟩
    exact ⟨h,rest⟩
  rintro ⟨h,rest⟩
  exact ⟨_,h,rfl,rest⟩

theorem switching (a : Switch (26*g+13)) (z : Page) (u : Key prof g) (i : ℕ) :
    switch (a.decode g z) z i = some (HayateAnnouncements.key u i) ↔
      Issued a.rows a.matrix false g z ⟨u.size,u.batch.req⟩ ∧
      HayateReadBatch.Sent (child z) u.batch.sent i ∧
      (13 ≤ i → a.rows.plain (child z) a.size = some u.batch.opened ∧
        (1 ≤ i-13 → HayateReadWhir.Switching (child z) u.y u.tail (i-13-1))) := by
  simp only [switch, Switch.decode, Option.bind_eq_some_iff, HayateReadOpening.key,
    and_assoc, ← decoded]
  constructor
  · rintro ⟨_,h,rfl,rest⟩
    exact ⟨h,rest⟩
  rintro ⟨h,rest⟩
  exact ⟨_,h,rfl,rest⟩

end
end FormalProof4FHE.HasteBoots.HayateSparseReader
