module
public import FormalProof4FHE.HasteBoots.HayateReadPhases

@[expose] public section
/-!
# The six native phase readers

The supplied information consists of source maps, initial commitments,
public parameters, lookup layouts and sparse requests. The messages,
multiplicities, row claims at the folded point, DEEP answers, extension
roots, OOD evaluations and final polynomials are read at their actual
positions in the parent or child transcript.
-/
namespace FormalProof4FHE.HasteBoots.HayateNativeReader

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

variable {r k g : ℕ}

structure Rotation (r : ℕ) where
  rows : HayateReadRows.Plan r
  inner : Digest
  lookup : Option (Registry r 17)
  requests : Option (Entry r)

structure Switch (r : ℕ) where
  rows : HayateReadRows.Plan r
  size : rows.count = r
  lookup : Option (Registry r 12)
  requests : Option (Entry r)

def header (p : HayateReadRows.Plan r) : Header :=
  ⟨p.count,HayatePublicLayout.shape p.layout⟩

def rotate (p : Rotation r) (z : Page) (i : ℕ) :=
  p.requests.bind fun req => HayateReadOpening.rotation (child z) p.rows req i

def switch (p : Switch r) (z : Page) (i : ℕ) :=
  p.requests.bind fun req => HayateReadOpening.switching (child z) p.rows p.size req i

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

variable (prof : Protocol16BlowupProfile)

def fused (b : Batch) (z : Page) (a : FusedPlan b) :
    Parts (main prof b.limits.2.1 b.size) (fusedData (g := g) b) where
  header := header a.1.rows
  introAt := common (parent z) start a.2.1
  registry := a.1.lookup
  finalAt := readGates (parent z) (start.shift 17 6) a.2.2
  opening := rotate a.1 z

def prefixed (b : Batch) (z : Page) (a : PrefixPlan b) :
    Parts (main prof b.limits.2.2 b.size) (prefixData (g := g) b) where
  header := header a.1.rows
  introAt := common (parent z) start a.2.1
  registry := a.1.lookup
  finalAt := readPrefix (parent z) (start.shift 17 6) a.2.2
  opening := rotate a.1 z

def switching (b : Batch) (size : r ≤ 138*1024+192) (pre : Bool) (z : Page) (a : KeyPlan b) :
    Parts (key prof size b.size) (keyData (g := g) b) where
  header := header a.1.rows
  introAt i :=
    let o := afterMain pre b.gates b.bits
    both Prod.mk (some a.2.1) (common (parent z) o a.2.2.1
      (i-(HayateCollect.calls (List.replicate 8 false) b.gates).length))
  registry := a.1.lookup
  finalAt := readKeys (parent z) ((afterMain pre b.gates b.bits).shift 7 6) a.2.2.2
  opening := switch a.1 z

def one16 (z : Page) (a : One16) :
    Parts (main (r := 162) (k := 1) prof (by decide) (by decide)) (single16 (g := g)) where
  header := header a.1.rows
  introAt := one (parent z) start a.2.1
  registry := a.1.lookup
  finalAt := readGate (parent z) (start.shift 17 1) a.2.2
  opening := rotate a.1 z

def one17 (z : Page) (a : One17) :
    Parts (main (r := 156) (k := 1) prof (by decide) (by decide)) (single17 (g := g)) where
  header := header a.1.rows
  introAt := one (parent z) start a.2.1
  registry := a.1.lookup
  finalAt := readPrefix (parent z) (start.shift 17 1) a.2.2
  opening := rotate a.1 z

def oneKey (size : r ≤ 138*1024+192) (pre : Bool) (z : Page) (a : OneKey) :
    Parts (key (k := 1) prof size (by decide)) (singleKey (g := g)) where
  header := header a.1.rows
  introAt i := both Prod.mk (some a.2.1)
    (one (parent z) (afterMain pre 1 0) a.2.2.1 (i-8))
  registry := a.1.lookup
  finalAt := readProduct (parent z) ((afterMain pre 1 0).shift 7 1) a.2.2.2
  opening := switch a.1 z

abbrev Context (A : Type) := Page → List Tape → Option A

variable {P X Y : Type} {d j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}


variable {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b} {A : Type}

def reader (slot : ℕ) (run : Page → A → Parts s f) (provide : Context A) : Decoder s f :=
  HayateReadPhases.decoder s f slot (fun z l => (provide z l).map (run z))

theorem parsed (slot : ℕ) (run : Page → A → Parts s f) (provide : Context A)
    (i : Index v) (z : Page) (l : List Tape) (x : s.Source) (q : P) :
    reader slot run provide i z l = some (sent s f x q l) ↔
      ∃ info, provide z l = some info ∧
        HayateReadPhases.Matches s f slot z l (run z info) x q := by
  rw [reader,HayateReadPhases.decoded]
  cases h : provide z l <;> simp

end
end FormalProof4FHE.HasteBoots.HayateNativeReader
