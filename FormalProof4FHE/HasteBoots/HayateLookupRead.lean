module
public import FormalProof4FHE.HasteBoots.HayateLookupWire
public import FormalProof4FHE.HasteBoots.HayateLookupSources

@[expose] public section
/-!
# Checking the public lookup registry against the parent

All requests are determined by the role and gate count. Each slot
uses the same pair of context and commitment at every occurrence.
The request indices are read on the active child, up to and including
the request on which the current challenge is made.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupRead

open WhirMultiProof (Raw baseValue)
open HayateRadix (p)
open HayateBase (up)
open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateLookupTables (Table lo hi guard first middle last raw)
open HayateMultiplicity (Request Plan)
open HayateBundles (Tuple)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

variable {s j r : ℕ} {I : Type}
open HayateLookupRequests (Sources Spec plan main key digit flag Affine)
open InputIndexedOracle (Input)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayatePayload (Stream parent child ordinal atSlot fields get found)
open NativePrefixCodec (Codec fixed product vector usize)
open WhirProofBytes (word Vec)
open NativeUsizeMessage (Usize)
open WhirEnvelope (optional)
open NativeRootMessage (Digest)
open NativeByteCodec (digest)
open HayateLookupWire (pack index describe requests affine backend)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateLocations (Version count keyCount)
open HayateNative (Batch)
open HayateReadPhases (Registry)
open HayateMultiplicity (lookup Provided)

structure Manifest (s : ℕ) where
  helper : Digest
  source : Digest
  roots : Fin s → Digest

def bound (m : Manifest s) (t : Spec s) (n : ℕ) : HayateLookupWire.Backend :=
  (describe n t.table,index 6,m.helper,pack
    (fun i => (m.source,m.roots (t.slots i))) (HayateLookupWire.small t.table).1)

def record (z : Page) (i : ℕ) :=
  get (parent z) "packed canonical backend extension tuple lookup v1" i backend id

theorem received (z : Page) (i : ℕ) (m : Manifest s) (t : Spec s) (n : ℕ) :
    record z i = some (bound m t n) ↔
      atSlot (parent z) "packed canonical backend extension tuple lookup v1" i =
        some (backend.encode (bound m t n)) := by
  simp only [record,found,id_eq,exists_eq_right]

theorem ordered (m : Manifest s) (t : Spec s) (n : ℕ) (i : Fin (t.table.degree+1)) :
    (bound m t n).2.2.2.val[i.val]? = some (m.source,m.roots (t.slots i)) := by
  simp only [bound,pack,List.getElem?_ofFn,i.isLt,↓reduceDIte,Fin.eta]

def sequenceAt (j i : ℕ) := (List.range (min j (i/2+1))).map ordinal

theorem before_hash (k : ℕ) (h : k < j) :
    sequenceAt j (2*k) = (List.range (k+1)).map ordinal ∧
    sequenceAt j (2*k+1) = (List.range (k+1)).map ordinal := by
  simp only [sequenceAt,show 2*k/2 = k by omega,show (2*k+1)/2 = k by omega,
    min_eq_right (show k+1 ≤ j by omega),and_self]

theorem complete (i : ℕ) (h : 2*j ≤ i) :
    sequenceAt j i = (List.range j).map ordinal := by
  rw [sequenceAt,min_eq_left (by omega)]

def linearBytes := affine main (by decide)

structure Declared (spec : Fin j → Spec s) (h : j < 2^64) (n slot offset : ℕ)
    (z : Page) (i : ℕ) : Prop where
  fits : n < 2^64
  request : atSlot (parent z) "canonical mult-gkr extension lookups v1" slot =
    some (requests spec h n)
  virtual : fields "canonical mult-gkr virtual linear v1" (parent z) = [linearBytes]
  same : ∃ m : Manifest s, ∀ a, record z (offset+a.val) = some (bound m (spec a) n)
  order : fields "shared lookup challenge request" (child z) = sequenceAt j i

def readPlan (spec : Fin (j+1) → Spec s) (a : Sources s (Tuple r)) (h : j+1 < 2^64)
    (n slot offset : ℕ) (z : Page) (i : ℕ) : Option (Registry r j) :=
  if Declared spec h n slot offset z i then some ⟨j+1,plan spec a h⟩ else none

theorem checked (spec : Fin (j+1) → Spec s) (a : Sources s (Tuple r)) (h : j+1 < 2^64)
    (n slot offset : ℕ) (z : Page) (i : ℕ) (t : Registry r j) :
    readPlan spec a h n slot offset z i = some t ↔
      Declared spec h n slot offset z i ∧ ⟨j+1,plan spec a h⟩ = t := by
  by_cases ok : Declared spec h n slot offset z i <;> simp [readPlan,ok]

theorem decoded (spec : Fin (j+1) → Spec s) (a : Sources s (Tuple r)) (h : j+1 < 2^64)
    (n slot offset : ℕ) (z : Page) (i d : ℕ) (t : HayateGkr.Data (Tuple r) j d) :
    HayateReadPhases.mid d slot z (readPlan spec a h n slot offset z i) i =
        some (HayateBranches.announced t i) ↔
      Declared spec h n slot offset z i ∧ Provided (plan spec a h) (parent z) slot t.tasks ∧
        (2*(j+1) ≤ i → HayateGkrMessages.Sent (child z) h t.path (i-2*(j+1))) := by
  rw [HayateReadPhases.mid,Option.bind_eq_some_iff]
  simp only [checked]
  constructor
  · rintro ⟨_,⟨ok,rfl⟩,m⟩
    exact ⟨ok,(HayateMultiplicity.decoded _ _ _ _ _).mp m⟩
  rintro ⟨ok,m⟩
  exact ⟨_,⟨ok,rfl⟩,(HayateMultiplicity.decoded _ _ _ _ _).mpr m⟩

def rotation (v : Version) (k e : ℕ) :=
  readPlan main (HayateLookupSources.rotation v k e) (by decide) (2^e*2^21) 0 0

def switching (v : Version) (k e : ℕ) :=
  readPlan key (HayateLookupSources.switched v k e) (by decide) (k*2^11) 1 18

end
end FormalProof4FHE.HasteBoots.HayateLookupRead
