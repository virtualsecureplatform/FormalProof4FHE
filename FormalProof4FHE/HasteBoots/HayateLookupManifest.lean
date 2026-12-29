module
public import FormalProof4FHE.HasteBoots.HayateLookupRead

@[expose] public section
/-!
# Every source commitment occurs in the lookup header

The helper, source identifier and all ordered commitments are
unique, even for repeated uses of a digit or a borrow flag.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupManifest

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
open HayateLookupRead (Manifest bound record ordered Declared readPlan)

def Covers (spec : Fin j → Spec s) :=
  ∀ a : Fin s, ∃ i, ∃ k, (spec i).slots k = a

theorem rotation : Covers main := by
  unfold Covers
  decide

theorem switching : Covers key := by
  unfold Covers
  decide

def Sent (spec : Fin j → Spec s) (n offset : ℕ) (z : Page) (m : Manifest s) :=
  ∀ i, record z (offset+i.val) = some (bound m (spec i) n)

variable {spec : Fin j → Spec s} {n offset : ℕ} {z : Page}

theorem same {m l : Manifest s} (left : Sent spec n offset z m)
    (right : Sent spec n offset z l) (i : Fin j) (k : Fin ((spec i).table.degree+1)) :
    m.helper = l.helper ∧ m.source = l.source ∧ m.roots ((spec i).slots k) = l.roots ((spec i).slots k) := by
  have h := Option.some.inj ((left i).symm.trans (right i))
  refine ⟨congrArg (fun u => u.2.2.1) h,?_⟩
  have eq := congrArg (fun u => u.2.2.2.val[k.val]?) h
  rw [ordered,ordered] at eq
  exact Prod.mk.inj (Option.some.inj eq)

theorem unique (pos : 0 < s) (all : Covers spec) {m l : Manifest s}
    (left : Sent spec n offset z m) (right : Sent spec n offset z l) : m = l := by
  obtain ⟨i,k,_⟩ := all ⟨0,pos⟩
  obtain ⟨h,g,_⟩ := same left right i k
  have roots : m.roots = l.roots := by
    funext a
    obtain ⟨i,k,rfl⟩ := all a
    exact (same left right i k).2.2
  cases m
  cases l
  congr

theorem determined (pos : 0 < s) (all : Covers spec) {h : j < 2^64} {slot i : ℕ}
    (ok : Declared spec h n slot offset z i) :
    ∃! m, Sent spec n offset z m := by
  obtain ⟨m,hm⟩ := ok.same
  exact ⟨m,hm,fun _ h => unique pos all h hm⟩

end
end FormalProof4FHE.HasteBoots.HayateLookupManifest
