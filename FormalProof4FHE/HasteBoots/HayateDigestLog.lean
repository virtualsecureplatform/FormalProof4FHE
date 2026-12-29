module
public import FormalProof4FHE.HasteBoots.HayateArchiveRead
public import FormalProof4FHE.HasteBoots.HayateManifestReplies

@[expose] public section
/-!
# Stack and parameter digests in the actual verifier log

All checks refer to the ordinary verifier's recorded calls.
Each check identifies the bytes and a time at which the verifier
asked for them. The public parameter strings are the serialized
suffixes after their domain tags.
-/
namespace FormalProof4FHE.HasteBoots.HayateDigestLog

open InputIndexedOracle (Input World block)
open NativeTranscript (utf8)
open NativeRootMessage (Digest)
open HayateArchive (book cache capture remembered)
open HayateXofReader (Verifier run no_other)
open HayateWire (contents)
open HayateDomains (challenge)
open HayateLookupRead (Manifest)
open HayateGeometryBindings (stacked)
open HayateHashInputs (stackInput slotInput)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

abbrev Test := Input → Digest → Prop
def logged (old : Cache) : Test := fun x d => old x = some d

variable {n s : ℕ} {S : Type} (v : Verifier n S) (w : World) (u : S) (j : ℕ)

def asked : Test := fun x d => d = block w x 0 64 ∧
  ∃ i < j, ∃ a, v.ask i (run v w u i) = some a ∧ contents a = x

theorem recorded {x : Input} {d : Digest} (ok : logged (cache (book v w u j)) x d) :
    ¬ challenge x ∧ asked v w u j x d := by
  obtain ⟨tag,eq,i,lt,a,get,h⟩ := no_other (capture v) w (u,[]) j (remembered v w u j ok)
  change v.ask i (HayateArchive.result v w u i).1 = some a at get
  rw [HayateArchive.value] at get
  exact ⟨tag,eq,i,lt,a,get,h⟩

theorem receipt (x : Input) (d : Digest) (tag : ¬ challenge x) :
    logged (cache (book v w u j)) x d ↔ asked v w u j x d := by
  refine ⟨fun h => (recorded _ _ _ _ h).2,?_⟩
  rintro ⟨rfl,i,lt,a,get,rfl⟩
  rw [logged,cache,ite_eq_right tag,HayateArchive.found v w u j lt get]
  apply congrArg some
  funext k
  simp only [HayateRandomTape.leading,HayateArchive.page,block,Fin.val_castAdd,Nat.zero_add]

structure Stack (test : Test) (matrix : Digest) (vars : ℕ) (m : Manifest s) : Prop where
  helper : test (stackInput matrix vars 8) m.helper
  source : test (stackInput matrix (vars-3) 8) m.source
  slot : ∀ i : Fin s, test (slotInput m.source i.val) (m.roots i)

theorem stack_receipt (matrix : Digest) (vars : ℕ) (m : Manifest s) :
    Stack (logged (cache (book v w u j))) matrix vars m ↔ Stack (asked v w u j) matrix vars m := by
  constructor
  · intro h
    exact ⟨(recorded _ _ _ _ h.helper).2,(recorded _ _ _ _ h.source).2,
      fun i => (recorded _ _ _ _ (h.slot i)).2⟩
  intro h
  exact ⟨(receipt _ _ _ _ _ _ (HayateHashInputs.stacked _ _ _)).mpr h.helper,
    (receipt _ _ _ _ _ _ (HayateHashInputs.stacked _ _ _)).mpr h.source,
    fun i => (receipt _ _ _ _ _ _ (HayateHashInputs.slot _ _)).mpr (h.slot i)⟩

theorem bound {matrix : Digest} {vars : ℕ} {m : Manifest s}
    (h : Stack (asked v w u j) matrix vars m) :
    m = stacked s vars matrix (fun x => block w x 0 64) := by
  have slots : m.roots = fun i => block w (slotInput m.source i.val) 0 64 :=
    funext fun i => (h.slot i).1
  have source := h.source.1
  have helper := h.helper.1
  rw [stacked,← source,← helper,← slots]

def matrixInput (suffix : Input) := ([34] : Input) ++ utf8 "HasteBoots matrix-weighted WHIR v1" ++ suffix
def whirInput (suffix : Input) := ([29] : Input) ++ utf8 "HasteBoots WHIR parameters v1" ++ suffix
def liftInput (suffix : Input) := utf8 "HasteBoots LiftWHIR params v1" ++ suffix

end
end FormalProof4FHE.HasteBoots.HayateDigestLog
