module
public import FormalProof4FHE.HasteBoots.HayateExecutionJournal
public import FormalProof4FHE.HasteBoots.HayateWireBytes

@[expose] public section
/-!
# Connecting native wire selectors to the verified statements

The journal embeds the actual public NAND program and the gate
ciphertexts that the wired verifier read. It compares each
resolved operand and output with the public statement fixture.
-/
namespace FormalProof4FHE.HasteBoots.HayateWiredJournal

open InputIndexedOracle (Input)
open NativePrefixCodec (Codec product usize)
open NativeExactCodec (read_iff)
open NativeUsizeMessage (Usize)
open HayateFixtureWire (Blob blob data)
open HayateWireSelectors (Program)
open HayateStatementWords (Cipher Key)
open HayateCircuit (Claim)
open HayatePublicClaim (recorded normal)
open HayateWireFrames (accept transfers)
open HayateLocations (Version)
set_option maxRecDepth 23500
set_option maxHeartbeats 1800000

abbrev Raw := Usize × Usize × Blob

def codec : Codec Raw := product usize (product usize blob)

variable (x : Raw) (r : HayateFixture.Result)

abbrev Wires := Program x.1.val r.raw.1.count x.2.1.val × (Fin r.raw.1.count → Cipher)

def wireCodec : Codec (Wires x r) :=
  HayateWireBytes.pair x.1.isLt (Nat.lt_of_le_of_lt r.raw.1.small (by decide)) x.2.1.isLt

def refs (w : Wires x r) : Prop :=
  ∀ i, w.1.reference w.2 i = some ((data r.raw).gates i)

instance (w : Wires x r) : Decidable (refs x r w) := by unfold refs; infer_instance

def Valid (w : Wires x r) : Prop :=
  r.raw.1.layout = .prefixed ∧ (wireCodec x r).encode w = x.2.2.val ∧
  accept w.1 w.2 r.parsed.x r.parsed.y = true ∧ refs x r w

def check : Option (Wires x r) :=
  if r.raw.1.layout = .prefixed then
    (NativeExactCodec.read (wireCodec x r) x.2.2.val).bind fun w =>
      if accept w.1 w.2 r.parsed.x r.parsed.y && decide (refs x r w) then some w else none
  else none

def read (r : HayateFixture.Result) (bytes : Input) : Option (Σ x : Raw, Wires x r) :=
  (NativeExactCodec.read codec bytes).bind fun x => (check x r).map fun w => ⟨x,w⟩

theorem exact (w : Wires x r) : check x r = some w ↔ Valid x r w := by
  unfold check
  split
  · next pref =>
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a,h,ok⟩
      split at ok
      · next yes =>
        obtain rfl := Option.some.inj ok
        rw [Bool.and_eq_true] at yes
        obtain ⟨a,b⟩ := yes
        exact ⟨pref,(read_iff ..).mp h,a,of_decide_eq_true b⟩
      contradiction
    rintro ⟨_,h,a,b⟩
    exact ⟨w,(read_iff ..).mpr h,by simp only [a,b,decide_true,Bool.and_self,ite_true]⟩
  next bad =>
    exact iff_of_false (by simp) (fun h => bad h.1)

theorem read_exact (bytes : Input) (w : Wires x r) :
    read r bytes = some ⟨x,w⟩ ↔ codec.encode x = bytes ∧ Valid x r w := by
  simp only [read,Option.bind_eq_some_iff,Option.map_eq_some_iff,read_iff]
  constructor
  · rintro ⟨y,raw,z,ok,h⟩
    cases h
    exact ⟨raw,(exact x r w).mp ok⟩
  rintro ⟨raw,ok⟩
  exact ⟨x,raw,w,(exact x r w).mpr ok,rfl⟩

noncomputable section

theorem resolves (key : Key) (w : Wires x r) (ok : Valid x r w) :
    ∃ valid : w.1.Valid,
      let sub := w.1.submit valid key w.2 (transfers r.parsed.x)
      sub.matched ∧ sub.batch = HayateFixture.claim r key := by
  obtain ⟨valid,matched,_,_,eq⟩ := (HayateWireFrames.accepted w.1 w.2 r.parsed.x r.parsed.y key).mp ok.2.2.1
  refine ⟨valid,matched,?_⟩
  let sub := w.1.submit valid key w.2 (transfers r.parsed.x)
  have h (i : Fin r.raw.1.count) :
      sub.batch.statement.inputs i = ((data r.raw).gates i).1 ∧
      sub.batch.outputs i = ((data r.raw).gates i).2 := by
    have a := w.1.resolved valid key w.2 (transfers r.parsed.x) i
    rw [ok.2.2.2 i] at a
    exact Prod.mk.inj (Option.some.inj a.symm)
  have args := funext fun i => (h i).1
  have outputs := funext fun i => (h i).2
  change HayateCircuit.Claim.mk ⟨1,key,sub.batch.statement.inputs⟩
    (transfers r.parsed.x) sub.batch.outputs = _
  rw [args,outputs]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateWiredJournal
