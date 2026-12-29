module
public import FormalProof4FHE.HasteBoots.HayateFixture
public import FormalProof4FHE.HasteBoots.HayateBudgetSetup

@[expose] public section
/-!
# Call observations associated with a public statement export

The journal records every native transcript reader, including
receipts, checkpoints and repeated inputs. PCS and setup counts
come from separately observed hash scopes. The format carries
public evidence from an invocation of the Rust audit.
-/
namespace FormalProof4FHE.HasteBoots.HayateExecutionJournal

open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open NativePrefixCodec (Codec product usize vector)
open NativeUsizeMessage (Usize)
open NativeByteCodec (byte)
open HayateFixtureWire (Blob Vec blob)
open HayateDrawPlan (Entry requests)
open HayateLocations (Version)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

abbrev Call := Byte × Usize × Blob

def call : Codec Call := product byte (product usize blob)

abbrev Counters := Usize × Usize × Usize
abbrev Raw := Blob × Vec Call × Counters

def codec : Codec Raw :=
  product blob (product (vector call) (product usize (product usize usize)))

abbrev Draw := ℕ × ℕ × Input

def shape : Call → Draw := fun (kind,count,label) => (kind.val,count.val,label.val)

def marker (e : Entry) : Draw :=
  let (d,n,s) := e.wire
  (d,n,utf8 s)

def field (c : Call) : Bool := c.1 == 1 || c.1 == 6

def receipt (c : Call) : Bool := c.1 == 254 && c.2.1.val == 0 && c.2.2.val == []

def checkpoint (c : Call) : Bool :=
  c.1 == 255 && c.2.1.val == 0 && c.2.2.val == utf8 "parent checkpoint"

def draws (cs : List Call) : List Draw :=
  cs.filterMap fun c => if c.1.val < 254 then some (shape c) else none

/-- A field reader is followed by its own receipt. Checkpoints
and byte readers have their own positions. -/
def paired : List Call → Bool
  | [] => true
  | c :: rest =>
    if field c then
      match rest with
      | x :: xs => receipt x && paired xs
      | [] => false
    else (c.1 == 0 || checkpoint c) && paired rest

def expand (plan : List Entry) (retries : List ℕ) : List Draw :=
  (plan.zipIdx).flatMap fun (entry,i) =>
    List.replicate (1 + retries.count i) (marker entry)

def plan (r : HayateFixture.Result) :=
  requests (decide (r.raw.1.layout = Version.prefixed)) r.raw.1.count r.parsed.profile

def retries (r : HayateFixture.Result) := (HayateFixtureWire.data r.raw).rejected

def parameters (x : Raw) := x.2.2.1.val

def trees (x : Raw) := x.2.2.2.1.val

def hashes (x : Raw) := x.2.2.2.2.val

def charged (x : Raw) : ℕ :=
  x.2.1.val.length + hashes x + (trees x + max 8 (parameters x))

def Valid (x : Raw) (r : HayateFixture.Result) : Prop :=
  HayateFixture.Valid x.1.val r ∧
  (∃ is, HayateRetryPositions.decode (plan r) 0 0 (retries r) = some is ∧
    draws x.2.1.val = expand (plan r) is) ∧
  paired x.2.1.val = true ∧
  trees x = HayateKeyPair.cost r.parsed.profile ∧
  charged x ≤ 2^40

def check (x : Raw) : Option HayateFixture.Result :=
  (HayateFixture.read x.1.val).bind fun r =>
    (HayateRetryPositions.decode (plan r) 0 0 (retries r)).bind fun is =>
      if draws x.2.1.val == expand (plan r) is && paired x.2.1.val &&
          trees x == HayateKeyPair.cost r.parsed.profile && decide (charged x ≤ 2^40) then
        some r
      else none

theorem check_exact (x : Raw) (r : HayateFixture.Result) :
    check x = some r ↔ Valid x r := by
  simp only [check,Option.bind_eq_some_iff,HayateFixture.exact]
  constructor
  · rintro ⟨a,data,is,stamp,h⟩
    split at h
    · next yes =>
      cases Option.some.inj h
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
      exact ⟨data,⟨is,stamp,yes.1.1.1⟩,yes.1.1.2,yes.1.2,yes.2⟩
    contradiction
  rintro ⟨data,⟨is,stamp,seq⟩,pairs,tree,budget⟩
  refine ⟨r,data,is,stamp,?_⟩
  simp only [seq,pairs,tree,budget,beq_self_eq_true,decide_true,Bool.and_self,ite_true]

abbrev Result := Raw × HayateFixture.Result

def magic := utf8 "HayateRun1"

def read (bytes : Input) : Option Result :=
  if bytes.take magic.length = magic then
    (NativeExactCodec.read codec (bytes.drop magic.length)).bind fun x =>
      (check x).map fun r => (x,r)
  else none

def encode (x : Raw) := magic ++ codec.encode x

theorem exact (bytes : Input) (x : Raw) (r : HayateFixture.Result) :
    read bytes = some (x,r) ↔ bytes = encode x ∧ Valid x r := by
  unfold read
  split
  · next tag =>
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff,NativeExactCodec.read_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨y,raw,z,h,rfl,rfl⟩
      refine ⟨?_,(check_exact y z).mp h⟩
      rw [encode,raw]
      exact (List.take_append_drop magic.length bytes).symm.trans
        (congrArg (· ++ bytes.drop magic.length) tag)
    rintro ⟨rfl,h⟩
    exact ⟨x,by rw [encode,List.drop_left],r,(check_exact x r).mpr h,rfl,rfl⟩
  next bad =>
    refine iff_of_false (by simp) ?_
    rintro ⟨rfl,_⟩
    exact bad (List.take_left ..)

theorem schedule (x : Raw) (r : HayateFixture.Result) (h : Valid x r) :
    ∃ indices, HayateRetryPositions.Legal (plan r) indices ∧
      retries r = HayateRetryPositions.stamp 0 indices ∧
      draws x.2.1.val = expand (plan r) indices := by
  obtain ⟨is,dec,stream⟩ := h.2.1
  obtain ⟨same,legal,_⟩ := (HayateRetryPositions.exact ..).mp dec
  exact ⟨is,legal,same,stream⟩

theorem budget (x : Raw) (r : HayateFixture.Result) (h : Valid x r) :
    x.2.1.val.length + hashes x + (trees x + parameters x) ≤ 2^40 ∧
    x.2.1.val.length + hashes x + HayatePreprocess.cost r.parsed.profile ≤ 2^40 := by
  have b := h.2.2.2.2
  unfold charged at b
  have setup := h.2.2.2.1
  unfold HayatePreprocess.cost
  omega

end FormalProof4FHE.HasteBoots.HayateExecutionJournal
