module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReplies

@[expose] public section
/-! Bind four starting roots and the producer and sampler replies in the
parent. The verifier replays the two small programs, without recording
the hashes used to construct the initial Merkle trees. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRecord
open InputIndexedOracle NativeTranscript
open WhirHonestNativeReplies (record decode)
open WhirHonestQueryPhases (initial task trace read)
open WhirHonestPhaseReplay (collect)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestFourRoots (Roots)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestNativeCoverage (replay)
open NativeByteCodec (digest)
open NativePrefixCodec (product)
open OracleProgram (Program)
noncomputable section

def codec := product digest (product digest (product digest digest))
def pack (rs : Roots) := (rs 0,rs 1,rs 2,rs 3)
def unpack (p : NativeRootMessage.Digest × NativeRootMessage.Digest ×
    NativeRootMessage.Digest × NativeRootMessage.Digest) : Roots := ![p.1,p.2.1,p.2.2.1,p.2.2.2]

theorem recover (rs : Roots) : unpack (pack rs) = rs := by
  funext i
  fin_cases i <;> rfl

variable {A B : Type} (a : Program Roots) (b : Roots → Program A) (f : Roots × A → B)

def emit : Program Input := OracleProgram.bind a fun rs =>
  OracleProgram.bind (record (b rs)) fun bs => .pure (codec.encode (pack rs) ++ bs)

def readBack (bs : Input) : Option B := do
  let (p,tail) ← codec.read bs
  let rs := unpack p
  let logs ← decode (b rs) tail
  pure (f (rs,logs))

private theorem pair {A B : Type} (p : Program A) (q : A → Program B) (w : World) :
    value (collect p q) w = (value p w,value (q (value p w)) w) ∧
    cost (collect p q) w = cost p w + cost (q (value p w)) w := by
  simp only [collect,result,charge]
  exact ⟨rfl,congrArg (cost p w + ·) (Nat.add_zero _)⟩

private theorem reduction (p : Program B)
    (e : WhirHonestPhaseReplay.Records p (collect a b) f) (w : World) :
    readBack b f (value (emit a b) w) = some (value p w) ∧ cost (emit a b) w = cost p w := by
  have val : value p w = f (value (collect a b) w) := congrArg Prod.fst (e w)
  have le : cost p w = cost (collect a b) w := congrArg (fun x => x.2.length) (e w)
  have h := pair a b w
  have recov := WhirHonestNativeReplies.replay (b (value a w)) w
  unfold emit
  rw [val,le,h.1,h.2,result,result,charge,charge,recov.2]
  constructor
  · change readBack b f (codec.encode (pack (value a w)) ++ value (record (b (value a w))) w) = _
    unfold readBack
    rw [codec.read_encode]
    simp only [Option.bind_eq_bind,Option.bind_some,recover,recov.1]
    rfl
  · exact congrArg (cost a w + ·) (Nat.add_zero _)

variable (r : Request) (ok : r.table.ready = true)
local notation "u" => fixed (base r ok)
local notation "jobs" => plans (base r ok)
local notation "room" => space (base r ok)

abbrev start := initial u jobs r.advice.aux r.layout
abbrev rest (rs : Roots) := trace u jobs room (task u jobs r.fields rs)

abbrev issue := emit (start r ok) (rest r ok)
abbrev parse := readBack (rest r ok) (read u jobs room r.fields)

theorem exact (w : World) :
    parse r ok (value (issue r ok) w) = some (value (replay r ok) w) ∧
    cost (issue r ok) w = cost (replay r ok) w :=
  reduction (start r ok) (rest r ok) (read u jobs room r.fields) (replay r ok)
    (WhirHonestQueryPhases.exact_schedule u jobs room r.advice.aux r.layout r.fields) w

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRecord
