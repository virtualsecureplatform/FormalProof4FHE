module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcHashSites

@[expose] public section
/-!
# Read byte slices and represent the exact absorption history of a Rust hasher
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcHashState

open HayateRustSource (HashFamily HashOp hashImplementation hashLayout sourceBody siteHooks count
  resultImplementation workerImplementation)
open HayateRustUllbc (Target BasicBlock Invocation)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcHeap (Datum Heap Address Root)
open HayateRustUllbcDigestSites (Digests hashing separate)
open HayateRustUllbcTargets (index)
open HayateRustUllbcResultSites (external)
open HayateRustUllbcInput (call)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcCallSites (primary)
open HayateRustMir (SiteRef)
open HayateRustUllbcHashSites (raw identified)
open HayateRustUllbcEffects (effects destination)
open HayateRustUllbcStore (store load_store write)
open HayateRustUllbcStack (handler)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcWorkerAdapters (active)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u n : Nat} {f : HashFamily} {op : HashOp} {bb : BasicBlock}
    {inv : Invocation} {req : Request} {ans : Reply} {mem after post : Heap}
variable {S : Type} {s t : S} {fuel depth : Nat}
    {cleanup : Dispose} {p : Local} {orders : Order S} {env : Handler S}
    {a b : Address} {xs ys : List Datum} {v : Datum} {ev : Option Receipt}
abbrev Bytes := List (Fin 256)
abbrev Output := Fin 64 → Fin 256
abbrev Read := HashFamily → Bytes → Output

variable {msg data : Bytes} {read : Read}

def byte (x : Fin 256) := Datum.bits x.val

def decode : Datum → Option (Fin 256)
  | .bits x => if h : x < 256 then some ⟨x,h⟩ else none
  | _ => none

def encode (msg : Bytes) := msg.map byte

def digest (d : Output) : Datum := .data 5 none [.array (List.ofFn fun i => .bits (d i).val)]

/-- The private engine stores the bytes it has absorbed. Only the
    three imported methods interpret this abstract field. -/
def owner (f : HashFamily) (msg : Bytes) : Datum :=
  .data (hashLayout f).1 none [.data (hashLayout f).2 none [.array (encode msg)]]

def history (f : HashFamily) : Datum → Option Bytes
  | .data outer none [.data inner none [.array xs]] =>
    if (outer,inner) = hashLayout f then xs.mapM decode else none
  | _ => none

def message (mem : Heap) (a : Address) (n : Nat) : Option Bytes := do
  let .array xs ← (Address.slice a n).load mem | none
  xs.mapM decode

theorem byte_iff {x : Fin 256} : decode v = some x ↔ v = byte x := by
  constructor
  · intro h
    cases v <;> try contradiction
    rw [decode] at h
    split at h <;> first | contradiction | cases h; rfl
  · rintro rfl
    rw [byte,decode,dite_eq_left x.isLt]

theorem bytes_iff : xs.mapM decode = some msg ↔ xs = encode msg := by
  induction xs generalizing msg with
  | nil => cases msg <;> simp [encode]
  | cons x xs ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨b,head,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs,tail,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      rw [byte_iff.mp head,ih.mp tail]
      rfl
    · cases msg <;> simp only [encode,List.map_nil,List.map_cons,List.cons.injEq]
      · intro h; contradiction
      · rintro ⟨rfl,e⟩
        rw [byte_iff.mpr rfl,ih.mpr e]
        rfl

theorem history_iff : history f v = some msg ↔ v = owner f msg := by
  constructor
  · intro h
    unfold history at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i pair
    rw [bytes_iff.mp h]
    simp only [owner,← pair]
  · rintro rfl
    simp only [owner,history,ite_true]
    exact bytes_iff.mpr rfl

theorem message_iff :
    message mem a n = some msg ↔ (Address.slice a n).load mem = some (.array (encode msg)) := by
  constructor
  · intro h
    obtain ⟨obj,got,h⟩ := Option.bind_eq_some_iff.mp h
    cases obj <;> try contradiction
    rw [← bytes_iff.mp h]
    exact got
  · intro h
    rw [message,h]
    exact bytes_iff.mpr rfl
theorem message_length (got : message mem a n = some msg) : msg.length = n := by
  have h := message_iff.mp got
  rw [Address.load] at h
  obtain ⟨obj,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i len
  have eq := congrArg List.length (Datum.array.inj (Option.some.inj h))
  simpa only [encode,List.length_map,List.length_take,Nat.min_eq_left len] using eq.symm

theorem owner_inj {g : HashFamily} (eq : owner f msg = owner g data) :
    f = g ∧ msg = data := by
  have same := (Datum.data.inj eq).1
  have fam : f = g := by cases f <;> cases g <;> first | rfl | contradiction
  subst g
  have left := (history_iff (f := f) (msg := msg)).mpr rfl
  rw [eq,history_iff.mpr (rfl : owner f data = owner f data)] at left
  exact ⟨rfl,(Option.some.inj left).symm⟩

def update (f : HashFamily) (data : Bytes) (v : Datum) : Reply :=
  ⟨v,[.update (.arg 0) (owner f data)]⟩

def eval (read : Read) (mem : Heap) (f : HashFamily) : HashOp → List Datum → Option Reply
  | .new, [] => some ⟨owner f [],[]⟩
  | .update, [.pointer a none,.pointer b (some n)] => do
    let msg ← history f (← a.load mem)
    let xs ← message mem b n
    return update f (msg ++ xs) (.tuple [])
  | .reset, [.pointer a none] => do
    let msg ← history f (← a.load mem)
    return update f [] (digest (read f msg))
  | _,_ => none

def service (read : Read) : Digests := fun _ _ mem req => do
  let .direct d := req.func | none
  let (f,op) ← hashImplementation d
  eval read mem f op req.values

theorem update_iff :
    eval read mem f .update [.pointer a none,.pointer b (some n)] = some ans ↔
    ∃ msg data, a.load mem = some (owner f msg) ∧
      (Address.slice b n).load mem = some (.array (encode data)) ∧
      ans = update f (msg ++ data) (.tuple []) := by
  rw [eval]
  constructor
  · intro h
    obtain ⟨obj,got,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨msg,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨data,bytes,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    rw [history_iff.mp ok] at got
    exact ⟨msg,data,got,message_iff.mp bytes,rfl⟩
  · rintro ⟨msg,data,got,bytes,rfl⟩
    simp only [got,Option.bind_eq_bind,Option.bind_some,history_iff.mpr
      (rfl : owner f msg = owner f msg),message_iff.mpr bytes]
    rfl

theorem reset_iff :
    eval read mem f .reset [.pointer a none] = some ans ↔
      ∃ msg, a.load mem = some (owner f msg) ∧ ans = update f [] (digest (read f msg)) := by
  rw [eval]
  constructor
  · intro h
    obtain ⟨obj,got,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨msg,ok,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    rw [history_iff.mp ok] at got
    exact ⟨msg,got,rfl⟩
  · rintro ⟨msg,got,rfl⟩
    simp only [got,Option.bind_eq_bind,Option.bind_some,history_iff.mpr
      (rfl : owner f msg = owner f msg)]
    rfl
theorem effect_iff :
    effects mem (.pointer a none :: xs) (update f msg v).changes = some post ↔
    store mem a (owner f msg) = some post := by
  change (store mem a (owner f msg)).bind (fun h => some h) = some post ↔ _
  cases store mem a (owner f msg) <;> rfl

theorem updated (got : eval read mem f .update [.pointer a none,.pointer b (some n)] = some ans)
    (ok : effects mem [.pointer a none,.pointer b (some n)] ans.changes = some post) :
    ∃ msg data, a.load mem = some (owner f msg) ∧
      (Address.slice b n).load mem = some (.array (encode data)) ∧ data.length = n ∧
      a.load post = some (owner f (msg ++ data)) ∧ ans.value = .tuple [] := by
  obtain ⟨msg,data,src,bytes,rfl⟩ := update_iff.mp got
  exact ⟨msg,data,src,bytes,message_length (message_iff.mpr bytes),
    load_store (effect_iff.mp ok),rfl⟩

theorem reset (got : eval read mem f .reset [.pointer a none] = some ans)
    (ok : effects mem [.pointer a none] ans.changes = some post) :
    ∃ msg, a.load mem = some (owner f msg) ∧ a.load post = some (owner f []) ∧
      ans.value = digest (read f msg) := by
  obtain ⟨msg,src,rfl⟩ := reset_iff.mp got
  exact ⟨msg,src,load_store (effect_iff.mp ok),rfl⟩

theorem new_iff :
    eval read mem f .new xs = some ans ↔ xs = [] ∧ ans = ⟨owner f [],[]⟩ := by
  cases xs <;> simp [eval,eq_comm]

theorem reset_result (got : eval read mem f .reset xs = some ans) :
    ∃ a msg, xs = [.pointer a none] ∧ a.load mem = some (owner f msg) ∧
      ans = update f [] (digest (read f msg)) := by
  unfold eval at got
  split at got <;> try contradiction
  obtain ⟨_,src,h⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  rw [history_iff.mp ok] at src
  exact ⟨_,_,rfl,src,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcHashState
