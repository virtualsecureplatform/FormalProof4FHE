module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeSteps

@[expose] public section
/-!
# Relate the real digest arguments, owner slot and little-endian index
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeFields

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcFixedCalls (raw site)
open HayateRustUllbcDigestAdapters (view equal field)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open TranscriptFrame (littleEndian)
open HayateRustUllbcNodeServices (method libraryAt decl response request calls answering)
open HayateRustUllbcNodeSteps (next dst moves Ran called shape)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcHashState (message)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec : Codec} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {x₀ x₁ : Output} {lv : Fin 256} {ix : Fin (2^32)}
structure Args where
  level : Fin 256
  index : Fin (2^32)
  left : Address
  right : Address
  first : Output
  second : Output

def Args.values (q : Args) : List Datum :=
  [.bits q.level.val,.bits q.index.val,.pointer q.left none,.pointer q.right none]

def Args.references (q : Args) (base : Heap) :=
  q.left.load base = some (digest q.first) ∧ q.right.load base = some (digest q.second)

def Args.head (q : Args) : Bytes := 1 :: q.level :: littleEndian 4 q.index.val
def Args.mid (q : Args) := q.head ++ List.ofFn q.first
def Args.packet (q : Args) := q.mid ++ List.ofFn q.second

def Args.slice (q : Args) (first : Bool) :=
  address push (field (if first then q.left else q.right))

def Args.view (q : Args) (first : Bool) := Datum.pointer (q.slice first) (some 64)

structure Pair (base : Heap) (q : Args) (mem : Heap) : Prop where
  visible : Mirror base mem
  three : mem (.localSlot 3) = .pointer (address push q.left) none
  four : mem (.localSlot 4) = .pointer (address push q.right) none

structure Started (base : Heap) (q : Args) (mem : Heap) : Prop extends Pair base q mem where
  one : mem (.localSlot 1) = .bits q.level.val
  two : mem (.localSlot 2) = .bits q.index.val

structure Encoded (base : Heap) (q : Args) (mem : Heap) : Prop extends Pair base q mem where
  one : mem (.localSlot 1) = .bits q.level.val
  owner₅ : mem (.localSlot 5) = owner .shake []
  six : mem (.localSlot 6) = HayateRustUllbcNodeServices.bytes q.index.val

structure Updated (base : Heap) (q : Args) (mem : Heap) (bs : Bytes) : Prop
    extends Pair base q mem where
  owner₅ : mem (.localSlot 5) = owner .shake bs

variable {q : Args}
theorem entered (base : Heap) (q : Args) :
    Started base q (enter method base q.values) := ⟨⟨mirror method base _,rfl,rfl⟩,rfl,rfl⟩

theorem assigned (loc : j ∈ calls)
    (ran : Ran codec eval p orders read env cleanup fuel depth j mem s r)
    (moved : moves j mem = some (request j vs,after))
    (handled : response read j after vs = some ans)
    (used : effects after vs ans.changes = some changed) :
    r.heap = replace changed (.localSlot (dst j)) ans.value ∧
    r.pc = some (next j) ∧ r.receipt = some ⟨after,request j vs,ans⟩ := by
  obtain ⟨reply,post,got,eff,wrote,pos,event⟩ := called loc ran moved
  cases Option.some.inj (got.symm.trans handled)
  cases Option.some.inj (used.symm.trans eff)
  exact ⟨local_write (shape loc).2.2 wrote,pos,event⟩

def afterMoves (j : Nat) (mem : Heap) := ((moves j mem).map Prod.snd).getD mem

def Recorded (r : Next S) (j : Nat) (vs : List Datum) (ans : Reply) :=
  ∃ after, r.receipt = some ⟨after,request j vs,ans⟩
theorem created (h : Started base q mem)
    (ran : Ran codec eval p orders read env cleanup fuel depth 0 mem s r) :
    r.pc = some 2 ∧ Started base q r.heap ∧ r.heap (.localSlot 5) = owner .shake [] ∧
      Recorded r 0 [] ⟨owner .shake [],[]⟩ := by
  let m := afterMoves 0 mem
  have moved : moves 0 mem = some (request 0 [],m) := rfl
  have answer : response read 0 m [] = some ⟨owner .shake [],[]⟩ := rfl
  obtain ⟨heap,pos,event⟩ := assigned (by decide +kernel) ran moved answer (changed := m) rfl
  rw [heap]
  refine ⟨pos,⟨⟨?_,h.three,h.four⟩,h.one,h.two⟩,rfl,m,event⟩
  intro z
  exact Eq.trans (by cases z <;> rfl) (h.visible z)

theorem converted (h : Started base q mem) (owned : mem (.localSlot 5) = owner .shake [])
    (ran : Ran codec eval p orders read env cleanup fuel depth 2 mem s r) :
    r.pc = some 4 ∧ Encoded base q r.heap := by
  let arg := Datum.bits q.index.val
  let m := afterMoves 2 (replace mem (.localSlot 2) arg)
  have moved : moves 2 mem = some (request 2 [arg],m) := by
    conv => lhs; rw [← overwrite h.two]
    rfl
  have answer : response read 2 m [arg] =
      some ⟨HayateRustUllbcNodeServices.bytes q.index.val,[]⟩ := by
    simp only [response,HayateRustUllbcNodeServices.convert,arg,ite_eq_left q.index.isLt]
  obtain ⟨heap,pos,_⟩ := assigned (by decide +kernel) ran moved answer (changed := m) rfl
  rw [heap]
  refine ⟨pos,⟨⟨?_,h.three,h.four⟩,h.one,owned,rfl⟩⟩
  intro z
  exact Eq.trans (by cases z <;> rfl) (h.visible z)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeFields
