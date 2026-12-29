module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcEffects

@[expose] public section
/-!
# Execute calls with evaluated arguments, ordered moves and an explicit destination
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCall

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcStore (write load_store)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcInput (Input call)
open HayateRustUllbcEval (unary unsigned)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem out after : Heap} {inv : Invocation} {v : Datum} {i d : Nat}
inductive Function
  | direct (id : Nat)
  | trait (decl method : Nat)
  | indirect (id : Nat)

structure Request where
  invocation : Invocation
  func : Function
  values : List Datum

structure Reply where
  value : Datum
  changes : List Change

abbrev Service := Heap → Request → Option Reply

def resolve (mem : Heap) : Target → Option (Function × Heap)
  | .direct id _ => some (.direct id,mem)
  | .trait decl method _ => some (.trait decl method,mem)
  | .indirect x => do
    let (.function id,next) ← take mem x | none
    return (.indirect id,next)

def prepare (mem : Heap) (inv : Invocation) : Option (Request × Heap) := do
  let (f,current) ← resolve mem inv.func
  let (args,after) ← takeAll current inv.args
  return (⟨inv,f,args⟩,after)

theorem prepared {req : Request} (ok : prepare mem inv = some (req,after)) :
    req.invocation = inv ∧ req.values.length = inv.args.length ∧
    ∃ current, resolve mem inv.func = some (req.func,current) ∧
      takeAll current inv.args = some (req.values,after) := by
  rw [prepare] at ok
  obtain ⟨⟨f,current⟩,resolved,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨args,next⟩,got,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact ⟨rfl,HayateRustUllbcMove.length got,current,resolved,got⟩
def compute (mem : Heap) : Input → List Datum → Option Nat
  | .unary op _, [x] => unary mem x op
  | .saturatingSub .., [x,y] => do
    return unsigned .usize (← x.bits?) - unsigned .usize (← y.bits?)
  | _, _ => none

/-- A built-in operation with invalid operands fails locally. Only an
    external call can use the supplied service, including side effects. -/
def respond (lib : Service) (mem : Heap) (req : Request) : Option Reply := do
  let operation ← call req.invocation
  match operation with
  | .external _ => lib mem req
  | op => (compute mem op req.values).map (fun n => ⟨.bits n,[]⟩)

def invoke (lib : Service) (mem : Heap) (inv : Invocation) : Option (Datum × Heap) := do
  let (req,current) ← prepare mem inv
  let reply ← respond lib current req
  let value ← reply.value.present
  let changed ← effects current req.values reply.changes
  let result ← write changed inv.dest value
  return (value,result)

variable {lib : Service} {req : Request} {reply : Reply}

theorem internal {op : Input} (kind : call req.invocation = some op)
    (localOp : HayateRustUllbcEval.imported op = false) :
    respond lib mem req = (compute mem op req.values).map (fun n => ⟨.bits n,[]⟩) := by
  rw [respond,kind]
  cases op <;> first | contradiction | rfl

theorem external (kind : call req.invocation = some (.external inv)) :
    respond lib mem req = lib mem req := by rw [respond,kind]; rfl
theorem invoked (ok : invoke lib mem inv = some (v,out)) :
    ∃ req current reply changed, prepare mem inv = some (req,current) ∧
      respond lib current req = some reply ∧ reply.value.present = some v ∧
      effects current req.values reply.changes = some changed ∧
      write changed inv.dest v = some out := by
  rw [invoke] at ok
  obtain ⟨⟨req,current⟩,inputs,step⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨reply,r,next⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨value,defined,run⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨changed,changes,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨result,wrote,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨req,current,reply,changed,inputs,r,defined,changes,wrote⟩

theorem direct (ok : invoke lib mem inv = some (v,out)) (dst : inv.dest.direct = some d) :
    out (.localSlot d) = v ∧ v.present = some v := by
  obtain ⟨req,current,reply,changed,_,_,defined,_,wrote⟩ := invoked ok
  have valid : v.present = some v := by
    cases e : reply.value <;> rw [e] at defined <;> cases defined <;> rfl
  cases e : inv.dest <;> rw [e] at dst <;> try contradiction
  cases dst
  rw [e] at wrote
  change some (HayateRustUllbcStore.replace changed (.localSlot d) v) = some out at wrote
  cases wrote
  exact ⟨HayateRustUllbcStore.root_eq _ _ _,valid⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCall
