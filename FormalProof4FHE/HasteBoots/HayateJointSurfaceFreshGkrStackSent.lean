module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackValues

@[expose] public section
/-! Decode the switch flag, scalar query and per-gate grid at the assemble call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
open Parents (Locals)
variable {cols coeffs : List Datum} {m : Heap} {proof : Datum}
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {gateCols matrix : List Datum} {b : Bool} {ver : Entry} {pAddr : Addr}
structure StackRegistryArgs (main : Bool) (points gateCols args : List Datum) : Prop where
  mode : args[1]? = some (.bits (!main).toNat)
  query : args[9]? = some (.vector points)
  tables : args[10]? = some (.vector gateCols)

def RegisteredLookup (build : SwitchBuilders) (main : Bool) (points gateCols reg : List Datum) :=
  ∃ args, build.assemble args = some (some reg) ∧ StackRegistryArgs main points gateCols args

theorem assembled_lookup (read : build.batch mem xs = some v)
    (flag : xs[1]? = some (.bits (!main).toNat))
    (query : xs[9]? = some (.vector points))
    (tables : xs[10]?.bind (readVector mem) = some (.vector gateCols)) :
    ∃ args out, StackRegistryArgs main points gateCols args ∧ build.assemble args = some out ∧
      v = claimResult false out := by
  unfold SwitchBuilders.batch at read
  split at read <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.bind_some] at flag query tables
  simp only [tables,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨out,run,eq⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨_,out,⟨flag,query,rfl⟩,run,(Option.some.inj eq).symm⟩

theorem LookupColumns.sent
    (ready : LookupColumns fs ptr points gateCols fs.gateSlotAtCall mem)
    (calls : AssemblyCalls lib fs build) (step : Transition lib fs.parent fs.assemble mem after) :
    ∃ args out, StackRegistryArgs fs.main points gateCols args ∧ build.assemble args = some out ∧
      after (.localSlot fs.claimsReply) = claimResult false out := by
  obtain ⟨p,_,_,valid,pc,rfl,rfl⟩ := step
  obtain ⟨ev,read,_⟩ := read_only_call (d := fs.claimsReply) (fn := 192) calls.run valid pc
    (by cases fs <;> rfl)
  obtain ⟨m,send⟩ := prepared_at valid pc read.event
  have saved := send.ops.kept (keep := [fs.scalarSlot]) (by cases fs <;> rfl)
  have keep := send.saved [] (by cases fs <;> rfl)
  have view : m (.localSlot (fs.evalView-1)) = endView ptr gateCols := by
    have slice := ready.slice
    unfold FoldSite.gateSlotAtCall at slice
    split at slice
    · exact ((send.ops.kept (keep := [fs.evalView-1])
        (by cases fs <;> first | contradiction | rfl)).slot_eq List.mem_cons_self).trans slice
    exact send.ops.slice (lo := 0) (a := fs.coeffTy+8) (b := 11062) (c := 533)
      (e := fs.coeffTy+7) slice (by cases fs <;> first | contradiction | rfl)
      (by cases fs <;> first | contradiction | rfl)
  obtain ⟨_,_,flag⟩ := called_operand (n := 1) (op := .lit (.bool (!fs.main)) 1848)
    valid pc read.event (by cases fs <;> rfl) (by cases fs <;> rfl)
  have grid := (send.moved 10 (fs.evalView-1) (by cases fs <;> rfl)).trans (congrArg some view)
  obtain ⟨args,out,h,done,reply⟩ := assembled_lookup (main := fs.main) read.value flag
    ((send.moved 9 fs.scalarSlot (by cases fs <;> rfl)).trans
      (congrArg some ((saved.slot_eq List.mem_cons_self).trans ready.query)))
    (gateCols := gateCols)
    (by rw [grid,Option.bind_some]; exact read_column_vector (ready.table.saved keep).read)
  exact ⟨_,_,h,done,read.stored.trans reply⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
