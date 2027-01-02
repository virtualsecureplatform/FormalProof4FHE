module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyReady

@[expose] public section
/-! Identify the six product inputs at the exact successful or failing assemble request. -/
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
structure RegistryArgs (fs : FoldSite) (k : Nat) (points cols coeffs args : List Datum) : Prop where
  count : args[0]? = some (.bits k)
  mode : args[1]? = some (.bits (!fs.main).toNat)
  digits : args[2]? = some (.bits fs.arity)
  queries : args[6]? = some (.vector points)
  coefficients : args[7]? = some (.vector coeffs)
  keyValues : args[8]? = some (.vector cols)

def RegisteredProduct (build : SwitchBuilders) (fs : FoldSite) (k : Nat)
    (points cols coeffs reg : List Datum) :=
  ∃ args, build.assemble args = some (some reg) ∧ RegistryArgs fs k points cols coeffs args

theorem assembled_columns (read : build.batch mem xs = some v)
    (cnt : xs[0]? = some (.bits k))
    (flag : xs[1]? = some (.bits (!fs.main).toNat))
    (dig : xs[2]? = some (.bits fs.arity))
    (pts : xs[6]? = some (.vector points))
    (cs : xs[7]?.bind (readVector mem) = some (.vector coeffs))
    (ks : xs[8]?.bind (readVector mem) = some (.vector cols)) :
    ∃ args out, RegistryArgs fs k points cols coeffs args ∧ build.assemble args = some out ∧
      v = claimResult false out := by
  unfold SwitchBuilders.batch at read
  split at read <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.bind_some] at cnt flag dig pts cs ks
  simp only [cs,ks,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨out,run,eq⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨_,out,⟨cnt,flag,dig,pts,rfl,rfl⟩,run,(Option.some.inj eq).symm⟩

set_option maxHeartbeats 25000000 in
theorem ColumnsReady.sent (ready : ColumnsReady fs ptr k points cols coeffs mem)
    (calls : AssemblyCalls lib fs build) (step : Transition lib fs.parent fs.assemble mem after) :
    ∃ args out, RegistryArgs fs k points cols coeffs args ∧ build.assemble args = some out ∧
      after (.localSlot fs.claimsReply) = claimResult false out := by
  obtain ⟨p,_,_,valid,pc,rfl,rfl⟩ := step
  obtain ⟨ev,read,_⟩ := read_only_call (d := fs.claimsReply) (fn := 192) calls.run valid pc
    (by cases fs <;> rfl)
  obtain ⟨m,send⟩ := prepared_at valid pc read.event
  have curr := ready.saved (send.ops.kept (by cases fs <;> rfl))
  have keep := send.saved [] (by cases fs <;> rfl)
  obtain ⟨_,_,flag⟩ := called_operand (n := 1) (op := .lit (.bool (!fs.main)) 1848)
    valid pc read.event (by cases fs <;> rfl) (by cases fs <;> rfl)
  have c := (send.moved 7 (fs.coeffView - 1) (by cases fs <;> rfl)).trans
    (congrArg some curr.coeffsRef)
  have r := (send.moved 8 (fs.keysView - 1) (by cases fs <;> rfl)).trans
    (congrArg some curr.keysRef)
  obtain ⟨args,out,h,done,reply⟩ := assembled_columns (fs := fs) read.value
    ((send.moved 0 fs.countSlot (by cases fs <;> rfl)).trans (congrArg some curr.inputs.count))
    flag
    ((send.moved 2 (fs.countSlot+1) (by cases fs <;> rfl)).trans (congrArg some curr.inputs.arity))
    ((send.moved 6 fs.querySlot (by cases fs <;> rfl)).trans (congrArg some curr.inputs.query))
    (coeffs := coeffs) (cols := cols)
    (by rw [c,Option.bind_some]
        exact read_column_vector ((keep.load (outer_column ready.outer 2)).trans ready.coeffsAt))
    (by rw [r,Option.bind_some]
        exact read_column_vector ((keep.load (outer_column ready.outer 1)).trans ready.keysAt))
  exact ⟨_,_,h,done,read.stored.trans reply⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
