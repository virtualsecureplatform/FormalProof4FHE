module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectSwitch

@[expose] public section
/-! Prove that the projected profile sets the lift bit before the direct rotation builder. -/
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
variable {b : Bool} {zv : Datum} {m₄ m₅ : Heap}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {out : Option (List Datum)} {reg : List Datum}
    {x₁ y₁ : S} {ans₁ : Reply} {a₁ : Call α} {ps' : List (Passage S)}
    {xs₁ : List Datum} {fuel₁ depth₁ : Nat} {post₁ : Heap} {sq : Datum}
variable {builder : List Datum → Option (Option (List Datum))}
    {middle : Heap} {e : Receipt}
variable {degree : Option Nat}
abbrev RotationBuilder := List Datum → Option (Option (List Datum))

def rotationReply : Option (List Datum) → Datum
  | some cs => okValue 173 (.vector cs)
  | none => .data 173 (some 1) [.data 10 none [.tuple []]]

def rotationCall (f : RotationBuilder) : PureFn := fun _ xs => (f xs).map rotationReply

structure RotationBuildMethods (lib : Imports S) (f : RotationBuilder) : Prop where
  rows : ReadOnlyAt lib 5 225 liftQuery
  present : ReadOnlyAt lib 5 228 rowsPresent
  make : ReadOnlyAt lib 5 231 (rotationCall f)

theorem ParameterRows.direct_rows (data : ParameterRows mem degree)
    (args : PreparedAt 5 225 mem middle e)
    (eq : liftQuery e.taken e.request.values = some e.answer.value) :
    e.answer.value = rowsReply degree := by
  obtain ⟨addr,ptr,ref,out,read,rows⟩ := data
  have recv : middle (.localSlot 298) = .pointer ptr none :=
    copied_borrow (tmp := 458) (ty := 8083) (ty' := 7782) (off := 5) args.ops
      rfl rfl (read_coefficient (ty := 108687) ref out read)
  obtain ⟨x,_,inputs,_⟩ := lift_observed eq
  have send := args.moved 0 298 rfl
  rw [inputs,recv] at send
  have same : x = ptr := by simpa using send
  subst x
  rw [inputs] at eq
  have keep := args.saved [1,2,4] rfl
  exact Option.some.inj (eq.symm.trans
    (rows.existing ((Existing.refl mem).thenKept keep)).query)

theorem direct_rows_present (args : PreparedAt 5 228 mem middle e)
    (live : mem (.localSlot 297) = rowsReply (some n))
    (eq : rowsPresent e.taken e.request.values = some e.answer.value) :
    e.answer.value = .bits 1 := by
  have ref : middle (.localSlot 296) = Parents.localPointer 297 :=
    args.ops.set (idx := 0) (len := 1) rfl (fun _ => rfl)
  have send := args.moved 0 296 rfl
  rw [ref] at send
  have input : e.request.values = [Parents.localPointer 297] := by
    unfold rowsPresent at eq
    split at eq <;> try contradiction
    rename_i _ h
    rw [h] at send
    exact h.trans (congrArg (fun d => [d]) (Option.some.inj send))
  have slot := ((args.saved [297] rfl).slot_eq (List.mem_singleton_self _)).trans live
  rw [input] at eq
  simp only [rowsPresent,Parents.localPointer,Addr.load,slot,rowsReply,Datum.present,
    Option.some.injEq] at eq
  exact eq.symm

def rotationLiftBack : Incoming
  | 228 => some 225 | 231 => some 228 | _ => none

theorem RotationOrigin.direct_lift (init : RotationOrigin lib entry (some n))
    (methods : RotationBuildMethods lib builder)
    (visit : VisitedFrame lib pick entry fuel depth 5 x mem xs post ans y a ps)
    (used : Occurs ps 231 p) : p.mem (.localSlot 295) = .bits 1 := by
  have run := visit.2.2.2
  have cert : uniqueFrom 5 rotationLiftBack = true := by decide +kernel
  obtain ⟨q,seen,after,_⟩ := used.previous (j := 228) run cert (by decide) (by decide) rfl
  obtain ⟨r,asked,before,_⟩ := seen.previous (j := 225) run cert (by decide) (by decide) rfl
  have origin := (init.frame (v := .direct16) visit.1).existing
    (rotation_saved (v := .direct16) init.storage init.host (asked.prefix_run run)
      (by decide +kernel))
  obtain ⟨ev,read,_⟩ := read_only_call methods.rows (asked.valid run) asked.pc
    (d := 297) (fn := 129) rfl
  obtain ⟨_,args⟩ := prepared_at (asked.valid run) asked.pc read.event
  have rows := origin.direct_rows args read.value
  obtain ⟨e,present,_⟩ := read_only_call methods.present (seen.valid run) seen.pc
    (d := 295) (fn := 130) rfl
  obtain ⟨_,query⟩ := prepared_at (seen.valid run) seen.pc present.event
  rw [←after,present.stored]
  exact direct_rows_present (n := n) query (by rw [←before,read.stored,rows]) present.value

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
