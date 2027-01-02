module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRejectPath

@[expose] public section
/-! Extract mandatory edges and walks on executions whose final Rust result is successful. -/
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
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

def mustFollow (i : Nat) (dead : List Nat) (j k : Nat) :=
  targetsAt i j (fun n => pointsInto [k] n || pointsInto dead n)

def leadsTo (i : Nat) (dead : List Nat) (dst : Nat) : List Nat → Bool
  | [] => true
  | j :: rest => mustFollow i dead j (rest.headD dst) && leadsTo i dead dst rest

theorem Rejections.edge (rej : Rejections lib i dead)
    (run : AcceptsFrom lib i post j mem) (path : mustFollow i dead j k = true) :
    ∃ after, OnEdge lib i j k mem after ∧ AcceptsFrom lib i post k after := by
  obtain ⟨_,atPC,rest⟩ := rej.next (pcs := [k]) run path
  cases List.mem_singleton.mp atPC
  exact rest

theorem Rejections.walk (rej : Rejections lib i dead)
    (run : AcceptsFrom lib i post (pcs.headD dst) mem)
    (path : leadsTo i dead dst pcs = true) :
    ∃ after, Walk lib i pcs mem after ∧ AcceptsFrom lib i post dst after := by
  induction pcs generalizing mem with
  | nil => exact ⟨_,.nil _,run⟩
  | cons j rest ih =>
    obtain ⟨step,following⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨_,edge,tail⟩ := rej.edge (j := j) run step
    obtain ⟨_,walk,done⟩ := ih tail following
    exact ⟨_,.cons edge.transition walk,done⟩

theorem AcceptsFrom.terminal (run : AcceptsFrom lib i post j mem)
    (top : i < count) (last : targetsAt i j (· == 0) = true) :
    Transition lib i j mem post := by
  obtain ⟨x,y,f,g,trace,exec⟩ := run.resumes
  cases exec with
  | @cons p ps valid rest =>
    have ret (end₀ : p.next = none) : passed i p.after := by
      rw [←(rest.end_state end₀).1]
      exact run.ok
    have out := beq_iff_eq.mp (target_allowed (allow := fun n => n == 0) valid top ret last)
    have stop : p.next = none := by
      cases tag : p.next with
      | none => rfl
      | some _ => rw [tag] at out; contradiction
    exact ⟨_,_,_,valid,rfl,rfl,(rest.end_state stop).1.symm⟩

theorem Frame.accepted_start
    (frame : Frame lib fuel depth i x mem xs post ans y) (ok : passed i post) :
    AcceptsFrom lib i post 0 (enter i mem xs) := ⟨ok,_,_,Frame.resumes frame⟩

def bindFor : Entry → Nat
  | .direct16 => 87
  | _ => 90

def issueFor : Entry → Nat
  | .direct16 => 80
  | _ => 86

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
