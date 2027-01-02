module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExtractCarry

@[expose] public section
/-! Check successful returns against residual edges and cleanup blocks in the extracted control flow. -/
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
open HayateRustMir (Tick SiteRef)
open HayateRustVerifiers (role)
variable {ref : SiteRef} {x₁ y₁ : S} {qs : List (Passage S)} {ys : List Datum}
    {ans₁ : Reply} {a₁ : Call α} {fuel₁ depth₁ : Nat} {post₁ : Heap} {bb : Bool}
variable {pts input head₀ tail₀ : Datum} {reg : List Datum} {out : Option (List Datum)}
variable {build : SwitchBuilders} {P : Heap → Prop}
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {arg₁ arg₂ : Datum} {r : Passage S} {m₄ m₅ m₆ m₇ m₈ : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
variable {cells₀ endRows : List Datum} {ty off : Nat} {place : Place}
variable {q₀ : Passage (State α T)} {ps₁ : List (Passage (State α T))}
variable {expected equality factorRow : List Datum} {ans₂ : Reply}
    {m₉ m₁₀ m₁₁ m₁₂ m₁₃ m₁₄ m₁₅ m₁₆ : Heap}
open HayateRustUllbcEval (tagOrBits)
open Loop.Wiring.Scratch (operation)
variable {allow : Nat → Bool} {suffix₀ : List Nat}
def targetsAt (i j : Nat) (allow : Nat → Bool) :=
  (methods i).blocks.all fun b =>
    b.number != j || (Loop.outgoing (methods i) b).all allow

theorem target_allowed (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (top : i < count) (ret : p.next = none → passed i p.after)
    (code : targetsAt i p.number allow = true) : allow (nextPC p.next) = true := by
  have row := List.all_eq_true.mp code p.code (List.mem_of_find?_eq_some valid.project)
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [←num] at row
  simp only [bne_iff_ne,ne_eq,not_true_eq_false,Bool.or_eq_true,false_or] at row
  exact List.all_eq_true.mp row _ (Loop.outgoing_step valid top ret)

def finalResult (i j : Nat) :=
  (source i j).any fun b =>
    b.body.all (operation [0]) && match b.exit with
      | .ret => true
      | _ => false

def silentResult (i j : Nat) :=
  (source i j).any (fun b => quiet b.exit) && plainBlock [0] i j

theorem same_result (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (clean : lib.cleanup = Parents.discard)
    (code : (finalResult i p.number || silentResult i p.number) = true) :
    p.after (.localSlot 0) = p.mem (.localSlot 0) := by
  rw [Bool.or_eq_true] at code
  rcases code with last | plain
  · simp only [finalResult,valid.hit,Option.any_some,Bool.and_eq_true] at last
    have eq := terminal_effect valid.called valid.leaves (by
      have end₀ := last.2
      cases h : p.raw.exit <;> rw [h] at end₀ <;> contradiction)
    rw [eq.2]
    exact (locals_kept valid.localRun last.1).slot_eq List.mem_cons_self
  exact (quiet_saved (i := i) (j := p.number) (mem := p.mem) (after := p.after)
    ⟨p,_,_,valid,rfl,rfl,rfl⟩ clean (Bool.and_eq_true_iff.mp plain).1
      (Bool.and_eq_true_iff.mp plain).2).slot_eq List.mem_cons_self

def cleanupDest (pcs : List Nat) : Nat → Bool
  | 0 => true
  | j+1 => pcs.contains j

def cleanupCode (i : Nat) (pcs : List Nat) :=
  pcs.all fun j => (finalResult i j || silentResult i j) && targetsAt i j (cleanupDest pcs)

theorem no_failed_cleanup
    (run : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (clean : lib.cleanup = Parents.discard) (top : i < count)
    (ok : passed i post) (check : MachineCode.checked i = true)
    (code : cleanupCode i pcs = true)
    (hit : cleanupDest pcs (nextPC pc) = true)
    (bad : tagOrBits (mem (.localSlot 0)) = some 1) : False := by
  induction run with
  | done =>
    rw [ok check] at bad
    contradiction
  | @cons p ps valid rest ih =>
    have mem := List.contains_iff_mem.mp (show pcs.contains p.number = true from hit)
    obtain ⟨held,step⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp code _ mem)
    have next := target_allowed valid top (by
      intro stop
      rw [←(rest.end_state stop).1]
      exact ok) step
    apply ih next
    rw [same_result valid clean held]
    exact bad

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
