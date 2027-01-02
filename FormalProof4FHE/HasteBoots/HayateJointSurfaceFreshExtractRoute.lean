module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExtractCleanup

@[expose] public section
/-! Derive every program counter in an accepted linear path with Rust residual and abort exits. -/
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
def rejectedDest (i : Nat) (cleanup : List Nat) : Nat → Bool
  | 0 => false
  | j+1 => targetsAt i j (fun _ => false) ||
      (residualBlock i j && targetsAt i j (cleanupDest cleanup))

theorem cannot_reject (run : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (clean : lib.cleanup = Parents.discard) (top : i < count)
    (ok : passed i post) (check : MachineCode.checked i = true)
    (code : cleanupCode i pcs = true)
    (bad : rejectedDest i pcs (nextPC pc) = true) : False := by
  cases run with
  | done => contradiction
  | @cons p ps valid rest =>
    have ret (h : p.next = none) : passed i p.after := by
      rw [←(rest.end_state h).1]
      exact ok
    simp only [nextPC,rejectedDest,Bool.or_eq_true,Bool.and_eq_true] at bad
    rcases bad with abort | ⟨res,after⟩
    · exact Bool.false_ne_true (target_allowed valid top ret abort)
    exact no_failed_cleanup rest clean top ok check code (target_allowed valid top ret after)
      (residual_step (mem := p.mem) ⟨p,_,_,valid,rfl,rfl,rfl⟩ res)

def returnPath (i : Nat) (cleanup : List Nat) : List Nat → Bool
  | [] => true
  | j :: steps =>
      targetsAt i j (fun n => n == nextPC steps.head? || rejectedDest i cleanup n) &&
      returnPath i cleanup steps

theorem successful_path
    (run : Execution (handler lib fuel depth) lib.cleanup i post y suffix₀.head? mem x ps)
    (clean : lib.cleanup = Parents.discard) (top : i < count)
    (ok : passed i post) (check : MachineCode.checked i = true)
    (code : cleanupCode i pcs = true)
    (route : returnPath i pcs suffix₀ = true) :
    ps.map Passage.number = suffix₀ ∧ Walk lib i suffix₀ mem post := by
  induction suffix₀ generalizing x mem ps with
  | nil =>
    change Execution _ _ _ _ _ none _ _ _ at run
    cases run
    exact ⟨rfl,.nil _⟩
  | cons j steps ih =>
    change Execution _ _ _ _ _ (some j) _ _ _ at run
    obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp route
    cases run with
    | @cons p ps valid rest =>
      have ret (h : p.next = none) : passed i p.after := by
        rw [←(rest.end_state h).1]
        exact ok
      have out := target_allowed valid top ret here
      simp only [Bool.or_eq_true,beq_iff_eq] at out
      rcases out with normal | bad
      · have eq : p.next = steps.head? := by
          revert normal
          cases p.next <;> cases steps.head? <;> simp [nextPC]
        rw [eq] at rest
        obtain ⟨order,walk⟩ := ih rest later
        exact ⟨by rw [List.map_cons,order],.cons ⟨p,_,_,valid,rfl,rfl,rfl⟩ walk⟩
      exact (cannot_reject rest clean top ok check code bad).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
