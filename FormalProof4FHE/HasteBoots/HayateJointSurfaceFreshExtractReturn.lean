module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExtractCodes

@[expose] public section
/-! Follow the zero subclaim query across factor checking, the callback return, and its drops. -/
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
def beforeDrop (i j : Nat) (mem : Heap) :=
  (source i j).bind fun b => (localSteps b.body mem).map fun m => m (.localSlot 0)

theorem return_before_drop (tr : Transition lib i j mem after) (clean : lib.cleanup = Parents.discard)
    (code : (source i j).any (fun b => quiet b.exit && shieldExit [0] i j b.exit) = true)
    (empty : (Parents.mutableAt i j).all (fun ps => ps.isEmpty) = true)
    (set₀ : beforeDrop i j mem = some v) : after (.localSlot 0) = v := by
  obtain ⟨p,_,_,valid,rfl,rfl,rfl⟩ := tr
  simp only [beforeDrop,valid.hit,Option.bind_some,valid.localRun,Option.map_some,
    Option.some.injEq] at set₀
  have no : (source i p.number).any (fun b => quiet b.exit) = true := by
    rw [valid.hit,Option.any_some,Bool.and_eq_true] at code
    rw [valid.hit,Option.any_some]
    exact code.1
  rw [valid.hit,Option.any_some,Bool.and_eq_true] at code
  have saved := shield_exit (no_call_import no) clean (no_loans empty) code.2 valid.hit rfl
    valid.localRun valid.called valid.leaves
  exact (saved.slot List.mem_cons_self).trans set₀

theorem result_saved (steps : Walk lib i pcs mem after) (clean : lib.cleanup = Parents.discard)
    (code : pcs.all (fun j => finalResult i j || silentResult i j) = true) :
    after (.localSlot 0) = mem (.localSlot 0) := by
  induction steps with
  | nil => rfl
  | cons first _ ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp code
    obtain ⟨_,_,_,valid,rfl,rfl,rfl⟩ := first
    exact (ih rest).trans (same_result valid clean here)

theorem callback_point (safe : Storage lib)
    (steps : Walk lib 79 callbackTail mem after)
    (ret : mem (.localSlot 12) = okValue 336 (subclaimCell rows expected equality)) :
    after (.localSlot 0) = queryRowReply rows := by
  obtain ⟨m,head,steps⟩ := Walk.split (pre := unwrapEnd false) (rest := callbackFactors ++ callbackReturn) steps
  obtain ⟨_,factors,steps⟩ := steps.split
  obtain ⟨_,pack,done⟩ := steps.uncons
  have sub := read_subclaim (solo := false) head ret
  have saved := safe.walk (keep := [9]) rfl factors (by decide +kernel)
  have hit := (saved.slot List.mem_cons_self).trans sub
  rw [result_saved done safe.clean (by decide +kernel)]
  exact return_before_drop pack safe.clean rfl rfl (by rw [←overwrite hit]; rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
