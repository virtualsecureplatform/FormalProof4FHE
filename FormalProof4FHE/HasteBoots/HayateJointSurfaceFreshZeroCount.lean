module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroSquare

@[expose] public section
/-! Follow checked_add, expect and the batch flag into the first draw. -/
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
variable {shape : ShapeBuilder} {sh : Datum}
open Loop.Wiring.Prelude (keyConfig)
variable {a₀ b₀ z₀ : Datum} {cfgRef shapePtr endPtr : Addr}
    {answers : List Datum} {qvs : List Datum}
open Parents (localPointer)
variable {checks : EndChecks} {sub₀ : Datum}
variable {cfg₀ ac₀ mask₀ proof₀ : Addr} {acc masks values terms : List Datum}
    {scalar nf : Nat}
open Parents (apart)
variable {pack₀ tablePtr tx₀ : Addr} {tmp tmpTy : Nat} {extra : Datum}
open HayateRustUllbcHeap (operand)
variable {g₀ : TerminalCell} {gates : Fin total → TerminalCell}
open HayateRustUllbcRelocate (map_eq)
open HayateRustMir (Callee)
variable {flag : Bool} {D : Type} {mark : D} {v₁ : Datum}
open Loop.Wiring (front)
variable {batch : ShapeOperations} {degree : Option Nat} {small : Datum}
    {labelPtr msg : Addr} {bytes : Bytes} {put : Datum → Option Bytes}
variable {ns₀ : List Nat} {coins lines : List Datum} {nonce : Nat}
variable {ar : AtomicRows} {mode : Bool} {word : Nat}
def firstSite (mode : Bool) : Nat := if mode then 27 else 28
def firstExit (mode : Bool) : Nat := if mode then 30 else 32
def firstString (mode : Bool) : Nat := if mode then 80 else 82
def firstLabel (mode : Bool) := NativeTranscript.utf8
  (if mode then "packed batch zero atomic first coins v4" else "packed zero atomic first coins v4")

theorem CoinCalls.counted
    (methods : CoinCalls machine ar)
    (size : mem (.localSlot 2) = .bits width) (flag : mem (.localSlot 3) = .bits mode.toNat)
    (num₀ : mem (.localSlot 6) = .bits n)
    (ran : Resumes machine 84 post stop (some 10) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots [1,2,6] mem m ∧
      n + width < 2^64 ∧ m (.localSlot 12) = .bits (n + width) ∧
      Resumes machine 84 post stop (some (firstSite mode)) m mid := by
  obtain ⟨_,_,_,_,step,same,next⟩ :=
    ran.pure_call (d := 13) (fn := 762) (pc := some 16) methods.add
      (by decide +kernel) (fun _ => rfl)
  have left := step.ops.extract (lo := 6) (len := 1) (dst := 14) num₀ rfl
    (by intro _ eq; rw [←overwrite eq]; rfl)
  have right := step.ops.extract (lo := 8) (len := 1) (dst := 15) size rfl
    (by intro _ eq; rw [←overwrite eq]; rfl)
  have sum := step.checked_word
    ((step.moved 0 14 rfl).trans (congrArg some left))
    ((step.moved 1 15 rfl).trans (congrArg some right))
  obtain ⟨_,m,clock,live,bound,c,rest⟩ :=
    next.expect_size (d := 12) (keep := [1,2,3,6]) (pc := some 22) methods.count
      (by decide +kernel) (fun _ => rfl) sum rfl rfl rfl (by decide)
  have before := (step.kept (by decide +kernel) (by decide)).trans live
  have bit := (before.slot_eq (by decide)).trans flag
  obtain ⟨_,save,out⟩ :=
    rest.local_step (test := SavedSlots [1,2,6,12] m) (pc := some (firstSite mode)) (by
      intro _ _
      rw [←overwrite bit]
      cases mode <;> exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  exact ⟨_,_,same.silent clock,(before.thin (by simp)).trans (save.thin (by simp)),
    bound,(save.slot_eq (by decide)).trans c,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
