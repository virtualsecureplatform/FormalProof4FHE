module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackDepth

@[expose] public section
/-! Identify the batch count in both fused outer arguments and in key switching. -/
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
set_option maxRecDepth 135000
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

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {depth₀ gates : Nat}
theorem sent_word (sent : Sends i j l mem after)
    (arg : mem (.localSlot src) = .bits k)
    (wire : carries i j n dst = true) (fixed : keeps [] i j = true)
    (safe : apart i j t 1 src dst = true)
    (copy : ∀ m, m (.localSlot src) = .bits k → readPart i j t 1 dst m = some (.bits k)) :
    after (.localSlot (n+1)) = .bits k := by
  obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack fixed
  exact (args n dst wire).trans (congrArg (value push) (ops.extract arg safe copy))

theorem AtEntry.stack_gates (entered : AtEntry lib pick entry (stackFrame b) after)
    (init : KeyOrigin lib entry packet k) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (numbers : RotationNumbers lib pick entry k) :
    after (.localSlot (digitReg b 5)) = .bits k := by
  obtain ⟨i,j,m,seen,allowed,_,prior,sent⟩ := entered.nonRoot
    (by cases b <;> cases entry.api <;> decide)
    (fun i j => rowAllowed i j (stackFrame b) = true) (fun top hit term target =>
      row_allowed top hit term target)
  obtain ⟨_,_,_,_,_,_,parent,rfl⟩ := seen
  cases b with
  | true =>
    simp only [stackFrame,ite_true,rowAllowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
    rcases allowed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have ready := numbers .batch _ _ _ _ _ _ _ _ parent prior (by decide)
      exact sent_word (n := 4) (dst := 332) (t := 25) sent (ready.gates (by simp)) rfl rfl rfl
        (fun _ h => by rw [←overwrite h];rfl)
    have ready := numbers .general17 _ _ _ _ _ _ _ _ parent prior (by decide)
    exact sent_word (n := 4) (dst := 352) (t := 25) sent (ready.gates (by simp)) rfl rfl rfl
      (fun _ h => by rw [←overwrite h];rfl)
  | false =>
    change (i == 20 && j == 278) = true at allowed
    simp only [Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    obtain ⟨start,_⟩ := init.frame (solo := false) parent (by simp)
    have live := init.storage.key_live start std read prior (by rfl)
    exact sent_word (n := 3) (dst := 419) (t := 21) sent (live.gates rfl) rfl rfl rfl
      (fun _ h => by rw [←overwrite h];rfl)

theorem WrapperParam.batch_base (params : WrapperParam b ver origin)
    (stack : ver ≠ .direct16) (small : k ≤ 1024)
    (arg : origin (.localSlot (digitReg b 5)) = .bits k) :
    StackBase b (baseDepth b ver) k origin := by
  have h : Nat.clog 2 k ≤ 10 := Nat.clog_le_of_le_pow small
  have base₀ : baseDepth b ver ≤ 21 := by cases ver <;> cases b <;> decide
  refine ⟨arg,by omega,by omega,by omega,?_⟩
  cases ver <;> first | exact params.shared | contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
