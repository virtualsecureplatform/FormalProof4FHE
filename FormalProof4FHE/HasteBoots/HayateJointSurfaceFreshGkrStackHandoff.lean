module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackGates

@[expose] public section
/-! Derive a single helper depth formula for both lookups at every entry. -/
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
def lookupLayers (b : Bool) (k : Nat) := (if b then 20 else 10) + Nat.clog 2 k

theorem lookupLayers.small (limit : k ≤ 1024) : lookupLayers b k + 1 < 64 := by
  have le : Nat.clog 2 k ≤ 10 := Nat.clog_le_of_le_pow limit
  unfold lookupLayers
  split <;> omega

theorem WrapperParam.handoff (params : WrapperParam b ver origin)
    (safe : RowStorage lib) (extra : SharedRows lib)
    (methods : JobMethods lib make (jobSite b ver))
    (calls : BatchDepth lib b) (service : StackLog lib) (storage : JobStorage lib)
    (small : k ≤ 1024) (single₀ : ver = .direct16 → k = 1)
    (gates₀ : ver ≠ .direct16 → origin (.localSlot (digitReg b 5)) = .bits k)
    (outer : RowLive (lookupWrapper b ver) ℓ t origin)
    (mid₀ : RowLive (innerVerifier ver) l u middle)
    (first : Nested lib (lookupWrapper b ver) (rowEnd (lookupWrapper b ver))
      (innerVerifier ver) origin middle)
    (second : Nested lib (innerVerifier ver) (rowEnd (innerVerifier ver))
      (algebraFor ver) middle after) (exit₀ : after (.localSlot 1) = txCell tx) :
    ∃ root ptr, tx ≠ root ∧ HelperAt ver 2 (lookupLayers b k + 1) root ptr after := by
  have inner₀ := params.sent methods safe extra outer first
  by_cases one : ver = .direct16
  · subst ver
    obtain rfl := single₀ rfl
    have eq : lookupLayers b 1 + 1 = baseDepth b .direct16 := by cases b <;> decide +kernel
    rw [eq]
    exact inner₀.direct second exit₀
  have base₀ := params.batch_base one small (gates₀ one)
  have count : Nested lib (stackFrame b) (stackPC b 122) 22 origin middle := by
    cases ver <;> cases b <;> first | exact first | contradiction
  have jobs : JobMethods lib make (jobSite b .batch) := by
    cases ver <;> first | exact methods | contradiction
  have live : RowLive 22 l u middle := by cases ver <;> first | exact mid₀ | contradiction
  have visit : Nested lib 22 34 24 middle after := by cases ver <;> first | exact second | contradiction
  have words := base₀.transmitted calls extra safe.clean jobs count
  have eq : lookupLayers b k + 1 = baseDepth b ver + Nat.clog 2 k + 3 := by
    cases ver <;> cases b <;> simp [lookupLayers,baseDepth] <;> first | contradiction | omega
  rw [eq]
  exact inner₀.stacked one service storage safe live words base₀.sum visit exit₀

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
