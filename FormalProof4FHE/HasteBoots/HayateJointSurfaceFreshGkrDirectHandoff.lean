module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectForward

@[expose] public section
/-! Compose both direct registry routes without assuming a source count at algebra entry. -/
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

variable {left₀ right₀ roots₀ : List Datum} {p₀ p₁ p₂ : Addr}
open Loop.Wiring.Scratch (locals_kept)
open Parents (localPointer)
variable {build : RegistryBuilders}
set_option maxHeartbeats 22000000 in
theorem RegistryMethods.direct (methods : RegistryMethods lib build) (valid : build.Valid)
    (safe : RowStorage lib) (extra : SharedRows lib)
    (jobs : JobMethods lib make (jobSite b .direct16))
    (params : WrapperParam b .direct16 origin)
    (live : RowLive (lookupWrapper b .direct16) ℓ tx origin)
    (digits : DigitViews b origin) (roots : DirectRootView b origin)
    (first : Nested lib (lookupWrapper b .direct16)
      (rowEnd (lookupWrapper b .direct16)) 21 origin middle)
    (second : Nested lib 21 0 23 middle after) : SliceSize 3 (basisSlots b) after := by
  let js := jobSite b .direct16
  have send : Nested lib js.outer js.handoff 21 origin middle := by cases b <;> exact first
  obtain ⟨_,prior,sent⟩ := send
  obtain ⟨m,seen,walk⟩ := prior.segment js.path_ok.1 js.path_ok.2.1 js.path_ok.2.2
  obtain ⟨_,rows,borrow⟩ := walk.split (pre := js.initial) (rest := js.forward)
  have same : js.outer = lookupWrapper b .direct16 := by cases b <;> rfl
  rw [same] at seen rows
  have size := methods.direct_lengths valid safe live digits roots seen
  obtain ⟨u,root,p,ref,free,view⟩ := params.shared
  have guard := extra.wrapper (keep := [1,4]) safe.clean view.root ref free seen
    (.inl (by cases b <;> decide)) (by cases b <;> decide) (by cases b <;> decide)
    (by cases b <;> decide) (by decide) (by decide)
    (by cases b <;> decide) (by cases b <;> decide +kernel)
  have ptr₀ : atRow 4 root m := guard.address (by decide) view.root
  exact direct_inner_slice ((size.jobs extra safe.clean ptr₀ rows).sent jobs borrow sent) second

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
