module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRoleRelay

@[expose] public section
/-! Transfer public parameter words and separation through the actual handoff into the inner verifier. -/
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

structure InnerParams (n : Nat) (m : Heap) : Prop where
  shared : ∃ tx root ptr, m (.localSlot 1) = txCell tx ∧ tx ≠ root ∧
    HelperAt .direct16 2 n root ptr m

set_option maxHeartbeats 28000000 in
theorem JobMethods.helper_sent (methods : JobMethods lib make js)
    (safe : RowStorage lib) (extra : SharedRows lib) (live : RowLive js.outer ℓ tx origin)
    (ref : HelperAt .direct16 js.helper n root ptr origin) (free : tx ≠ root)
    (packet : Nested lib js.outer js.handoff js.inner origin after) : InnerParams n after := by
  have pc : js.handoff = rowEnd js.outer := by cases js <;> rfl
  have visit := packet
  rw [pc] at visit
  have next := live.sent safe (by cases js <;> decide) visit (by cases js <;> rfl)
    (by cases js <;> rfl)
  obtain ⟨m,prior,sent⟩ := packet
  have saved := extra.wrapper (keep := [1,js.helper]) safe.clean ref.root live.transcript
    free prior (.inr pc) (by cases js <;> decide) (by cases js <;> decide)
    (by cases js <;> decide) (by simp) (by simp) (by cases js <;> decide)
    (by cases js <;> decide +kernel)
  obtain ⟨_,_,_,ops,kept,rfl,args⟩ :=
    sent.unpack (keep := [js.helper]) (by cases js <;> rfl)
  have current := ref.held saved (by simp)
  have borrow := methods.helper_loan safe.clean prior current.arg ops
  refine ⟨2*tx+1,2*root+1,_,next,by omega,current.sent kept ?_⟩
  exact (args 1 js.loan (by cases js <;> rfl)).trans (congrArg (value push) borrow)

theorem WrapperParam.sent (arg : WrapperParam b ver origin)
    (methods : JobMethods lib make (jobSite b ver))
    (safe : RowStorage lib) (extra : SharedRows lib)
    (live : RowLive (lookupWrapper b ver) ℓ tx origin)
    (packet : Nested lib (lookupWrapper b ver) (rowEnd (lookupWrapper b ver))
      (innerVerifier ver) origin after) : InnerParams (baseDepth b ver) after := by
  obtain ⟨t,root,ptr,start,free,ref⟩ := arg.shared
  have eq := tx_unique (start.symm.trans live.transcript)
  subst t
  cases ver <;> cases b <;> exact methods.helper_sent safe extra live ref free packet

theorem InnerParams.direct (params : InnerParams n origin)
    (second : Nested lib 21 0 23 origin after) (exit₀ : after (.localSlot 1) = txCell tx) :
    ∃ root ptr, tx ≠ root ∧ HelperAt .direct16 2 n root ptr after := by
  obtain ⟨u,root,ptr,src,free,view⟩ := params.shared
  obtain ⟨m,prior,sent⟩ := second
  obtain rfl := row_origin prior rfl (by decide +kernel) (by decide)
  obtain ⟨_,_,_,ops,held,rfl,args⟩ := sent.unpack (keep := [2]) rfl
  have next := ops.extract (dst := 13) (lo := 9) (len := 1) (val := txCell u)
    src rfl (fun _ ref => by rw [←overwrite ref];rfl)
  have arg := ops.extract (dst := 14) (lo := 11) (len := 1) (val := .pointer ptr none)
    view.arg rfl (fun _ h => by rw [←overwrite h];rfl)
  have eq := tx_unique (n := 2*u+1) (exit₀.symm.trans ((args 0 13 rfl).trans
    (congrArg (value push) next)))
  exact ⟨2*root+1,_,by omega,view.sent held ((args 1 14 rfl).trans (congrArg (value push) arg))⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
