module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasSent

@[expose] public section
/-! Use the exact successful return and branch to identify the retained list in selected_claims. -/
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

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
variable {proj : ProjectionOps}
open HayateRustUllbcHeap (Address)
variable {sources maskPtr cells : Addr} {roots : Nat → Digest} {grid : Nat → List Datum}
    {retained : List Nat} {key₀ : Digest}
variable {ops₁ : AliasOps} {early : Nat} {idx₀ : Option Nat} {before₀ : Heap}
open Loop.StdLib (iterator)

open HayateRustUllbcMirror (Mirror)
variable {flags : List Datum} {selector : PureFn}
    {mark : Nat → List Datum → List Datum → Option (List Datum)}
theorem alias_tag (branch : Transition lib 23 229 mem m₁)
    (edge : OnEdge lib 23 230 231 m₁ after) :
    tagOrBits (mem (.localSlot 332)) = some 0 := by
  apply normal_after_try (d := 331) (l := 232) branch edge (by decide +kernel) (by decide) rfl
  intro _ _ _ _ _ _
  exact ⟨_,rfl⟩

theorem alias_result_fixed (retained : List Nat) :
    value pop (aliasResult retained) = aliasResult retained := by
  have same : (retained.map Datum.bits).map (value pop) = retained.map Datum.bits := by
    rw [List.map_map]
    rfl
  rw [aliasResult,okValue,value,HayateRustUllbcRelocate.map_eq,List.map_cons,aliasVector,
    value,HayateRustUllbcRelocate.map_eq,same]
  rfl

theorem alias_returned (clean : lib.cleanup = Parents.discard)
    (branch : Transition lib 23 229 mem m₁)
    (edge : OnEdge lib 23 230 231 m₁ m₂) (last : Transition lib 23 231 m₂ after)
    (ret : mem (.localSlot 332) = aliasResult retained) :
    after (.localSlot 330) = aliasVector retained := by
  have first : m₁ (.localSlot 331) = okValue 785 (aliasVector retained) := by
    apply fixed_step (test := fun m => m (.localSlot 331) = okValue 785 (aliasVector retained)) branch
    intro _ _ _
    rw [←overwrite ret]
    exact ⟨_,_,rfl,rfl⟩
  have second := ((quiet_saved (keep := [331]) edge.transition clean rfl rfl).slot_eq
    List.mem_cons_self).trans first
  apply fixed_step (test := fun m => m (.localSlot 330) = aliasVector retained) last
  intro _ _ _
  rw [←overwrite second]
  exact ⟨_,_,rfl,rfl⟩

theorem Representatives.cover (receipt : Representatives lib .direct16 mem reps)
    (input : AliasInput g tx ℓ n roots grid mem)
    (ready : SelectionInput g ℓ tx trials pt pulled mem)
    (guard₀ : SelectionGuard lib .direct16)
    (methods : SelectMethods lib 23 chooseClaims)
    (aliases : AliasMethods lib ops₁) (sound : ops₁.Sound) :
    ∃ held, reps = held.map Datum.bits ∧ ops₁.Cover roots grid held n := by
  obtain ⟨_,_,_,_,_,close,walk,branch,edge,last,indices⟩ := receipt
  obtain ⟨_,path,rest⟩ := walk.split (pre := [225,227]) (rest := [228])
  obtain ⟨_,_,_,_,call⟩ := transition_inner (k := 72) (d := 332) rest.single rfl
  obtain ⟨_,_,frame⟩ := call.frame
  have accepted := call.passed_body (alias_tag branch edge)
  obtain ⟨live,src,flags,loans⟩ := (input.close ready aliases.clean guard₀ close).borrowed methods path
  obtain ⟨held,ret,covered⟩ := (live.sent loans call).returned aliases sound
    (Frame.accepted_start frame accepted)
  have stored := call.value
  rw [ret,alias_result_fixed] at stored
  have returned := alias_returned aliases.clean branch edge last stored
  exact ⟨held,Datum.vector.inj (indices.symm.trans returned),covered⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
