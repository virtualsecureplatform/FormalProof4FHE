module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasItem

@[expose] public section
/-! Preserve both source references and the accumulator through the two context paths. -/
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
theorem AliasMethods.uniform (methods : AliasMethods lib ops₁)
    (run : AcceptsFrom lib 72 post 18 mem) :
    ∃ m, SavedSlots aliasLive mem m ∧ AcceptsFrom lib 72 post 35 m := by
  have rej := alias_errors methods.clean
  obtain ⟨_,walk,branch⟩ := rej.walk (pcs := [18,21,23,25,26]) (dst := 28) run (by decide +kernel)
  have held := stable_walk (keep := aliasLive) walk methods.clean
    (fun _ h => methods.context _ ((by decide : [18,21,23,25,26] ⊆ aliasContext) h))
    (by decide +kernel)
  obtain ⟨j,here,m,edge,tail⟩ := rej.next (pcs := [31,32]) branch (by decide +kernel)
  have st := held.trans (unchanged_import edge.transition methods.clean
    (methods.context 28 (by decide)) rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl
  · obtain ⟨_,path,stop⟩ := rej.walk (pcs := [31,34,38]) (dst := 35) tail (by decide +kernel)
    exact ⟨_,st.trans (stable_walk path methods.clean (fun _ h =>
      methods.context _ ((by decide : [31,34,38] ⊆ aliasContext) h)) (by decide +kernel)),stop⟩
  obtain ⟨_,step,stop⟩ := rej.edge (k := 35) tail (by decide +kernel)
  exact ⟨_,st.trans (unchanged_import step.transition methods.clean
    (methods.context 32 (by decide)) rfl),stop⟩

def heldAddress := Addr.root (.localSlot 4)

theorem AliasCursor.held_view (st : AliasCursor sources maskPtr cells n roots grid retained i mem)
    (methods : AliasMethods lib ops₁) (trn : Transition lib 72 35 mem after) :
    SavedSlots aliasLive mem after ∧ after (.localSlot 41) = .pointer sources (some n) ∧
      after (.localSlot 43) = endView heldAddress (retained.map Datum.bits) := by
  obtain ⟨m,e,call⟩ := pure_step (d := 43) (fn := 865) trn methods.held rfl
  have read : m (.localSlot 41) = .pointer sources (some n) :=
    call.ops.slice (lo := 2) (a := 28959) (b := 7566) (c := 533) (e := 58046) st.src rfl rfl
  have ref : m (.localSlot 44) = localPointer 4 :=
    call.ops.set (idx := 7) (len := 2) rfl (fun _ => rfl)
  have arg := (call.moved 0 44 rfl).trans (congrArg some ref)
  have loaded : heldAddress.load e.taken = some (aliasVector retained) := by
    rw [heldAddress,Addr.load,(call.saved aliasLive rfl).slot_eq (by decide),st.acc]
    rfl
  exact ⟨call.kept rfl (by decide),
    ((call.after_locals (keep := [41]) rfl (by decide)).slot_eq (by decide)).trans read,
    call.view_at arg loaded⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
