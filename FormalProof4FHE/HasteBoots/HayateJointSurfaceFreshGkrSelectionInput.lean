module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafGuard

@[expose] public section
/-! Track both mutable transcript arguments while retaining the proof and checked lookup outputs. -/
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

def SelectionGuard (lib : Imports S) (ver : Entry) :=
  ∀ j ∈ selectionSites, ImportAt lib (algebraFor ver) j false selectionKeep

structure SelectionInput (g : AlgebraArgs) (ℓ tx : Nat) (trials pt : List Datum)
    (q : LeafQuery) (m : Heap) : Prop where
  proof : m (.localSlot 6) = .pointer g.proof none
  baseAt : base g.proof = some (.allocation ℓ)
  transcript : m (.localSlot 1) = txCell tx
  separate : tx ≠ ℓ
  sources : OuterRead (lookupField g.proof 3) (.vector g.sources) m
  history : m (.localSlot 208) = .vector trials
  point : m (.localSlot 209) = .vector pt
  query : m (.localSlot 268) = q.encode

theorem AlgebraChecked.selection (st : AlgebraChecked g n j d total origin mem)
    (entry₀ : AlgebraEntry g ℓ tx origin) (hist : mem (.localSlot 208) = .vector trials)
    (point : mem (.localSlot 209) = .vector pt) (query : mem (.localSlot 268) = pulled.encode) :
    SelectionInput g ℓ tx trials pt pulled mem :=
  ⟨st.ready.proof,entry₀.atRoot,st.transcript.trans entry₀.txRef,entry₀.apart₀,
    st.ready.sources,hist,point,query⟩

theorem SelectionInput.held (input : SelectionInput g ℓ tx trials pt pulled mem)
    (save : RowKept selectionKeep ℓ mem after) : SelectionInput g ℓ tx trials pt pulled after :=
  ⟨(save.slot_eq (by decide)).trans input.proof,input.baseAt,
    (save.slot_eq (by decide)).trans input.transcript,input.separate,
    ⟨input.sources.outer,(same_root_read (ptr := lookupField g.proof 3)
      input.baseAt save.cell).trans input.sources.read⟩,
    (save.slot_eq (by decide)).trans input.history,(save.slot_eq (by decide)).trans input.point,
    (save.slot_eq (by decide)).trans input.query⟩

theorem SelectionInput.pair_protected (input : SelectionInput g ℓ tx trials pt pulled mem)
    (ver : Entry) (free : tx ≠ root) : RowLoans (algebraFor ver) 223 root selectionKeep mem := by
  intro loans hit mid taken xs prep p member
  have both : Parents.mutableAt (algebraFor ver) 223 = some [.arg 0,.arg 1] := by
    cases ver <;> rfl
  cases Option.some.inj (both.symm.trans hit)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · have ptr : mid (.localSlot 327) = txCell tx :=
      prep.body.extract (lo := 8) (len := 1) input.transcript (by cases ver <;> rfl)
        (fun _ addr => by rw [←overwrite addr];cases ver <;> rfl)
    have ref := (prep.argument 0 327 (by cases ver <;> rfl)).trans (congrArg some ptr)
    simp [rowLoan,HayateRustUllbcEffects.follow,ref,txCell,Datum.present,Datum.target,
      staysOff,base,rowTarget,Ne.symm free]
  have ptr : mid (.localSlot 328) = localPointer 122 :=
    prep.body.set (idx := 11) (len := 2) (by cases ver <;> rfl) (fun _ => by cases ver <;> rfl)
  have ref := (prep.argument 1 328 (by cases ver <;> rfl)).trans (congrArg some ptr)
  simp [rowLoan,HayateRustUllbcEffects.follow,ref,localPointer,Datum.present,Datum.target,
    staysOff,base,rowTarget,selectionKeep]

theorem SelectionInput.pair (input : SelectionInput g ℓ tx trials pt pulled mem)
    (ver : Entry) : RowLoans (algebraFor ver) 223 ℓ selectionKeep mem :=
  input.pair_protected ver input.separate

theorem SelectionInput.closed (input : SelectionInput g ℓ tx trials pt pulled mem)
    (clean : lib.cleanup = Parents.discard) (guard₀ : SelectionGuard lib ver)
    (path : Walk lib (algebraFor ver) [221,223] mem after) :
    RowKept selectionKeep ℓ mem after ∧ SelectionInput g ℓ tx trials pt pulled after := by
  obtain ⟨_,a,b⟩ := path.uncons
  have first : RowKept selectionKeep ℓ mem _ := row_kept (unchanged_import a clean
    (guard₀ 221 (by decide)) (by cases ver <;> rfl))
  have live := input.held first
  have last := row_transition b.single (slot := 6) (keep := selectionKeep) (ℓ := ℓ)
    (by decide) (by rw [atRow,live.proof];exact live.baseAt)
    (guard₀ 223 (by decide)).row clean (live.pair ver) (by cases ver <;> rfl)
  exact ⟨first.trans last,live.held last⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
