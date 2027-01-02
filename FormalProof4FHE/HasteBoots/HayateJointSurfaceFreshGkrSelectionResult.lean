module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSelectionReturn

@[expose] public section
/-! Return the selected claims and retain the precise representative-building call for both layouts. -/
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

/-- Retain the particular call which selected representatives. This permits a
    later proof about root aliasing to use the very call whose result was copied. -/
def Representatives (lib : Imports S) (ver : Entry) (origin : Heap) (reps : List Datum) :=
  ∃ first m t u v, Walk lib (algebraFor ver) [221,223] origin first ∧
    Walk lib (algebraFor ver) [225,227,228] first m ∧
    Transition lib (algebraFor ver) 229 m t ∧ OnEdge lib (algebraFor ver) 230 231 t u ∧
    Transition lib (algebraFor ver) 231 u v ∧ v (.localSlot 330) = .vector reps

theorem SelectMethods.retained
    (methods : SelectMethods lib (algebraFor ver) chooseClaims)
    (guard₀ : SelectionGuard lib ver) (clean : lib.cleanup = Parents.discard)
    (path : Walk lib (algebraFor ver) [225,227,228] mem after) :
    SavedSlots selectionKeep mem after := by
  obtain ⟨_,a,tail⟩ := path.uncons
  obtain ⟨_,b,c⟩ := tail.uncons
  exact (unchanged_import a clean methods.used.imports (by cases ver <;> rfl)).trans
    ((unchanged_import b clean methods.cells.imports (by cases ver <;> rfl)).trans
      (unchanged_import c.single clean (guard₀ 228 (by decide)) (by cases ver <;> rfl)))

theorem SelectionInput.representatives
    (input : SelectionInput g ℓ tx trials pt pulled mem)
    (methods : SelectMethods lib (algebraFor ver) chooseClaims)
    (guard₀ : SelectionGuard lib ver) (clean : lib.cleanup = Parents.discard)
    (run : AcceptsFrom lib (algebraFor ver) post 221 mem) :
    ∃ reps m, Representatives lib ver mem reps ∧ SelectionInput g ℓ tx trials pt pulled m ∧
      m (.localSlot 330) = .vector reps ∧ AcceptsFrom lib (algebraFor ver) post 240 m := by
  have rej := selection_errors ver clean
  obtain ⟨_,close,r₁⟩ := rej.walk (pcs := [221,223]) (dst := 225) run
    (by cases ver <;> decide +kernel)
  obtain ⟨_,call,r₂⟩ := rej.walk (pcs := [225,227,228]) (dst := 229) r₁
    (by cases ver <;> decide +kernel)
  obtain ⟨_,a,r₃⟩ := rej.edge (k := 230) r₂ (by cases ver <;> decide +kernel)
  obtain ⟨_,b,r₄⟩ := rej.edge (k := 231) r₃ (by cases ver <;> decide +kernel)
  obtain ⟨_,c,r₅⟩ := rej.edge (k := 233) r₄ (by cases ver <;> decide +kernel)
  obtain ⟨_,d,r₆⟩ := rej.edge (k := 237) r₅ (by cases ver <;> decide +kernel)
  obtain ⟨_,e,r₇⟩ := rej.edge (k := 240) r₆ (by cases ver <;> decide +kernel)
  have live := (input.closed clean guard₀ close).2
  have s₁ := methods.retained guard₀ clean call
  have s₂ := unchanged_import a.transition clean (guard₀ 229 (by decide)) (by cases ver <;> rfl)
  have s₃ := quiet_saved (keep := selectionKeep) b.transition clean
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  have s₄ := quiet_saved (keep := selectionKeep) c.transition clean
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  obtain ⟨s₅,reps,indices⟩ := methods.representatives d.transition
  have s₆ := quiet_saved (keep := 330::selectionKeep) e.transition clean
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  have last := s₅.trans s₆
  have kept := s₁.trans (s₂.trans (s₃.trans (s₄.trans (last.thin (by decide)))))
  exact ⟨reps,_,⟨_,_,_,_,_,close,call,a.transition,b,c.transition,indices⟩,
    live.held (row_kept kept),(last.slot_eq List.mem_cons_self).trans indices,r₇⟩

theorem SelectionInput.returned (input : SelectionInput g ℓ tx trials pt pulled mem)
    (methods : SelectMethods lib (algebraFor ver) chooseClaims)
    (guard₀ : SelectionGuard lib ver) (clean : lib.cleanup = Parents.discard)
    (run : AcceptsFrom lib (algebraFor ver) post 221 mem) :
    ∃ reps targets, Representatives lib ver mem reps ∧
      chooseClaims reps pulled.matrices g.sources = some (some targets) ∧
      post (.localSlot 0) =
        algebraResult trials pt (pickedClaims reps pulled.matrices targets) := by
  have rej := selection_errors ver clean
  obtain ⟨reps,m,selected,args,indices,r⟩ := input.representatives methods guard₀ clean run
  obtain ⟨_,path,next⟩ := rej.walk (pcs := [240,244,246]) (dst := 248) r
    (by cases ver <;> decide +kernel)
  obtain ⟨kept,res,read,ret⟩ := args.prepared methods path indices
  obtain ⟨targets,_,rfl,held,chosen,last⟩ := selected_success rej next ret
  have live := args.held (row_kept (kept.trans held))
  exact ⟨reps,targets,selected,read,selected_return clean last live.history live.point chosen⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
