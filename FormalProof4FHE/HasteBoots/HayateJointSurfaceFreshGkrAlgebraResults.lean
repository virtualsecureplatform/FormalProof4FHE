module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraEntry

@[expose] public section
/-! Follow the compiled map_err and Try success arm into the caller's ticket vector. -/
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

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
variable {g : AlgebraArgs}
theorem fixed_step (trn : Transition lib i j mem after)
    (eval : ∀ (x : S) fuel depth, ∃ pc m, singleStep lib i j mem x fuel depth =
      some (pc,m,x) ∧ test m) : test after := by
  obtain ⟨p,gas,steps,valid,rfl,rfl,rfl⟩ := trn
  obtain ⟨_,_,eq,good⟩ := eval p.start gas steps
  simp only [singleStep,valid.hit,Option.bind_some,valid.executed,
    Option.some.injEq,Prod.mk.injEq] at eq
  rwa [eq.2.1]

theorem edge_fixed_next (edge : OnEdge lib i j dst mem after)
    (eval : ∀ (x : S) fuel depth, ∃ m, singleStep lib i j mem x fuel depth =
      some (some k,m,x)) : dst = k := by
  obtain ⟨p,gas,steps,valid,rfl,next,rfl,rfl⟩ := edge.step
  obtain ⟨_,eq⟩ := eval p.start gas steps
  simp only [singleStep,valid.hit,Option.bind_some,valid.executed,
    Option.some.injEq,Prod.mk.injEq] at eq
  exact Option.some.inj (next.symm.trans eq.1)

theorem algebra_ticket_map
    (trn : Transition lib (algebraFor ver) 95 mem after)
    (ret : mem (.localSlot 131) = ticketsResult seen) :
    SavedSlots algebraKeep mem after ∧ after (.localSlot 130) = okValue 766 (.vector seen) := by
  apply fixed_step (test := fun m => SavedSlots algebraKeep mem m ∧
    m (.localSlot 130) = okValue 766 (.vector seen)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem algebra_ticket_branch
    (trn : Transition lib (algebraFor ver) 96 mem after)
    (ret : mem (.localSlot 130) = okValue 766 (.vector seen)) :
    SavedSlots algebraKeep mem after ∧ after (.localSlot 129) = okValue 765 (.vector seen) := by
  apply fixed_step (test := fun m => SavedSlots algebraKeep mem m ∧
    m (.localSlot 129) = okValue 765 (.vector seen)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem algebra_ticket_tag
    (trn : Transition lib (algebraFor ver) 97 mem after)
    (ret : mem (.localSlot 129) = okValue 765 (.vector seen)) :
    SavedSlots algebraKeep mem after ∧ after (.localSlot 129) = okValue 765 (.vector seen) := by
  apply fixed_step (test := fun m => SavedSlots algebraKeep mem m ∧
    m (.localSlot 129) = okValue 765 (.vector seen)) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem algebra_ticket_move
    (trn : Transition lib (algebraFor ver) 98 mem after)
    (ret : mem (.localSlot 129) = okValue 765 (.vector seen)) :
    SavedSlots algebraKeep mem after ∧ after (.localSlot 128) = .vector seen := by
  apply fixed_step (test := fun m => SavedSlots algebraKeep mem m ∧
    m (.localSlot 128) = .vector seen) trn
  intro x fuel depth
  rw [←overwrite ret]
  cases ver <;> exact ⟨_,_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem ticket_walk (trn : Walk lib (algebraFor ver) [95,96,97,98] mem after)
    (ret : mem (.localSlot 131) = ticketsResult seen) :
    SavedSlots algebraKeep mem after ∧ after (.localSlot 128) = .vector seen := by
  obtain ⟨_,a,tail⟩ := trn.uncons
  obtain ⟨_,b,tail⟩ := tail.uncons
  obtain ⟨_,c,d⟩ := tail.uncons
  obtain ⟨s₁,w₁⟩ := algebra_ticket_map a ret
  obtain ⟨s₂,w₂⟩ := algebra_ticket_branch b w₁
  obtain ⟨s₃,w₃⟩ := algebra_ticket_tag c w₂
  obtain ⟨s₄,w₄⟩ := algebra_ticket_move d.single w₃
  exact ⟨s₁.trans (s₂.trans (s₃.trans s₄)),w₄⟩

theorem algebra_unmasked (edge : OnEdge lib (algebraFor ver) 107 dst mem after)
    (plain : mem (.localSlot 7) = noMasks) : dst = 110 := by
  apply edge_fixed_next edge
  intro x fuel depth
  rw [←overwrite plain]
  cases ver <;> exact ⟨_,rfl⟩

theorem algebra_guard (trn : Transition lib (algebraFor ver) 107 mem after)
    (plain : mem (.localSlot 7) = noMasks) :
    SavedSlots (128::148::algebraKeep) mem after := by
  apply fixed_step (test := SavedSlots (128::148::algebraKeep) mem) trn
  intro x fuel depth
  rw [←overwrite plain]
  cases ver <;> exact ⟨_,_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
