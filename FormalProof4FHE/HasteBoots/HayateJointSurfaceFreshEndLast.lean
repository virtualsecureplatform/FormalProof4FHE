module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndColumns

@[expose] public section
/-! Tie the final scalar, query and extraction-value borrows to the callback inputs. -/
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
theorem batch_factor_body
    (obs : PureStep 79 27 49 derefVec mem after m ev)
    (ptr₀ : mem (.localSlot 45) = .pointer ptr none)
    (data : OuterRead ptr (.data 5 none [.bits scalar]) mem)
    (claim : mem (.localSlot 9) = subclaimCell rows expected equality) :
    after (.localSlot 44) = .data 5 none [.bits scalar] ∧
    after (.localSlot 49) = endView (factorPoint false) rows := by
  have word : m (.localSlot 44) = .data 5 none [.bits scalar] := by
    apply copy_through (src := 45) (off := 0) (len := 0) (tmp := 44) (tmpTy := 457)
      (bb := true) (place := .deref (.slot 45 65071) 457) (v := .data 5 none [.bits scalar]) obs.ops rfl rfl
    · exact fun _ kept => outer_operand ptr₀ data.outer data.read kept _ _
    exact fun _ => rfl
  have loan : m (.localSlot 50) = .pointer (factorPoint false) none :=
    obs.ops.set (idx := 7) (len := 2) rfl (fun _ => rfl)
  exact ⟨((obs.after_locals (keep := [44]) rfl (by decide)).slot_eq List.mem_cons_self).trans word,
    obs.view_at ((obs.moved 0 50 rfl).trans (congrArg some loan))
      (factor_query (((obs.saved [9] rfl).slot_eq List.mem_cons_self).trans claim))⟩

theorem batch_factor_last
    (methods : FactorMethods lib checks)
    (gate : mem (.localSlot 3) = .bits n)
    (proof : mem (.localSlot 5) = .pointer proof₀ none)
    (query : mem (.localSlot 49) = endView (factorPoint false) rows)
    (data : OuterRead (proofValue proof₀ n) (.vector values) mem)
    (first : Transition lib 79 28 mem m₁) (second : Transition lib 79 29 m₁ after) :
    SavedSlots [9,27,28,29,30,37,44] mem after ∧
    after (.localSlot 48) = endView (factorPoint false) rows ∧
    after (.localSlot 53) = endView (proofValue proof₀ n) values := by
  obtain ⟨m,e,a⟩ := pure_step (d := 56) (fn := 1088) first methods.last rfl
  obtain ⟨m',e',b⟩ := pure_step (d := 53) (fn := 73) second methods.readValues rfl
  have ref : m (.localSlot 57) = .pointer proof₀ none := by
    apply a.ops.extract (lo := 8) (len := 1) proof rfl
    intro m eq
    rw [←overwrite eq]
    rfl
  have idx := copied_slot (dst := 58) (off := 10) a.ops gate rfl rfl
  have sent := a.index_at ((a.moved 0 57 rfl).trans (congrArg some ref))
    ((a.moved 1 58 rfl).trans (congrArg some idx))
  have loan := a.ops.slice (lo := 0) (dst := 48) (a := 60280) (b := 20349)
    (c := 533) (e := 48434) (k := rows.length) query rfl rfl
  have live := a.kept (keep := [9,27,28,29,30,37,44]) rfl (by decide)
  have keep := (a.after_locals (keep := [48]) rfl (by decide)).trans (b.kept rfl (by decide))
  exact ⟨live.trans (b.kept rfl (by decide)),(keep.slot_eq List.mem_cons_self).trans loan,
    read_batch_values b sent (data.saved live)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
