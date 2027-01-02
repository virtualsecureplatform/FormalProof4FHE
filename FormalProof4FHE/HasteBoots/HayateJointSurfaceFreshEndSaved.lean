module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndResult

@[expose] public section
/-! Keep the four shared extraction references disjoint from the nested transcript write. -/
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
structure BatchSeparate (pack cfg table proof : Addr) (tx : Nat) : Prop where
  layout : base pack ≠ some (.allocation tx)
  setup : base cfg ≠ some (.allocation tx)
  data : base table ≠ some (.allocation tx)
  proof : base proof ≠ some (.allocation tx)

theorem BatchLayout.write (layout : BatchLayout pack₀ cfg₀ tablePtr sh mem)
    (apart₀ : BatchSeparate pack₀ cfg₀ tablePtr proof₀ id) (r : Datum) :
    BatchLayout pack₀ cfg₀ tablePtr sh (replace mem (.allocation id) r) :=
  ⟨layout.outside,(load_away_key (ptr := layoutField pack₀ 0) apart₀.layout _).trans layout.shape,
    (load_away_key (ptr := layoutField pack₀ 1) apart₀.layout _).trans layout.setup,
    (load_away_key (ptr := layoutField pack₀ 2) apart₀.layout _).trans layout.data⟩

theorem BatchRow.write (row : BatchRow cfg₀ tablePtr proof₀ n acc masks scalar values mem)
    (apart₀ : BatchSeparate pack₀ cfg₀ tablePtr proof₀ id) (r : Datum) :
    BatchRow cfg₀ tablePtr proof₀ n acc masks scalar values (replace mem (.allocation id) r) :=
  ⟨row.config.away r apart₀.setup,row.ends.away r apart₀.data,row.mask.away r apart₀.data,
    row.body.away r apart₀.data,row.proofValueAt.away r apart₀.proof⟩

def callbackLive := [3,5,6,7,8]

theorem zero_writeback
    (tr : Transition lib 79 2 mem after)
    (tx : mem (.localSlot 13) = allocated id) :
    ∃ r, SavedSlots callbackLive (replace mem (.allocation id) r) after := by
  obtain ⟨mid,taken,post,written,xs,ans,step⟩ := nested_step
    (k := 25) (keep := callbackLive) tr (by decide +kernel)
  have save := step.args.ops.kept (keep := [13]) (by decide +kernel)
  have receiver := (step.args.moved 0 13 rfl).trans
    (congrArg some ((save.slot_eq List.mem_cons_self).trans tx))
  have updates := step.changes
  have writes := step.changed
  rw [show paths 25 = [.arg 0] by rfl] at updates
  generalize ans.changes = changes at updates writes
  cases updates with
  | cons head tail =>
    cases tail
    obtain ⟨a,v,_,_,rfl⟩ := head
    simp only [effects,List.foldlM_cons,HayateRustUllbcEffects.apply,HayateRustUllbcEffects.destination,
      HayateRustUllbcEffects.follow,receiver,allocated,Datum.present,Datum.target,
      Option.bind_eq_bind,Option.bind_some,HayateRustUllbcStore.store,List.foldlM_nil] at writes
    cases writes
    refine ⟨v,SavedSlots.trans ?_ step.placed⟩
    refine ⟨?_,?_,List.map_inj_left.mpr ?_⟩
    · intro d
      by_cases eq : d = id
      · subst d
        rw [root_eq,root_eq]
      rw [away (by simpa using eq),away (by simpa using eq),step.early.allocations]
    · intro d
      exact step.early.globals d
    intro d h
    exact step.early.slot_eq h

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
