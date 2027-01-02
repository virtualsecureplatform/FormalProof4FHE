module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOutputPair

@[expose] public section
/-! Trace both batch claim groups into the same successful assemble call and registered vector. -/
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
def BatchEnds (build : SwitchBuilders) (rows digits : List Datum) (q : Datum)
    (endRows reg : List Datum) :=
  ∃ d stride d' stride' input tail args,
    build.groups true [d,stride,.vector rows,.vector digits] = some input ∧
    build.groups false [d',stride',q,.vector endRows] = some tail ∧
    args[11]? = some input ∧ args[12]? = some tail ∧ build.assemble args = some (some reg)

theorem batch_ends (ready : BuildAt false api packet (.vector rows) mem)
    (shape : false = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (end₀ : extractionData api false packet endRows)
    (methods : BuildMethods lib build)
    (path : Walk lib 20 [318,322,326,331,335,339,343,347,350,352,353,354] mem after)
    (stages : after (.localSlot 469) = .vector reg) :
    ∃ q, TerminalRead false mem q ∧ BatchEnds build rows digits q endRows reg := by
  obtain ⟨_,first,path⟩ := path.uncons
  obtain ⟨_,second,path⟩ := path.uncons
  obtain ⟨d,stride,group⟩ := ready.batch_input shape data methods first second
  obtain ⟨_,t₁,path⟩ := path.uncons
  obtain ⟨_,t₂,path⟩ := path.uncons
  have saved := ((methods.inputRows.saved (keep := [7,429]) (d := 458) (fn := 165)
    first rfl rfl (by decide)).1).trans (methods.batchInputs.saved (keep := [7,429])
    (d := 453) (fn := 1094) second rfl rfl (by decide)).1
  have key := packet_carried ready.proofData (saved.thin (by simp))
  obtain ⟨d',stride',endPair⟩ := batch_end_pair key shape end₀ methods t₁ t₂
  rw [saved.slot_eq (show 429 ∈ [7,429] by decide)] at endPair
  obtain ⟨_,t₃,path⟩ := path.uncons
  obtain ⟨_,t₄,path⟩ := path.uncons
  obtain ⟨_,t₅,path⟩ := path.uncons
  obtain ⟨_,t₆,tail⟩ := path.uncons
  have h₁ := (methods.extractionRows.saved (keep := [453]) (d := 466) (fn := 1095)
    t₁ rfl rfl (by decide)).1
  have h₂ := (methods.batchOutputs.saved (keep := [453]) (d := 461) (fn := 1096)
    t₂ rfl rfl (by decide)).1
  have h₃ := (methods.coefficients.saved (keep := [453,461]) (d := 481) (fn := 169)
    t₃ rfl rfl (by decide)).1
  have h₄ := (methods.keys.saved (keep := [453,461]) (d := 485) (fn := 165)
    t₄ rfl rfl (by decide)).1
  have h₅ := (methods.values.saved (keep := [453,461]) (d := 490) (fn := 165)
    t₅ rfl rfl (by decide)).1
  have last := (h₃.trans h₄).trans h₅
  have carried := (last.slot_eq List.mem_cons_self).trans ((h₁.trans h₂).slot_eq List.mem_cons_self)
  obtain ⟨_,ev,obs⟩ := pure_step (d := 472) (fn := 192) t₆ methods.batch rfl
  obtain ⟨one,two⟩ := assembler_moves obs.ops
  obtain ⟨args,out,src,dst,result,reply⟩ := batch_inputs obs.answer
    ((obs.moved 11 493 rfl).trans (congrArg some (one.trans carried)))
    ((obs.moved 12 494 rfl).trans (congrArg some (two.trans (last.slot_eq (by decide)))))
  have same := batch_accepted tail stages (obs.stored.trans reply)
  exact ⟨_,rfl,d,stride,d',stride',_,_,_,group,endPair,src,dst,same ▸ result⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
