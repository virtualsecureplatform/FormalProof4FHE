module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndWire

@[expose] public section
/-! Derive the full set of gate rows at visitor entry from the actual proof and ciphertext columns. -/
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
variable {g₀ : TerminalCell} {gates : Fin total → TerminalCell}
open HayateRustUllbcRelocate (map_eq)
structure ExtractionArgs (pin : Nat) (cfg proof : Addr) (sh : Datum)
    (gates : Fin total → TerminalCell) (mem : Heap) : Prop where
  args : mem (.localSlot 2) = .pointer visitorPack none
  records : mem (.localSlot 3) = .pointer proof none
  layout : BatchLayout visitorPack cfg visitorTable sh mem
  apart : BatchSeparate visitorPack cfg visitorTable proof (Visitor.keyCell pin)
  cells : ∀ i, (gates i).Loaded cfg visitorTable proof i.val mem

theorem ExtractionArgs.saved
    (args : ExtractionArgs pin cfg₀ proof₀ sh gates mem)
    (live : SavedSlots [2,3] mem after) :
    ExtractionArgs pin cfg₀ proof₀ sh gates after :=
  ⟨(live.slot_eq (by decide)).trans args.args,(live.slot_eq (by decide)).trans args.records,
    args.layout.saved live,args.apart,fun i => (args.cells i).saved live⟩

theorem ExtractionArgs.write
    (args : ExtractionArgs pin cfg₀ proof₀ sh gates mem) (r : Datum) :
    ExtractionArgs pin cfg₀ proof₀ sh gates (replace mem (.allocation (Visitor.keyCell pin)) r) :=
  ⟨args.args,args.records,args.layout.write args.apart r,args.apart,
    fun i => (args.cells i).write args.apart r⟩

theorem ExtractInputs.batch_entry
    (inputs : ExtractInputs false api packet total fields₀ (factorShape num width nf terms) p.mem)
    (many : false = singleGate api.kind) (fit : total < 2^64)
    (fixed : value push (factorShape num width nf terms) = factorShape num width nf terms)
    (columns : extractionData api false packet endRows)
    (rows : ∀ i, (gates i).Indexed fields₀ endRows i.val) (stable : ∀ i, (gates i).Fixed)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup 20)
    (loc : p.number = 302) (event : p.event = some ev)
    (size : ev.request.values.length = (sourceBody 65).arity) :
    let start := enter 65 ev.taken ev.request.values
    ∃ pin cfg proof, Visitor.extract.Loaded total (Visitor.keyCell pin) [] start ∧
      ExtractionArgs pin cfg proof (factorShape num width nf terms) gates start := by
  obtain ⟨pin,tx⟩ := inputs.transcript
  obtain ⟨n,safe,cell,ref⟩ := inputs.data
  obtain ⟨cfg,setup,out,config⟩ := inputs.setup
  obtain ⟨t,table⟩ : BatchValues p.mem fields₀ := inputs.columns
  have data : Visitor.extract.ParentData total pin p.mem := ⟨inputs.gates rfl,fun _ => tx⟩
  obtain ⟨wire,pack⟩ := extract_wire tx ref (inputs.gates rfl) setup inputs.shape many
  obtain ⟨actual,live⟩ := wire.live valid loc event
  have pc := (receipt_front valid loc event wire.args_eq).2
  rw [←pc] at pack
  have secure : SecureRef true (batchVector api true n) := by
    intro r eq
    rw [show base (batchVector api true n) = some (.allocation n) by cases api <;> rfl] at eq
    cases eq
    exact safe
  have diff : BatchSeparate visitorPack (migrate push cfg) visitorTable
      (migrate push (batchVector api true n)) (Visitor.keyCell pin) := by
    refine ⟨?_,visitor_separate pin out,?_,visitor_separate pin secure⟩
    · change some (Root.allocation (2*435)) ≠ some (.allocation (2*(2*(2*pin)+1)+1))
      simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
      omega
    change some (Root.allocation (2*76)) ≠ some (.allocation (2*(2*(2*pin)+1)+1))
    simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
    omega
  refine ⟨pin,_,_,Visitor.loaded (prepared_receipt valid loc event) data fit size,?_,?_,
    packed_layout pack fixed,diff,?_⟩
  · exact MachineCode.arg (k := 1) (v := localPointer 435) size (by rw [actual];rfl)
  · exact MachineCode.arg (k := 2) (v := .pointer (batchVector api true n) none) size (by rw [actual];rfl)
  intro i
  have tables : (factorRoot 76).load ev.taken = some (storedBatch fields₀ t) := by
    rw [factorRoot,Addr.load,live.slot_eq List.mem_cons_self,table]
    rfl
  exact (rows i).receive (stable i) ((live.load out.outer).trans config) tables
    (proof₀ := batchVector api true n) (columns n ev.taken ((live.allocations n).trans cell)) _ _

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
