module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndVisitor

@[expose] public section
/-! Identify the gate index, mutable transcript and borrowed extraction proof at the callback's zero-verifier call. -/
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
structure ExtractReady (pin : Nat) (cfg proof : Addr) (sh : Datum)
    (n : Nat) (g : TerminalCell) (mem : Heap) : Prop where
  locals : BatchLocals batchPack (migrate push proof) n mem
  tx : mem (.localSlot 13) = allocated (callbackTx pin)
  shape : mem (.localSlot 14) = .pointer (layoutField batchPack 0) none
  selected : mem (.localSlot 17) = .pointer ((migrate push proof).element n) none
  layout : BatchLayout batchPack (migrate push cfg) batchTable sh mem
  apart : BatchSeparate batchPack (migrate push cfg) batchTable (migrate push proof) (callbackTx pin)
  cells : g.Loaded (migrate push cfg) batchTable (migrate push proof) n mem

set_option maxRecDepth 132000 in
set_option maxHeartbeats 16000000 in
theorem ExtractCallback.ready
    (args : ExtractCallback pin cfg₀ proof₀ sh n g₀ origin)
    (methods : FactorMethods lib checks)
    (prior : Before lib 79 2 origin mem) :
    ExtractReady pin cfg₀ proof₀ sh n g₀ mem := by
  have cert : Loop.Wiring.Prelude.certified 79 (workerPrior 79) = true := by decide +kernel
  have tr := (prior.walk (pcs := [0]) cert (by decide) rfl).single
  have wire : Wired 79 0 origin [.pointer (migrate push proof₀) none,.bits n] [] := by
    rw [←overwrite args.recv,←allocated_value args.cap,←overwrite args.args]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨read,put,kept⟩ := methods.first.read_result (d := 17) (fn := 1088)
    tr (by decide +kernel) wire (by simp)
  have indexed : mem (.localSlot 17) = .pointer ((migrate push proof₀).element n) none := by
    simp only [vecIndex,Loop.StdLib.index,Option.bind_eq_bind] at read
    obtain ⟨_,hit,out⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp hit
    split at step <;> try contradiction
    split at step <;> cases step
    exact out.symm
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,indexed,args.layout.saved kept,args.apart,args.cells.saved kept⟩
  all_goals
    rw [put,←overwrite args.recv,←allocated_value args.cap,←overwrite args.args]
    rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
