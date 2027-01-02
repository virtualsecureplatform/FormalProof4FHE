module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndLoans

@[expose] public section
/-! Prove the direct and indexed zero verifier calls receive exactly the submitted proof and checked shape. -/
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
theorem ExtractReady.sent
    (ready : ExtractReady pin cfg₀ proof₀ sh n g₀ mem) (stable : g₀.Fixed)
    (fixed : value push sh = sh)
    (prep : PreparedAt 79 2 mem m ev)
    (size : ev.request.values.length = (sourceBody 25).arity) :
    ZeroStart sh g₀.zero (enter 25 ev.taken ev.request.values) := by
  have live := prep.ops.kept (keep := [13,14]) (by decide +kernel)
  have tx := (prep.moved 0 13 rfl).trans (congrArg some ((live.slot_eq (by decide)).trans ready.tx))
  have shape := (prep.moved 1 14 rfl).trans (congrArg some ((live.slot_eq (by decide)).trans ready.shape))
  have ptr : m (.localSlot 15) = .pointer (proofZero (migrate push proof₀) n) none := by
    apply prep.ops.extract (lo := 2) (len := 2) ready.selected (by decide +kernel)
    intro _ eq
    rw [←overwrite eq]
    rfl
  have proof := (prep.moved 2 15 rfl).trans (congrArg some ptr)
  have held := prep.saved [] (by decide +kernel)
  exact ⟨_,_,_,zero_entry (ready.layout.saved held).shape (ready.cells.saved held).2.read
    ready.apart.layout ready.apart.proof fixed stable.proof tx shape proof size⟩

theorem ExtractInputs.sent
    (inputs : ExtractInputs true api packet total fields₀ (factorShape num width nf terms) mem)
    (one : true = singleGate api.kind)
    (data : g₀.Single api packet fields₀) (stable : g₀.Fixed)
    (fixed : value push (factorShape num width nf terms) = factorShape num width nf terms)
    (prep : PreparedAt 19 192 mem m ev)
    (size : ev.request.values.length = (sourceBody 25).arity) :
    ZeroStart (factorShape num width nf terms) g₀.zero (enter 25 ev.taken ev.request.values) := by
  obtain ⟨id,receiver⟩ := inputs.transcript
  obtain ⟨n,secure,loaded,ref⟩ := inputs.data
  have a : m (.localSlot 243) = transcriptRef id := by
    apply prep.ops.extract (lo := 7) (len := 1) receiver rfl
    intro _ eq
    rw [←overwrite eq]
    rfl
  have b : m (.localSlot 244) = localPointer 234 :=
    prep.ops.set (idx := 10) (len := 2) rfl (fun _ => rfl)
  have c : m (.localSlot 246) = .pointer (zeroAddress api n) none := by
    apply prep.ops.extract (lo := 14) (len := 2) ref rfl
    intro _ eq
    rw [←overwrite eq]
    cases api <;> first | rfl | contradiction
  have held := prep.saved [234] rfl
  have shape : (factorRoot 234).load ev.taken = some (factorShape num width nf terms) := by
    rw [factorRoot,Addr.load,held.slot_eq List.mem_cons_self]
    exact congrArg Datum.present inputs.shape
  have proof := data.zero n ev.taken ((held.allocations n).trans loaded)
  have apart₀ : base (zeroAddress api n) ≠ some (.allocation (2*(2*id)+1)) := by
    rw [show base (zeroAddress api n) = some (.allocation n) by cases api <;> rfl]
    simp only [shield,Bool.true_and,Bool.not_eq_true',beq_eq_false_iff_ne] at secure
    simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
    omega
  exact ⟨_,_,_,zero_entry shape proof (by intro h; cases h) apart₀ fixed stable.proof
    ((prep.moved 0 243 rfl).trans (congrArg some a)) ((prep.moved 1 244 rfl).trans (congrArg some b))
    ((prep.moved 2 246 rfl).trans (congrArg some c)) size⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
