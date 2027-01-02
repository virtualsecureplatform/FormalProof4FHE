module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorProof

@[expose] public section
/-! Recover all factor operands and the successful zero check from the direct path. -/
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
theorem direct_factor_result (safe : Storage lib)
    (methods : FactorMethods lib checks)
    (setup : mem (.localSlot 8) = .pointer cfg₀ none)
    (cfg : OuterRef cfg₀) (config : cfg₀.load mem = some keyConfig)
    (layout : mem (.localSlot 234) = factorShape num width nf terms)
    (ends : mem (.localSlot 9) = .vector acc)
    (mask : mem (.localSlot 10) = .vector masks)
    (body : mem (.localSlot 11) = .data 5 none [.bits scalar])
    (q : mem (.localSlot 239) = subclaimCell rows expected equality)
    (saved : KeyPacket api packet mem) (one : true = singleGate api.kind)
    (data : extractionData api true packet values)
    (steps : Walk lib 19 (factorSteps true) mem after) :
    checks.success (factorList num width acc masks scalar rows values)
      (factorShape num width nf terms) (subclaimCell rows expected equality) := by
  have ready : PreCheck true mem (factorShape num width nf terms) (subclaimCell rows expected equality) :=
    ⟨q,rfl,show mem (.localSlot 234) = _ ∧ _ from ⟨layout,rfl⟩⟩
  apply ready.outcome safe methods steps
  intro final walk
  obtain ⟨m₁,s₁,walk⟩ := walk.uncons
  obtain ⟨m₂,s₂,walk⟩ := walk.uncons
  obtain ⟨m₃,s₃,walk⟩ := walk.uncons
  obtain ⟨m₄,s₄,last⟩ := walk.uncons
  obtain ⟨n,_,submitted,ref⟩ := saved
  obtain ⟨live,ptr,w,h,ac,masks⟩ := direct_factor_columns methods setup layout ends mask s₁ s₂
  obtain ⟨kept,ms,scalar',point,proof⟩ := direct_factor_last methods
    ((live.slot_eq (by decide)).trans body) masks ((live.slot_eq (by decide)).trans q)
    ((live.allocations n).trans submitted) ((live.slot_eq List.mem_cons_self).trans ref) one data s₃ s₄
  apply FactorReady.result (solo := true) (cfg₀ := cfg₀) (ac₀ := factorRoot 9)
    (mask₀ := factorRoot 10) (proof₀ := extractionAddr api n) _ methods last.single
  refine ⟨(kept.slot_eq (by decide)).trans ptr,(kept.slot_eq (by decide)).trans w,
    (kept.slot_eq (by decide)).trans h,(kept.slot_eq (by decide)).trans ac,ms,scalar',point,proof,?_⟩
  intro dst stay
  exact factor_direct_load cfg config ends mask q submitted data
    ((live.thin (by simp)).trans ((kept.thin (by simp)).trans stay))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
