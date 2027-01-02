module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndLast

@[expose] public section
/-! Compose the callback reads with the translated factor and subclaim tests at a single gate. -/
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
theorem batch_factor_result (safe : Storage lib)
    (methods : FactorMethods lib checks)
    (input : BatchLocals pack₀ proof₀ n mem)
    (layout : BatchLayout pack₀ cfg₀ tablePtr (factorShape num width nf terms) mem)
    (row : BatchRow cfg₀ tablePtr proof₀ n acc masks scalar values mem)
    (q : mem (.localSlot 9) = subclaimCell rows expected equality)
    (steps : Walk lib 79 callbackFactors mem after) :
    checks.success (factorList num width acc masks scalar rows values)
      (factorShape num width nf terms) (subclaimCell rows expected equality) := by
  have ready : PreCheck false mem (factorShape num width nf terms) (subclaimCell rows expected equality) :=
    ⟨q,rfl,show ∃ p, mem (.localSlot 6) = .pointer p none ∧ OuterRef p ∧
      p.load mem = some (factorShape num width nf terms) from
        ⟨_,input.shape,layout.outside,layout.shape⟩⟩
  apply ready.outcome safe methods steps
  intro final walk
  obtain ⟨m₁,s₁,walk⟩ := walk.uncons
  obtain ⟨m₂,s₂,walk⟩ := walk.uncons
  obtain ⟨m₃,s₃,walk⟩ := walk.uncons
  obtain ⟨m₄,s₄,walk⟩ := walk.uncons
  obtain ⟨m₅,s₅,walk⟩ := walk.uncons
  obtain ⟨m₆,s₆,walk⟩ := walk.uncons
  obtain ⟨m₇,s₇,walk⟩ := walk.uncons
  obtain ⟨m₈,s₈,last⟩ := walk.uncons
  obtain ⟨early,cfg,w,h,ends⟩ := input.first_column layout row.ends methods s₁ s₂
  obtain ⟨next,ac,mask,ptr⟩ := (input.saved (early.thin (by simp))).next_columns
    (layout.saved early) (row.mask.saved early) ends methods s₃ s₄ s₅
  have held := (early.thin (other := [3,5,9]) (by simp)).trans (next.thin (by simp))
  obtain ⟨m,e,obs⟩ := pure_step (d := 49) (fn := 413) s₆ methods.query rfl
  obtain ⟨b,query⟩ := batch_factor_body obs ptr (row.body.saved held) ((held.slot_eq (by decide)).trans q)
  have live := obs.kept (keep := [3,5,9,27,28,29,30,37]) rfl (by decide)
  have data := held.trans (live.thin (by simp))
  obtain ⟨done,point,proof⟩ := batch_factor_last methods
    ((data.slot_eq (by decide)).trans input.gate) ((data.slot_eq (by decide)).trans input.proof)
    query (row.proofValueAt.saved data) s₇ s₈
  have kept := (live.thin (other := [9,27,28,29,30,37]) (by simp)).trans (done.thin (by simp))
  have first := (next.thin (other := [27,28,29]) (by simp)).trans (kept.thin (by simp))
  apply FactorReady.result (solo := false) (cfg₀ := cfg₀) (ac₀ := extractColumn tablePtr 0 n)
    (mask₀ := extractColumn tablePtr 1 n) (proof₀ := proofValue proof₀ n) _ methods last.single
  refine ⟨(first.slot_eq (by decide)).trans cfg,(first.slot_eq (by decide)).trans w,
    (first.slot_eq (by decide)).trans h,(kept.slot_eq (by decide)).trans ac,
    (kept.slot_eq (by decide)).trans mask,(done.slot_eq (by decide)).trans b,point,proof,?_⟩
  intro dst stay
  have all := (held.thin (other := [9]) (by simp)).trans ((kept.thin (by simp)).trans stay)
  exact (row.saved all).inputs ((all.slot_eq List.mem_cons_self).trans q)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
