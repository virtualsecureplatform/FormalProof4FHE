module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorBorrow

@[expose] public section
/-! Read the exact factor rows at both terminal checks and derive the successful boolean result. -/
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
def checkTail (solo : Bool) := readFactorsAt solo :: callCheckAt solo :: afterVerify solo

theorem PreCheck.accepted (ready : PreCheck solo mem sh sub₀)
    (methods : FactorMethods lib checks)
    (rows : mem (.localSlot (factorSlot solo)) = .vector answers)
    (steps : Walk lib (endMethod solo) (checkTail solo) mem after) :
    checks.check sub₀ sh (.vector answers) = some true := by
  obtain ⟨m,read,steps⟩ := steps.uncons
  obtain ⟨m',call,rest⟩ := steps.uncons
  obtain ⟨held,sub,ref,view⟩ := ready.row_refs methods rows read
  have method : ReadOnlyAt lib (endMethod solo) (callCheckAt solo) checks.verify := by
    cases solo
    · exact methods.batchAccept
    exact methods.accept
  obtain ⟨m'',ev,obs⟩ := pure_step (d := verifySlot solo) (fn := 416) call method
    (by cases solo <;> rfl)
  have keep := obs.ops.kept (keep := [checkSubRef solo,checkShapeRef solo]) (by cases solo <;> rfl)
  have arg₀ := (obs.moved 0 (checkSubRef solo) (by cases solo <;> rfl)).trans
    (congrArg some ((keep.slot_eq List.mem_cons_self).trans sub))
  have arg₁ := (obs.moved 1 (checkShapeRef solo) (by cases solo <;> rfl)).trans
    (congrArg some ((keep.slot_eq (by simp)).trans ref))
  have loan := obs.ops.slice (lo := 0) (src := checkRowRef solo)
    (dst := if solo then 285 else 68) (a := if solo then 32382 else 65083)
    (b := 11274) (c := 533) (e := if solo then 32381 else 65082)
    (a₀ := .root (.localSlot (factorSlot solo))) (k := answers.length) view
    (by cases solo <;> rfl) (by cases solo <;> rfl)
  have arg₂ := (obs.moved 2 (if solo then 285 else 68) (by cases solo <;> rfl)).trans
    (congrArg some loan)
  have kept := held.trans (obs.saved _ (by cases solo <;> rfl))
  obtain ⟨claim,shape⟩ := ready.loans kept
  have loaded : (Addr.root (.localSlot (factorSlot solo))).load ev.taken = some (.vector answers) := by
    rw [Addr.load,kept.slot_eq List.mem_cons_self,rows]
    rfl
  have factors : readVector ev.taken (factorView solo answers) = some (.vector answers) := read_vector loaded
  have answer := obs.answer
  unfold EndChecks.verify at answer
  split at answer <;> try contradiction
  rename_i a b c eq
  rw [eq] at arg₀ arg₁ arg₂
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at arg₀ arg₁ arg₂
  rw [arg₀,arg₁,arg₂] at answer
  change readVector ev.taken (.pointer (.root (.localSlot (factorSlot solo)))
    (some answers.length)) = _ at factors
  simp only [claim,shape,factors,Option.bind_eq_bind,Option.bind_some] at answer
  obtain ⟨b,done,eq⟩ := Option.bind_eq_some_iff.mp answer
  rw [←zero_accepted rest (obs.stored.trans (Option.some.inj eq).symm)]
  exact done

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
