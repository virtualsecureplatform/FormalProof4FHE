module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorChecked

@[expose] public section
/-! Recover the returned element address and the value copied through an outer reference. -/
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
theorem PureStep.index_at
    (call : PureStep i j d vecIndex mem after m ev)
    (ref : ev.request.values[0]? = some (.pointer ptr none))
    (idx : ev.request.values[1]? = some (.bits n)) :
    after (.localSlot d) = .pointer (.element ptr n) none := by
  rw [call.stored]
  have res := call.answer
  generalize ev.request.values = xs at ref idx res
  cases xs with
  | nil => contradiction
  | cons x tail =>
    have head : x = _ := Option.some.inj ref
    subst x
    cases tail with
    | nil => contradiction
    | cons y ys =>
      have next : y = _ := Option.some.inj idx
      subst y
      cases ys with
      | cons => contradiction
      | nil =>
        rw [vecIndex,Loop.StdLib.index] at res
        obtain ⟨_,hit,out⟩ := Option.map_eq_some_iff.mp res
        obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp hit
        split at step <;> try contradiction
        split at step <;> cases step
        exact out.symm

theorem copy_through (ops : Locals i j mem after)
    (apart₀ : apart i j off (len+1) src dst = true)
    (code : (source i j).map (fun b => (b.body.drop off).take 1) =
      some [.assign (.slot tmp tmpTy) (.use (.copy place) bb)])
    (read : ∀ m, SavedSlots [src] mem m → HayateRustUllbcHeap.read m place = some v)
    (use : ∀ m, readPart i j (off+1) len dst (replace m (.localSlot tmp) v) = some q) :
    after (.localSlot dst) = q := by
  obtain ⟨b,found,steps⟩ := ops
  simp only [apart,found,Option.any_some,Bool.and_eq_true] at apart₀
  rw [found,Option.map_some,Option.some.injEq] at code
  obtain ⟨left,init,rest⟩ := splitSteps (n := off) steps
  obtain ⟨mid,selected,tail⟩ := splitSteps (n := 1) rest
  have loaded := read left (locals_kept init apart₀.1)
  rw [code] at selected
  have head : MachineCode.step left (.assign (.slot tmp tmpTy) (.use (.copy place) bb)) =
      some (replace left (.localSlot tmp) v) := by
    simp only [MachineCode.step,MachineCode.evaluate,take,operand,loaded,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  simp only [localSteps,head,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at selected
  subst mid
  obtain ⟨right,all,done⟩ := splitSteps (n := len) tail
  specialize use left
  simp only [readPart,found,Option.bind_eq_bind,Option.bind_some,←List.drop_drop,all,pure,
    Option.some.injEq] at use
  rw [List.drop_drop,Nat.add_comm 1 len] at done
  exact ((locals_kept done apart₀.2).slot_eq (List.mem_singleton_self _)).trans use

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
