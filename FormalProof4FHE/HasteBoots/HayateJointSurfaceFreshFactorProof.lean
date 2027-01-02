module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorColumns

@[expose] public section
/-! Follow the direct output body, returned point and submitted extraction vector through the last two borrows. -/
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
theorem direct_factor_last
    (methods : FactorMethods lib checks)
    (body : mem (.localSlot 11) = .data 5 none [.bits scalar])
    (mask : mem (.localSlot 263) = endView (factorRoot 10) masks)
    (q : mem (.localSlot 239) = subclaimCell rows expected equality)
    (packet₀ : mem (.allocation n) = packet)
    (ref : mem (.localSlot 7) = .pointer (Parents.switching api n) none)
    (one : true = singleGate api.kind)
    (data : extractionData api true packet values)
    (third : Transition lib 19 210 mem m₁)
    (last : Transition lib 19 215 m₁ after) :
    SavedSlots [9,10,239,255,256,257,258] mem after ∧
    after (.localSlot 262) = endView (factorRoot 10) masks ∧
    after (.localSlot 266) = .data 5 none [.bits scalar] ∧
    after (.localSlot 267) = endView (factorPoint true) rows ∧
    after (.localSlot 272) = endView (extractionAddr api n) values := by
  obtain ⟨m,e,a⟩ := pure_step (d := 268) (fn := 413) third methods.point rfl
  obtain ⟨m',e',b⟩ := pure_step (d := 272) (fn := 73) last methods.values rfl
  have live := a.kept (keep := [7,9,10,239,255,256,257,258]) rfl (by decide)
  have holds := (live.thin (other := [9,10,239,255,256,257,258]) (by simp)).trans
    (b.kept rfl (by decide))
  have args := (a.after_locals (keep := [262,266]) rfl (by decide)).trans (b.kept rfl (by decide))
  have send := a.ops.slice (lo := 0) (dst := 262) (a := 32366) (b := 1371)
    (c := 533) (e := 32365) (k := masks.length) mask rfl rfl
  have val : m (.localSlot 266) = .data 5 none [.bits scalar] := by
    apply a.ops.extract (lo := 3) (len := 1) body rfl
    intro m eq
    rw [←overwrite eq]
    rfl
  have loan : m (.localSlot 269) = .pointer (factorPoint true) none :=
    a.ops.set (idx := 8) (len := 2) rfl (fun _ => rfl)
  have point := a.view_at (ptr := factorPoint true)
    ((a.moved 0 269 rfl).trans (congrArg some loan))
    (factor_query (solo := true) (((a.saved [239] rfl).slot_eq List.mem_cons_self).trans q))
  have query := b.ops.slice (lo := 0) (dst := 267) (a := 32370) (b := 20349)
    (c := 533) (e := 32369) (k := rows.length) point rfl rfl
  have read : m' (.localSlot 273) = .pointer (extractionAddr api n) none := by
    apply b.ops.extract (lo := 6) (len := 2) ((live.slot_eq List.mem_cons_self).trans ref) rfl
    intro m eq
    rw [←overwrite eq]
    cases api <;> first | rfl | contradiction
  refine ⟨holds,(args.slot_eq (by decide)).trans send,(args.slot_eq (by decide)).trans val,
    ((b.after_locals (keep := [267]) rfl (by decide)).slot_eq List.mem_cons_self).trans query,?_⟩
  exact b.view_at ((b.moved 0 273 rfl).trans (congrArg some read))
    (data n e'.taken (((b.saved [] rfl).allocations n).trans ((live.allocations n).trans packet₀)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
