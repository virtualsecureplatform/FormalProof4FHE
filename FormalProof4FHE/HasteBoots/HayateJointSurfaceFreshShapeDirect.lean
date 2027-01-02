module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShapeProfile

@[expose] public section
/-! Follow the two coefficient parameter getters and extraction shape constructor on the direct switch. -/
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
theorem direct_geometry (params : SwitchParameters mem ids (keyWords num width))
    (methods : ShapeMethods lib shape other)
    (steps : Walk lib 19 [182,186,189] mem after) :
    shape num width = some (after (.localSlot 234)) := by
  obtain ⟨m,vars,steps⟩ := steps.uncons
  obtain ⟨m',columns,step⟩ := steps.uncons
  obtain ⟨arg,base,_,set₀⟩ := params
  have wire : Wired 19 182 mem [rolePointer base 2] [2] := by
    rw [←overwrite arg,←allocated_value set₀.cell]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨saved,n⟩ := methods.directVars.wired (d := 235) (fn := 109) vars rfl
    wire (by decide) (val := .bits num) fun _ held =>
      (held.load (a₀ := geometryWord (profileRole base 2) 0) set₀.roles.1).trans
        (set₀.geometry ⟨2,0,num⟩ (by simp [keyWords]))
  have live := set₀.kept saved
  have wire' : Wired 19 186 m [rolePointer base 2] [235] := by
    rw [←overwrite ((saved.slot_eq List.mem_cons_self).trans arg),←allocated_value live.cell]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨preserved,w⟩ := methods.directWidth.wired (d := 237) (fn := 77) columns rfl
    wire' (by decide) (val := .bits width) fun _ held =>
      (held.load (a₀ := geometryWord (profileRole base 2) 1) live.roles.1).trans
        (live.geometry ⟨2,1,width⟩ (by simp [keyWords]))
  have finish : Wired 19 189 m' [.bits num,.bits width] [] := by
    rw [←overwrite ((preserved.slot_eq List.mem_cons_self).trans n),←overwrite w]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact (methods.single.read_result (d := 234) (fn := 973) step.single rfl finish (by simp)).1

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
