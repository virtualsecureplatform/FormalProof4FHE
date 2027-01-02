module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShapeDirect

@[expose] public section
/-! Identify batch width and variable count at their earlier reads in the switch preflight. -/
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
def BatchGeometry (m : Heap) (num width : Nat) :=
  m (.localSlot 65) = .bits num ∧ m (.localSlot 63) = .bits width

theorem batch_geometry (params : SwitchParameters mem ids (keyWords num width))
    (methods : ShapeMethods lib shape other) (std : PreludeMethods lib radix other)
    (steps : Walk lib 20 [59,63] mem after) : BatchGeometry after num width := by
  obtain ⟨m,columns,step⟩ := steps.uncons
  obtain ⟨arg,base,_,set₀⟩ := params
  have wire : Wired 20 59 mem [rolePointer base 2] [2] := by
    rw [←overwrite arg,←allocated_value set₀.cell]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have w := columns.foreign (d := 63) (fn := 77) std rfl rfl wire
  change other 77 _ _ = _ at w
  rw [methods.batchWidth] at w
  have w₀ := (wire.saved.load (a₀ := geometryWord (profileRole base 2) 1) set₀.roles.1).trans
    (set₀.geometry ⟨2,1,width⟩ (by simp [keyWords]))
  have saved := columns.kept (keep := [2]) std.safe (by decide +kernel)
  have live := set₀.kept saved
  have wire' : Wired 20 63 m [rolePointer base 2] [63] := by
    rw [←overwrite ((saved.slot_eq List.mem_cons_self).trans arg),←allocated_value live.cell]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have n := step.single.foreign (d := 65) (fn := 109) std rfl rfl wire'
  change other 109 _ _ = _ at n
  rw [methods.batchVars] at n
  have n₀ := (wire'.saved.load (a₀ := geometryWord (profileRole base 2) 0) live.roles.1).trans
    (live.geometry ⟨2,0,num⟩ (by simp [keyWords]))
  have held := step.single.kept (keep := [63]) std.safe (by decide +kernel)
  exact ⟨Option.some.inj (n.symm.trans n₀),(held.slot_eq List.mem_cons_self).trans
    (Option.some.inj (w.symm.trans w₀))⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
