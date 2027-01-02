module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShapeBatch

@[expose] public section
/-! Keep the batch dimensions across lookup calls and derive both arguments of the terminal shape builder. -/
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
theorem batch_shape_inputs
    (safe : Storage lib) (start : KeyFrame false k origin)
    (params : SwitchParameters origin ids (keyWords num width))
    (methods : ShapeMethods lib shape other) (checks : SwitchChecks lib dims test₀ radix other)
    (before : Before lib 20 295 origin mem) : BatchGeometry mem num width := by
  have step (j : Nat) (m m' : Heap) (pc : j ∈ 66 :: variableTail)
      (prior : Before lib 20 j origin m) (tr : Transition lib 20 j m m')
      (held : HasTranscript m ∧ BatchGeometry m num width) :
      HasTranscript m' ∧ BatchGeometry m' num width := by
    obtain ⟨⟨id,tx⟩,n,w⟩ := held
    have code := List.all_eq_true.mp variables_path.2 _ pc
    have saved := safe.guarded_step rfl tr code (batch_loans safe prior tx (by decide))
    exact ⟨⟨id,(saved.slot (by decide)).trans tx⟩,
      (saved.slot (by decide)).trans n,(saved.slot (by decide)).trans w⟩
  suffices HasTranscript mem ∧ BatchGeometry mem num width from this.2
  apply frame_interval before variables_path.1 (by decide) rfl
  · intro m m' seen tr
    obtain ⟨_,prior,path⟩ := seen.segment (srcPC := 59) (pcs := [59,63])
      (extract_profile_path false).2.2 (by decide) rfl
    have inputs := safe.extraction_profile (solo := false) start.transcript params prior (by decide)
    have live := safe.key_live start checks.std checks.read seen (by decide)
    exact step 66 m m' List.mem_cons_self seen tr
      ⟨live.transcript start,batch_geometry inputs methods checks.std path⟩
  exact fun j m m' use => step j m m' (List.mem_cons_of_mem _ use)

def shapeLocal (solo : Bool) := if solo then 234 else 426

theorem end_shape
    (safe : Storage lib) (start : KeyFrame solo k origin)
    (params : SwitchParameters origin ids (keyWords num width))
    (methods : ShapeMethods lib shape other) (checks : SwitchChecks lib dims test₀ radix other)
    (before : Before lib (endpointMethod solo) (extractBlock solo) origin mem) :
    shape num width = some (mem (.localSlot (shapeLocal solo))) := by
  cases solo
  · obtain ⟨m,prior,path⟩ := before.segment (srcPC := 295) (pcs := [295])
      (extract_profile_path false).2.2 (by decide) rfl
    obtain ⟨n,w⟩ := batch_shape_inputs safe start params methods checks prior
    have args : Wired 20 295 m [.bits num,.bits width] [] := by
      rw [←overwrite n,←overwrite w]
      exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
    exact (methods.batch.read_result (d := 426) (fn := 973) path.single rfl args (by simp)).1
  obtain ⟨m,prior,path⟩ := before.segment (srcPC := 182) (pcs := [182,186,189])
    (extract_profile_path true).2.2 (by decide) rfl
  have inputs := safe.extraction_profile (solo := true) start.transcript params prior (by decide)
  exact direct_geometry inputs methods path

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
