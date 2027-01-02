module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShapeTransit

@[expose] public section
/-! Preserve the submitted accumulator and public output columns through the terminal extraction call. -/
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
def EndColumns (solo : Bool) (g : HeaderData) (mem : Heap) :=
  if solo then
    mem (.localSlot 9) = g.ends true ∧ mem (.localSlot 10) = g.outMasks true ∧
    mem (.localSlot 11) = g.outBodies true
  else BatchValues mem g

theorem EndColumns.saved (cols : EndColumns solo fields₀ mem)
    (held : Shielded true (cipherSlots solo) mem after) :
    EndColumns solo fields₀ after := by
  cases solo
  · obtain ⟨t,slot₀⟩ : BatchValues mem fields₀ := cols
    exact show BatchValues after fields₀ from ⟨t,(held.slot (by decide)).trans slot₀⟩
  simp only [EndColumns,ite_true] at cols ⊢
  exact ⟨(held.slot (by decide)).trans cols.1,(held.slot (by decide)).trans cols.2.1,
    (held.slot (by decide)).trans cols.2.2⟩

theorem CipherColumns.terminal
    (cols : CipherColumns solo origin fields₀)
    (safe : Storage lib) (start : KeyFrame solo k origin)
    (checks : SwitchChecks lib dims test₀ radix other)
    (seen : Before lib (endpointMethod solo) (extractBlock solo) origin mem) :
    EndColumns solo fields₀ mem := by
  have step (j : Nat) (m m' : Heap) (pc : j ∈ cipherStart solo :: cipherTail solo)
      (prior : Before lib (endpointMethod solo) j origin m)
      (tr : Transition lib (endpointMethod solo) j m m')
      (held : HasTranscript m ∧ EndColumns solo fields₀ m) :
      HasTranscript m' ∧ EndColumns solo fields₀ m' := by
    obtain ⟨⟨id,tx⟩,cells⟩ := held
    have code := List.all_eq_true.mp (cipher_path solo).2 _ pc
    have saved : Shielded true (cipherSlots solo) m m' := by
      cases solo
      · exact safe.guarded_step rfl tr code (batch_loans safe prior tx (by decide))
      exact safe.guarded_step rfl tr code (single_loans safe prior tx)
    exact ⟨⟨id,(saved.slot (by cases solo <;> decide)).trans tx⟩,cells.saved saved⟩
  suffices HasTranscript mem ∧ EndColumns solo fields₀ mem from this.2
  apply frame_interval seen (cipher_path solo).1 (by cases solo <;> decide) (by cases solo <;> rfl)
  · intro m m' prior tr
    apply step _ m m' List.mem_cons_self prior tr
    cases solo
    · have live := safe.key_live start checks.std checks.read prior (by decide)
      obtain ⟨t,_,stored⟩ := checked_batch cols checks.std checks.batch prior
      exact ⟨live.transcript start,show BatchValues _ _ from ⟨t,stored⟩⟩
    obtain ⟨_,_,_,data⟩ := cols.single_data
    obtain ⟨⟨ac,mask,body⟩,_⟩ := cols.single_cells data prior checks.direct.normalize safe
    exact ⟨safe.single_early start prior,show EndColumns true _ _ from by
      simp only [EndColumns,ite_true,data.endpoint,data.output,data.scalar]
      exact ⟨ac,mask,body⟩⟩
  exact fun j m m' use => step j m m' (List.mem_cons_of_mem _ use)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
