module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildRegions

@[expose] public section
/-! Carry the exact sampled query and the proof pointer across the switch verifier. -/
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
structure BuildAt (solo : Bool) (api : Surface) (packet pts : Datum) (mem : Heap) : Prop where
  transcript : HasTranscript mem
  proofData : KeyPacket api packet mem
  points : mem (.localSlot (queryLocal solo)) = pts

theorem BuildAt.transfer (held : BuildAt solo api packet pts mem)
    (safe : Storage lib) (prior : Before lib (endpointMethod solo) j origin mem)
    (live : j ∈ prepareDigitPC solo :: beforeBuild solo)
    (tr : Transition lib (endpointMethod solo) j mem after) :
    BuildAt solo api packet pts after := by
  have code := List.all_eq_true.mp (to_build solo).2 _ live
  obtain ⟨id,had⟩ := held.transcript
  have saved : Shielded true [1,7,queryLocal solo] mem after := by
    cases solo
    · exact safe.guarded_step rfl tr code (batch_loans safe prior had (by decide))
    exact safe.guarded_step rfl tr code (single_loans safe prior had)
  exact ⟨⟨id,(saved.slot List.mem_cons_self).trans had⟩,
    held.proofData.saved (saved.thin (by simp)),(saved.slot (by simp)).trans held.points⟩

theorem BuildAt.from_check (safe : Storage lib)
    (run : Execution (handler lib fuel depth) lib.cleanup (endpointMethod solo) post y
      (some 0) origin x ps)
    (checked : Occurs ps (prepareDigitPC solo) p) (sample : BuildAt solo api packet pts p.mem)
    (seen : Occurs ps (buildStart solo) p') : BuildAt solo api packet pts p'.mem := by
  have top : endpointMethod solo < count := by cases solo <;> decide
  apply seen.interval run (to_build solo).1 top (by cases solo <;> rfl)
  · intro r earlier
    cases unique_occurrence (unique_check solo) top run checked earlier
    exact sample.transfer safe (checked.prefix_run run) List.mem_cons_self (checked.move run)
  intro n m m' live prior tr held
  exact held.transfer safe prior (List.mem_cons_of_mem _ live) tr

theorem staged (safe : Storage lib)
    (run : Execution (handler lib fuel depth) lib.cleanup (endpointMethod solo) post y
      (some 0) origin x ps)
    (seen : Occurs ps (stageCheck solo) p)
    (slot₀ : p.mem (.localSlot (stageLocal solo)) = .vector reg) :
    ∃ r, Occurs ps (buildEnd solo) r ∧
      r.after (.localSlot (stageLocal solo)) = .vector reg := by
  have top : endpointMethod solo < count := by cases solo <;> decide
  suffices ∃ r, Occurs ps (buildEnd solo) r ∧
      r.after (.localSlot (stageLocal solo)) = p.mem (.localSlot (stageLocal solo)) by
    rwa [slot₀] at this
  apply seen.interval (P := fun m => ∃ r, Occurs ps (buildEnd solo) r ∧
    r.after (.localSlot (stageLocal solo)) = m (.localSlot (stageLocal solo))) run
    (to_stages solo).1 top (by cases solo <;> rfl)
    (fun r hit => ⟨r,hit,rfl⟩)
  rintro n m m' live _ tr ⟨r,hit,eq⟩
  have code := List.all_eq_true.mp (to_stages solo).2 _ live
  have ok := safe.guarded_step (by cases solo <;> rfl) tr code (by simp)
  exact ⟨r,hit,eq.trans (ok.slot List.mem_cons_self).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
