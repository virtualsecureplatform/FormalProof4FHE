module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildFields

@[expose] public section
/-! Match the direct query and digit values to the fourth argument of the successful switch builder. -/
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
theorem BuildAt.direct_input (ready : BuildAt true api packet (.vector rows) mem)
    (shape : true = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (methods : BuildMethods lib build)
    (step : Transition lib 19 247 mem after) :
    build.copy true (.vector rows) (.vector digits) = some (after (.localSlot 301)) := by
  obtain ⟨m,ev,obs⟩ := pure_step (d := 301) (fn := 980) step methods.directInputs rfl
  have points : m (.localSlot 302) = .vector rows := by
    apply obs.ops.extract (lo := 13) (len := 1) ready.points rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨ℓ,_,loaded,ref⟩ := ready.proofData
  have address : m (.localSlot 303) = .pointer (digitAddr api ℓ) none := by
    apply obs.ops.extract (lo := 16) (len := 2) ref rfl
    intro m live
    rw [←overwrite live]
    cases api <;> first | rfl | contradiction
  rw [obs.stored]
  apply pair_inputs obs.answer
  · exact (obs.moved 0 302 rfl).trans (congrArg some points)
  rw [obs.moved 1 303 rfl,address,Option.bind_some]
  exact data ℓ ev.taken (((obs.saved [] rfl).allocations ℓ).trans loaded)

def DirectBuild (build : SwitchBuilders) (rows digits reg : List Datum) :=
  ∃ input args, build.copy true (.vector rows) (.vector digits) = some input ∧
    args[3]? = some input ∧ build.direct args = some (some reg)

theorem direct_build (ready : BuildAt true api packet (.vector rows) mem)
    (shape : true = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (methods : BuildMethods lib build)
    (path : Walk lib 19 [247,249,252,255,259,262] mem after)
    (stages : after (.localSlot 295) = .vector reg) :
    DirectBuild build rows digits reg := by
  obtain ⟨m₁,first,path⟩ := path.uncons
  obtain ⟨m₂,second,path⟩ := path.uncons
  obtain ⟨m₃,third,rest⟩ := path.uncons
  have copied := ready.direct_input shape data methods first
  have saved := (methods.directOutputs.saved second (d := 307) (fn := 981)
    (keep := [301]) rfl rfl (by decide)).1
  obtain ⟨m,ev,obs⟩ := pure_step (d := 297) (fn := 982) third methods.single rfl
  have keep := obs.ops.kept (keep := [301]) rfl
  obtain ⟨out,run,ans⟩ := Option.map_eq_some_iff.mp obs.answer
  have same := direct_accepted (out := out) rest stages (obs.stored.trans ans.symm)
  exact ⟨_,_,copied,(obs.moved 3 301 rfl).trans
    (congrArg some ((saved.trans keep).slot_eq List.mem_cons_self)),same ▸ run⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
