module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectLift

@[expose] public section
/-! Require the rotation builder's successful return and recover its actual digit, lift and product arguments. -/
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
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
variable {b : Bool} {zv : Datum} {m₄ m₅ : Heap}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {out : Option (List Datum)} {reg : List Datum}
    {x₁ y₁ : S} {ans₁ : Reply} {a₁ : Call α} {ps' : List (Passage S)}
    {xs₁ : List Datum} {fuel₁ depth₁ : Nat} {post₁ : Heap} {sq : Datum}
variable {builder : List Datum → Option (Option (List Datum))}
    {middle : Heap} {e : Receipt}
theorem rotation_accepted (path : Walk lib 5 [233,234,235] mem after)
    (result : after (.localSlot 299) = .vector reg)
    (reply : mem (.localSlot 301) = rotationReply out) : out = some reg := by
  obtain ⟨m,branch,path⟩ := path.uncons
  obtain ⟨m',tag,last⟩ := path.uncons
  cases out with
  | none =>
    let bad := Datum.data 172 (some 1) [.data 36 (some 1) [.data 10 none [.tuple []]]]
    have broke : m (.localSlot 300) = bad := by
      apply branch.observed
      intro x fuel depth
      rw [←overwrite reply]
      rfl
    have flow : m' (.localSlot 300) = bad := by
      apply tag.observed
      intro x fuel depth
      rw [←overwrite broke]
      rfl
    obtain ⟨p,_,_,valid,pc,rfl,_⟩ := last.single
    have exec : (source 5 235).bind (fun b => localSteps b.body p.mem) = some p.middle := by
      rw [←pc,valid.hit,Option.bind_some,valid.localRun]
    rw [←overwrite flow] at exec
    have no : (source 5 235).bind
        (fun b => localSteps b.body (replace p.mem (.localSlot 300) bad)) = none := rfl
    rw [no] at exec
    contradiction
  | some cs =>
    have good : m (.localSlot 300) = okValue 172 (.vector cs) := by
      apply branch.observed
      intro x fuel depth
      rw [←overwrite reply]
      rfl
    have flow : m' (.localSlot 300) = okValue 172 (.vector cs) := by
      apply tag.observed
      intro x fuel depth
      rw [←overwrite good]
      rfl
    have copied : after (.localSlot 299) = .vector cs := by
      apply last.single.observed
      intro x fuel depth
      rw [←overwrite flow]
      rfl
    exact congrArg some (Datum.vector.inj (copied.symm.trans result))

def RotationStageArgs (builder : RotationBuilder) (rows reg : List Datum) :=
  ∃ args, builder args = some (some reg) ∧ args[0]? = some (.bits 8) ∧
    args[4]? = some (.bits 1) ∧ args[5]? = some (.tuple rows)

theorem rotation_stage_args
    (calls : RotationBuildMethods lib builder)
    (count : mem (.localSlot 49) = .bits 8) (flag : mem (.localSlot 295) = .bits 1)
    (product : mem (.localSlot 162) = .tuple rows)
    (steps : Walk lib 5 [231,233,234,235] mem after)
    (result : after (.localSlot 299) = .vector reg) :
    RotationStageArgs builder rows reg := by
  obtain ⟨_,first,tail⟩ := steps.uncons
  obtain ⟨m,ev,obs⟩ := pure_step (d := 301) (fn := 131) first calls.make rfl
  have word : m (.localSlot 302) = .bits 8 := by
    refine obs.ops.extract (lo := 6) (len := 1) count rfl ?_
    intro t h
    rw [←overwrite h]
    rfl
  have lift : m (.localSlot 306) = .bits 1 := by
    refine obs.ops.extract (lo := 14) (len := 1) flag rfl ?_
    intro t h
    rw [←overwrite h]
    rfl
  have copied : m (.localSlot 307) = .tuple rows := by
    refine obs.ops.extract (lo := 17) (len := 1) product rfl ?_
    intro t h
    rw [←overwrite h]
    rfl
  obtain ⟨out,run,ans⟩ := Option.map_eq_some_iff.mp obs.answer
  have same := rotation_accepted (out := out) tail result (obs.stored.trans ans.symm)
  exact ⟨_,same ▸ run,(obs.moved 0 302 rfl).trans (congrArg some word),
    (obs.moved 4 306 rfl).trans (congrArg some lift),(obs.moved 5 307 rfl).trans (congrArg some copied)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
