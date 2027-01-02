module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraBudget

@[expose] public section
/-! Derive both proof dimensions and the successful integer sum from the normal branch -/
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

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
variable {g : AlgebraArgs}
open HayateRustRun (Line)
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {line : Line α S} {path₀ : List (Passage (State α T))}
    {seedHit topHit layerHit : Passage (State α T)} {ev₁ ev₂ ev₃ : Receipt}
variable {baseHit : Passage (State α T)}
open Parents (Nested Sends)
variable {ℓ tx : Nat} {b : Bool}
variable {inside : Heap}
variable {total : List Datum → List Datum → Nat → Option Bool}


structure CheckedSize (g : AlgebraArgs) (n j d : Nat)
    (total : List Datum → List Datum → Nat → Option Bool) : Prop where
  jobs : g.top.length = j
  layers : g.layers.length = n-1
  pool : g.sources.length = d
  correct : total g.rows g.mults (2^n) = some true

theorem SizeChecks.succeeded
    (calls : SizeChecks lib (algebraFor ver) total) (clean : lib.cleanup = Parents.discard)
    (b86 : Before lib (algebraFor ver) 86 origin mem)
    (pre : ∀ m, Before lib (algebraFor ver) 49 origin m → AlgebraSize g n j d m) :
    AlgebraSize g n j d mem ∧ CheckedSize g n j d total := by
  have cert := (algebra_edges ver).1
  have top := algebra_bound ver
  obtain ⟨m85,b85,e85⟩ := step_back (j := 85) b86 cert top (by decide) rfl
  obtain ⟨m82,b82,e82⟩ := step_back (j := 82) b85 cert top (by decide) rfl
  obtain ⟨m80,b80,e80⟩ := step_back (j := 80) b82 cert top (by decide) rfl
  obtain ⟨m76,b76,e76⟩ := step_back (j := 76) b80 cert top (by decide) rfl
  obtain ⟨m73,b73,e73⟩ := step_back (j := 73) b76 cert top (by decide) rfl
  obtain ⟨m69,b69,e69⟩ := step_back (j := 69) b73 cert top (by decide) rfl
  obtain ⟨m64,b64,e64⟩ := step_back (j := 64) b69 cert top (by decide) rfl
  obtain ⟨m60,b60,e60⟩ := step_back (j := 60) b64 cert top (by decide) rfl
  obtain ⟨m56,b56,e56⟩ := step_back (j := 56) b60 cert top (by decide) rfl
  obtain ⟨m52,b52,e52⟩ := step_back (j := 52) b56 cert top (by decide) rfl
  obtain ⟨m49,b49,e49⟩ := step_back (j := 49) b52 cert top (by decide) rfl
  obtain ⟨s₁,t₁⟩ := (pre _ b49).top_size calls clean e49.transition ⟨e52⟩
  obtain ⟨s₂,t₂⟩ := s₁.layers_size calls clean e56.transition e60.transition ⟨e64⟩
  obtain ⟨s₃,t₃⟩ := s₂.sources_size calls clean e69.transition e73.transition ⟨e76⟩
  obtain ⟨s₄,l,r⟩ := s₃.views calls e80.transition
  obtain ⟨_,_,read⟩ := pure_step (d := 112) (fn := 1350) e82.transition calls.budget
    (by cases ver <;> rfl)
  have s₅ := s₄.input.kept (read.kept (by cases ver <;> rfl) (by decide))
  exact ⟨s₅.kept (quiet_saved e85.transition clean (by cases ver <;> rfl)
    (by cases ver <;> rfl)),t₁,t₂,t₃,s₄.correct calls l r e82.transition ⟨e85⟩⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
