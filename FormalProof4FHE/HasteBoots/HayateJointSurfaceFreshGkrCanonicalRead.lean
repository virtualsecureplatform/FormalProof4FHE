module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCanonical

@[expose] public section
/-! The accepted Result hands the entire canonical column table to the size and tree checks -/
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

variable {canon : List Datum → Option (List Datum)} {pack : Addr} {req : Request}

theorem canonical_out
    (clean : lib.cleanup = Parents.discard)
    (path₀ : Walk lib (algebraFor ver) [11,13,15,18] mem after)
    (ret : mem (.localSlot 10) = okValue 751 (.vector rows)) :
    after (.localSlot 8) = .vector rows := by
  obtain ⟨m₀,a,rest⟩ := path₀.uncons
  obtain ⟨m₁,b,rest⟩ := rest.uncons
  obtain ⟨m₂,c,d⟩ := rest.uncons
  have step : m₀ (.localSlot 9) = okValue 750 (.vector rows) := by
    apply fixed_step (test := fun m => m (.localSlot 9) = okValue 750 (.vector rows)) a
    intro _ _ _
    rw [←overwrite ret]
    cases ver <;> exact ⟨_,_,rfl,rfl⟩
  have held := ((quiet_saved b clean (keep := [9]) (by cases ver <;> rfl)
    (by cases ver <;> rfl)).slot_eq List.mem_cons_self).trans step
  have move : m₂ (.localSlot 8) = .vector rows := by
    apply fixed_step (test := fun m => m (.localSlot 8) = .vector rows) c
    intro _ _ _
    rw [←overwrite held]
    cases ver <;> exact ⟨_,_,rfl,rfl⟩
  exact ((quiet_saved d.single clean (keep := [8]) (by cases ver <;> rfl)
    (by cases ver <;> rfl)).slot_eq List.mem_cons_self).trans move

set_option maxHeartbeats 28000000 in
theorem canonical_route (ver : Entry) : Loop.Wiring.Prelude.certified (algebraFor ver) requestBack = true := by
  cases ver <;> decide +kernel

theorem FullRequests.result
    (start₀ : FullRequests 4 rows origin)
    (calls : CanonicalCalls lib (algebraFor ver) canon)
    (clean : lib.cleanup = Parents.discard)
    (seen : Before lib (algebraFor ver) 22 origin mem) :
    ∃ out, canon rows = some out ∧ mem (.localSlot 8) = .vector out := by
  have path₀ := seen.walk (pcs := (0 :: requestPrelude) ++ [7,11,13,15,18])
    (canonical_route ver) (algebra_bound ver) (by decide)
  obtain ⟨_,prior,tail⟩ := path₀.split
  obtain ⟨_,call,rest⟩ := tail.uncons
  obtain ⟨out,run,ret⟩ := (start₀.prepared clean calls prior).canonical calls call
  exact ⟨out,run,canonical_out clean rest ret⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
