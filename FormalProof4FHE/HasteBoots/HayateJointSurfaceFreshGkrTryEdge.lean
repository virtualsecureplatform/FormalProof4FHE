module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSizeInstall

@[expose] public section
/-! A normal edge out of a Result branch forces the called body to have passed -/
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


theorem normal_after_try
    (trn : Transition lib i j mem m₀)
    (edge : OnEdge lib i k dst m₀ after)
    (sig : tryAt i j = some (src,d)) (diff : dst ≠ l)
    (safe : (source i j).any (fun b =>
      b.body.all (Loop.Wiring.Scratch.operation [src])) = true)
    (reject : breakTarget lib i k d l) :
    tagOrBits (mem (.localSlot src)) = some 0 := by
  by_contra bad
  have fail : ∃ flow fields, m₀ (.localSlot d) = .data flow (some 1) fields := by
    obtain ⟨p,_,_,valid,rfl,rfl,rfl⟩ := trn
    have steps : Locals i p.number p.mem p.middle := ⟨_,valid.hit,valid.localRun⟩
    rw [←(steps.kept safe).slot_eq List.mem_cons_self] at bad
    simp only [tryAt,valid.hit,Option.bind_eq_bind,Option.bind_some] at sig
    have called := valid.called
    cases event : p.event with
    | none =>
      rw [event] at called
      have no := called.absent.1
      cases eq : p.raw.exit <;> rw [eq] at no sig <;> contradiction
    | some ev =>
      rw [event] at called
      obtain ⟨⟨_,_,exit⟩,call⟩ := called.visible
      rw [exit] at sig
      obtain ⟨flow,fields,slot₀⟩ := try_failed sig bad call
      have leave := valid.leaves
      rw [exit,HayateRustUllbcExit.leave] at leave
      rw [(Prod.mk.inj (Option.some.inj leave)).2] at slot₀
      exact ⟨_,_,slot₀⟩
  obtain ⟨flow,fields,failure⟩ := fail
  apply diff
  apply edge_fixed_next edge
  intro state gas stack
  rw [←overwrite failure]
  exact reject _ _ _ _ _ _

theorem preflight_tag
    (trn : Transition lib (algebraFor ver) 31 mem m₀)
    (edge : OnEdge lib (algebraFor ver) 33 36 m₀ after) :
    tagOrBits (mem (.localSlot 79)) = some 0 := by
  apply normal_after_try (d := 78) (l := 37) trn edge (by cases ver <;> rfl)
    (by decide) (by cases ver <;> rfl)
  intro _ _ _ _ _ _
  cases ver <;> exact ⟨_,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
