module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrJobSites

@[expose] public section
/-! Identify both vectors returned by each accepted virtual request builder -/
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
variable {make : JobBuilder} {js : JobSite} {reqs forms : List Datum}

theorem job_produced
    (read : jobCall make b mem xs = some v) :
    ∃ len rs fs, make b len = some (rs,fs) ∧ v = okValue 315 (jobPair rs fs) ∧
      virtualOutput b v = true := by
  unfold jobCall at read
  split at read <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp read
  split at ok <;> try contradiction
  generalize (if b then 8 else 5 : Nat) = baseBits at ok
  split at ok <;> try contradiction
  obtain ⟨⟨rs,fs⟩,run,done⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at done
  split at done <;> try contradiction
  cases done
  exact ⟨_,_,_,run,rfl,by assumption⟩

structure JobData (make : JobBuilder) (b : Bool) (rs fs : List Datum) : Prop where
  generated : ∃ len, make b len = some (rs,fs)
  ordinals : virtualOutput b (okValue 315 (jobPair rs fs)) = true

structure JobValues (js : JobSite) (rs fs : List Datum) (m : Heap) : Prop where
  rows : m (.localSlot js.row) = .vector rs
  forms : m (.localSlot js.linear) = .vector fs

theorem JobMethods.built
    (calls : JobMethods lib make js)
    (path₀ : Walk lib js.outer js.initial origin mem) :
    ∃ rs fs, JobData make js.main rs fs ∧ JobValues js rs fs mem := by
  obtain ⟨m₁,a,path₀⟩ := path₀.uncons
  obtain ⟨m₂,branch,path₀⟩ := path₀.uncons
  obtain ⟨m₃,tag,c⟩ := path₀.uncons
  obtain ⟨_,_,call⟩ := pure_step (d := js.reply) (fn := 370) a calls.builder
    (by cases js <;> rfl)
  obtain ⟨len,rs,fs,run,answer,shape⟩ := job_produced call.answer
  have ret := call.stored.trans answer
  have flow : m₂ (.localSlot js.flow) = okValue 314 (jobPair rs fs) := by
    apply fixed_step (test := fun m => m (.localSlot js.flow) = okValue 314 (jobPair rs fs)) branch
    intro _ _ _
    rw [←overwrite ret]
    cases js <;> exact ⟨_,_,rfl,rfl⟩
  have cur₀ : m₃ (.localSlot js.flow) = okValue 314 (jobPair rs fs) := by
    apply fixed_step (test := fun m => m (.localSlot js.flow) = okValue 314 (jobPair rs fs)) tag
    intro _ _ _
    rw [←overwrite flow]
    cases js <;> exact ⟨_,_,rfl,rfl⟩
  refine ⟨rs,fs,⟨⟨len,run⟩,answer ▸ shape⟩,?_⟩
  apply fixed_step (test := JobValues js rs fs) c.single
  intro _ _ _
  rw [←overwrite cur₀]
  cases js <;> exact ⟨_,_,rfl,rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
