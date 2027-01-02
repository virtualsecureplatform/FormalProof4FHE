module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrJobSent

@[expose] public section
/-! Preserve both vector borrows across the stacked helper construction and each call boundary. -/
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

open Parents (carries apart reborrow keeps)
open HayateRustUllbcEffects (destination)
variable {more : List Nat} {key : Bool}

theorem ImportAt.restrict (big : ImportAt lib i j key more)
    (sub : keep.all more.contains = true) : ImportAt lib i j key keep := by
  intro x m req ans y issue call
  have all := big _ _ _ _ _ issue call
  apply List.all_eq_true.mpr
  intro c hit
  have legal := List.all_eq_true.mp all c hit
  unfold allowedWrite offShield at legal ⊢
  cases baseAt : (destination m req.values c).bind base with
  | none => rw [baseAt] at legal; contradiction
  | some r =>
    rw [baseAt] at legal
    cases r with
    | localSlot d =>
      simp only [Option.any_some,shield,Bool.not_eq_true'] at legal ⊢
      by_contra bad
      have held := List.all_eq_true.mp sub d (by simpa using bad)
      rw [held] at legal
      contradiction
    | _ => exact legal

structure JobStorage (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  protect : ∀ j ∈ rowPrior 22, ImportAt lib 22 j false stackParameters

theorem CostContract.jobs (ok : CostContract lib radix) (clean : lib.cleanup = Parents.discard) :
    JobStorage lib := by
  refine ⟨clean,?_⟩
  intro j active
  refine ok.protect (by decide) ?_
  rw [costWatches,List.contains_iff_mem.mpr active]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem JobStorage.held (storage : JobStorage lib)
    (start₀ : JobInputs make b 5 origin) (prior : Before lib 22 34 origin mem) :
    JobInputs make b 5 mem := by
  have clear : (rowPrior 22).all (plainBlock [5,6] 22) = true := by decide +kernel
  refine row_last (lib := lib) (i := 22) (j := 34) (origin := origin)
    (F := JobInputs make b 5) ?_
  apply row_history prior (dst := 34) (by simp [inInterval]) (by decide +kernel)
    (by decide) start₀
  intro j m t inside _ live step
  have saved := unchanged_import step storage.clean
    ((storage.protect _ inside).restrict (keep := [5,6]) (by decide))
    (List.all_eq_true.mp clear j inside)
  obtain ⟨⟨rs,fs,data,first,second⟩⟩ := live
  exact ⟨rs,fs,data,first.kept (saved.thin (by decide)),second.kept (saved.thin (by decide))⟩

theorem FullRequests.cross (valid : FullRequests src rows mem)
    (fixed : value push (.vector rows) = .vector rows) (sent : Sends i j k mem after)
    (saved : keeps [] i j = true) (arg : carries i j n d = true)
    {lo u v h t : Nat} (safe : apart i j lo 1 src d = true)
    (copy : (source i j).map (fun b => (b.body.drop lo).take 1) =
      some [reborrow src d u v h t]) :
    FullRequests (n+1) rows after := by
  obtain ⟨⟨p,ptr,stored⟩⟩ := valid
  obtain ⟨_,_,_,ops,kept,rfl,args⟩ := sent.unpack saved
  exact ⟨_,(args _ _ arg).trans (congrArg (value push) (ops.slice ptr safe copy)),
    (stored.saved kept).enter fixed _ _⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
