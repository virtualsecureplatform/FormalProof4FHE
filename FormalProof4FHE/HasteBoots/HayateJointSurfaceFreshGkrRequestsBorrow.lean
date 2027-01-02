module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRequestsPost

@[expose] public section
/-! Prove the indexed configuration and count vector references share one request index. -/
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
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
def topLoanKeep := 23::24::topKeep

theorem TopState.config
    (st : TopState ta idx seen mem)
    (pos : mem (.localSlot 27) = .bits idx)
    (ran : Resumes lib 68 post y (some 14) mem x) :
    ∃ m, SavedSlots topLoanKeep mem m ∧
      m (.localSlot 25) = .pointer (requestPointer ta idx) none ∧
      m (.localSlot 34) = .bits idx ∧ Resumes lib 68 post y (some 15) m x := by
  obtain ⟨m,ops,rest⟩ := ran.bounds (d := 36) (k := 15) ⟨_,_,_,rfl⟩
  have index₀ : m (.localSlot 34) = .bits idx :=
    ops.extract (lo := 7) (len := 1) st.current (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  have keep := (ops.kept (keep := topLoanKeep) (by decide +kernel)).write
    (d := 36) .vacant (by decide)
  have cfg : m (.localSlot 25) = .pointer (requestPointer ta idx) none := by
    obtain ⟨b,hit,run⟩ := ops
    obtain ⟨m₀,prefix₀,suffix⟩ := splitSteps (n := 2) run
    have first : (source 68 14).map (fun b => b.body.take 2) =
        some [configLoan,.assign (.slot 25 57625) (.ref .shared (.deref (.slot 26 57626) 28406)
          (.lit .unit 603))] := rfl
    rw [hit,Option.map_some,Option.some.injEq] at first
    rw [first,localSteps,config_loan st.requests pos] at prefix₀
    have safe : (source 68 14).any (fun bb =>
        (bb.body.drop 2).all (Loop.Wiring.Scratch.operation [25])) = true := by decide +kernel
    rw [hit,Option.any_some] at safe
    have live := locals_kept suffix safe
    rw [live.slot_eq List.mem_cons_self,←Option.some.inj prefix₀]
    rfl
  exact ⟨_,keep,cfg,index₀,rest⟩

theorem TopState.count_wire
    (st : TopState ta idx seen mem) (pos : mem (.localSlot 34) = .bits idx) :
    Wired 68 15 mem [.pointer (countsPointer ta idx) none] (25::topLoanKeep) := by
  have first : front 68 15 mem = lastFront 68 15 0 mem := rfl
  have step₀ := front_step (i := 68) (j := 15) (off := 0)
    (by intro b hit; cases hit; rfl)
    (entry_borrow (dst := 33) (srcTy := 57442) (sliceTy := 46828)
      (elemTy := 3194) (md := 603) (dstTy := 57628) st.counts pos)
  have eq := first.trans step₀
  constructor <;> rw [taken,eq]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
