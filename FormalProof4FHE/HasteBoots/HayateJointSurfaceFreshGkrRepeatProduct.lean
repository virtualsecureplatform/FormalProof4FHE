module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatMultiply

@[expose] public section
/-! Track table, scalar and multiplicity loans through the independently computed product. -/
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
def repeatPair := 30::repeatLate

theorem repeat_table
    (data : mem (.localSlot 13) = .vector table)
    (calls : RepeatMethods machine rep layer cub)
    (ran : Resumes machine 82 post stop (some 17) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots repeatPair mem m ∧
      m (.localSlot 29) = localPointer 30 ∧ m (.localSlot 36) = localView 13 table ∧
      Resumes machine 82 post stop (some 19) m mid := by
  have wire : Wired 82 17 mem [localPointer 13] repeatPair :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,s,rest⟩ := ran.vector_slice (d := 36) (fn := 509) (pc := some 19)
    (xs := table) calls.values (by decide +kernel) (fun _ => rfl) wire
    (by rw [Addr.load,(wire.saved.slot_eq (by decide)).trans data];rfl)
  exact ⟨_,_,s,wire.saved.write (d := 36) (localView 13 table) (by decide),rfl,root_eq ..,rest⟩

theorem RepeatState.product
    (st : RepeatState ra idx seen mem)
    (data : mem (.localSlot 13) = .vector table)
    (sample : mem (.localSlot 14) = sexticCell u₀)
    (view : mem (.localSlot 36) = localView 13 table)
    (calls : RepeatMethods machine rep layer cub)
    (ran : Resumes machine 82 post stop (some 19) mem start) :
    ∃ mid m v, SameSession start mid [] ∧ SavedSlots (29::repeatPair) mem m ∧
      rep.product table (sexticCell u₀) ra.mults = some v ∧ m (.localSlot 34) = sexticCell v ∧
      Resumes machine 82 post stop (some 20) m mid := by
  have first : front 82 19 mem = lastFront 82 19 0 mem := rfl
  have step₀ := front_step (i := 82) (j := 19) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 35) (a := 50941) (b := 22418) (c := 533) (e := 50940) view)
  have eq := first.trans step₀
  let m₀ := replace (replace (replace (replace (replace mem (.localSlot 35) (localView 13 table))
    (.localSlot 37) .vacant) (.localSlot 39) .vacant) (.localSlot 39) (sexticCell u₀))
    (.localSlot 40) .vacant
  have first₀ : front 82 19 mem = lastFront 82 19 5 m₀ := by
    rw [eq];unfold m₀;rw [←overwrite sample];rfl
  have next := front_step (i := 82) (j := 19) (off := 5)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 40) (a := 66896) (b := 20909) (c := 533) (e := 66910)
      (show m₀ (.localSlot 4) = endView ra.counts ra.mults from st.counts))
  have wire : Wired 82 19 mem [localView 13 table,sexticCell u₀,endView ra.counts ra.mults]
      (29::repeatPair) := by
    constructor <;> rw [taken,first₀,next]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,_,live,read,same,rfl,rest⟩ :=
    ran.read (d := 34) (fn := 2545) (pc := some 20) calls.product (by decide +kernel)
      (fun _ => rfl) wire
  have a := local_vector_view ((live.slot_eq (by decide)).trans data)
  have b : borrowSlice (taken 82 19 mem) (endView ra.counts ra.mults) = some ra.mults :=
    vector_view (st.mults.saved live).read
  simp only [RepeatOperations.evaluate,a,b,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨v,result,h⟩ := Option.bind_eq_some_iff.mp read
  cases h
  exact ⟨_,_,_,same,live.write _ (by decide),result,root_eq ..,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
