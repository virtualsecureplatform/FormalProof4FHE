module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraPaths

@[expose] public section
/-! Exclude every masked event from the actual caller path after an unmasked seed. -/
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
theorem Occurs.from_unique {before : List Nat}
    (later : Occurs ps dst p') (earlier : Occurs ps src p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps)
    (cert : uniqueFrom i back = true) (top : i < count)
    (unique : onceAt i src before = true)
    (chain : Parents.segment back pcs.reverse dst j = true) (nz : j ≠ 0)
    (pos : back j = some src) :
    Walk lib i pcs p.after p'.mem := by
  obtain ⟨q,hit,steps⟩ := later.segment run cert top chain
  obtain ⟨e,one,same,_⟩ := hit.previous run cert top nz pos
  cases unique_occurrence unique top run earlier one
  rw [same]
  exact steps

theorem no_mask_reach
    (run : Execution (handler lib fuel depth) lib.cleanup (algebraFor ver)
      post y (some 0) origin x ps)
    (seed : Occurs ps 104 p) (plain : p.after (.localSlot 7) = noMasks)
    (bad : Occurs ps 109 p') : False := by
  have cert := (algebra_edges ver).1
  have top := algebra_bound ver
  obtain ⟨q,hit,edge⟩ := bad.previous_edge (j := 107) run cert top (by decide) rfl
  obtain ⟨e,earlier,heap,_⟩ := hit.previous (j := 104) run cert top (by decide) rfl
  cases unique_occurrence (algebra_edges ver).2.2.1 top run seed earlier
  have eq := algebra_unmasked edge (by rw [←heap]; exact plain)
  contradiction

theorem line_occurs
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (seen : line ∈ HayateRustMir.events (journal i (markAt pick i a) ps))
    (eq : line.letter = l) (loc : Located i l j) : ∃ p, Occurs ps j p := by
  have top := visit.2.1.top
  obtain ⟨p,member,ref,hit,letter,_⟩ := raw_source top visit.2.2.2 seen
  obtain ⟨_,_,whereAt⟩ := List.mem_iff_append.mp member
  have valid := (Loop.at_tail visit.2.2.2 whereAt).1
  rw [←eq,letter] at loc
  exact ⟨p,member,located_note valid top loc hit⟩

theorem algebra_plain
    (visit : VisitedFrame machine point input₀ fuel depth (algebraFor ver)
      start mem xs post ans stop a path)
    (seed : Occurs path 104 seedHit) (plain : seedHit.after (.localSlot 7) = noMasks) :
    PlainAlgebra (frameEvents point (algebraFor ver) a path) := by
  have run := visit.2.2.2
  have cert := (algebra_edges ver).1
  have top := algebra_bound ver
  intro q seen masked
  simp only [List.mem_cons,List.not_mem_nil,or_false] at masked
  rcases masked with h | h | h
  · obtain ⟨p,hit⟩ := line_occurs (j := 130) visit seen h (by cases ver <;> rfl)
    obtain ⟨_,reach,_⟩ := hit.segment (src := 109) (pcs := [109,113,116,120,123,126])
      run cert top (by decide)
    exact no_mask_reach run seed plain reach
  · obtain ⟨p,hit⟩ := line_occurs (j := 135) visit seen h (by cases ver <;> rfl)
    obtain ⟨_,reach,_⟩ := hit.segment (src := 109) (pcs := [109,113,116,120,123,126,130])
      run cert top (by decide)
    exact no_mask_reach run seed plain reach
  · obtain ⟨p,hit⟩ := line_occurs (j := 143) visit seen h (by cases ver <;> rfl)
    obtain ⟨_,reach,_⟩ := hit.segment (src := 109) (pcs := [109,113,116,120,123,126,130,135,139])
      run cert top (by decide)
    exact no_mask_reach run seed plain reach

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
