module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionInstall

@[expose] public section
/-! An accepted wrapper cannot skip the per-gate length check. -/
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
set_option maxRecDepth 135000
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
variable {proj : ProjectionOps}
theorem projection_size_errors (b : Bool) (clean : lib.cleanup = Parents.discard) :
    Rejections lib (stackFrame b) [1,3,7,8,12] := by
  apply rejected_region (cleanup := []) (marks₀ := [7]) clean
    (by cases b <;> decide) (by cases b <;> rfl)
    (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
  intro j active m t trn
  cases List.mem_singleton.mp active
  apply explicit_error trn
  intro _ _ _
  cases slot : m (.localSlot (digitReg b 17)) <;> rw [←overwrite slot] <;> cases b <;> rfl

theorem SharedRows.sequence (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (path : Walk lib i pcs mem after) (active : d ∈ sharedRoots i)
    (sub : keep.all (sharedSlots i).contains = true) (live : d ∈ keep)
    (valid : pcs.all (fun j => (rowPrior i).contains j && plainBlock keep i j) = true)
    (ref : atRow d ℓ mem) :
    RowKept keep ℓ mem after := by
  induction path with
  | nil => exact .refl _ _ _
  | cons first _ ih =>
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨zone,block⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨code,empty⟩ := Bool.and_eq_true_iff.mp block
    have step := row_transition first live ref
      (extra.at_site (List.contains_iff_mem.mp zone) active sub) clean (no_row_loans empty) code
    exact step.trans (ih tail (step.address live ref))

theorem projected_gate_count
    (read : ReadOnlyAt lib (stackFrame b) 9 vecLen)
    (trn : Transition lib (stackFrame b) 9 mem m₁)
    (edge : OnEdge lib (stackFrame b) 11 13 m₁ after)
    (proof : mem (.localSlot (rowSlot (stackFrame b))) = .pointer ptr none)
    (table : OuterRead (gateField ptr) (.vector gateCols) mem)
    (gates : Loop.Word mem (digitReg b 5) k) :
    gateCols.length = k := by
  have wire : Wired (stackFrame b) 9 mem [.pointer (gateField ptr) none] [] := by
    rw [←overwrite proof]
    cases b <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have sig : producer (stackFrame b) 9 = some (digitReg b 14,164) := by cases b <;> rfl
  have size := read.vec_length trn sig wire table.outer table.read
  obtain ⟨_,_,call⟩ := pure_step trn read sig
  have saved := call.kept (keep := [digitReg b 5]) (by cases b <;> rfl) (by cases b <;> decide)
  have num : Loop.Word m₁ (digitReg b 5) k :=
    ⟨(saved.slot_eq List.mem_cons_self).trans gates.1,gates.2⟩
  apply edge.equal_words (slot := digitReg b 13) (by cases b <;> decide)
    (by cases b <;> decide +kernel) _ size.2 num.2
  rw [←size.store,←num.store]
  cases b <;> rfl

theorem StackBase.gate_size (state : StackBase b n k origin)
    (safe : RowStorage lib) (extra : SharedRows lib)
    (read : ReadOnlyAt lib (stackFrame b) 9 vecLen)
    (fields : ProjectedTables api b packet gateCols rawCols)
    (row : RowArgument (stackFrame b) packet (decompositionAddr api b) origin)
    (run : AcceptsFrom lib (stackFrame b) post 0 origin) :
    gateCols.length = k := by
  have rej := projection_size_errors b safe.clean
  obtain ⟨_,path,current⟩ := rej.walk (pcs := [0,2,5]) (dst := 9) run
    (by cases b <;> decide +kernel)
  obtain ⟨_,read₀,test⟩ := rej.edge (k := 11) current (by cases b <;> decide +kernel)
  obtain ⟨_,step,_⟩ := rej.edge (k := 13) test (by cases b <;> decide +kernel)
  obtain ⟨ℓ,_,live,cell,ptr⟩ := row
  have held := safe.sequence (keep := [rowSlot (stackFrame b)]) path (by cases b <;> decide)
    List.mem_cons_self (by cases b <;> decide +kernel) live.proof
  obtain ⟨_,_,_,_,_,helper⟩ := state.helper
  have kept := extra.sequence (keep := [3,digitReg b 5]) safe.clean path
    (by cases b <;> decide) (by cases b <;> decide) List.mem_cons_self
    (by cases b <;> decide +kernel) helper.root
  exact projected_gate_count read read₀.transition step
    ((held.slot_eq List.mem_cons_self).trans ptr) (fields ℓ _ (held.cell.trans cell)).1
    ⟨(kept.slot_eq (by simp)).trans state.gates,state.fit⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
