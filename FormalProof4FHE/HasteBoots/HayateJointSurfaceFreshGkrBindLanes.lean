module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrBindHelper

@[expose] public section
/-! The alternate binding branch would require a width-eight helper to equal the degree six. -/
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

theorem global_value (eq : mem (.global idx) = v) :
    replace mem (.global idx) v = mem := by
  funext d
  by_cases h : d = .global idx
  · subst d
    exact (root_eq ..).trans eq.symm
  exact away h

theorem SixthDegree.fallback (degree : SixthDegree mem)
    (width₀ : mem (.localSlot 70) = .bits 8)
    (edge : OnEdge lib (bindFor ver) 77 dst mem after) : dst = 79 := by
  have eq : mem (.global 5) = .bits 6 := by
    cases tag : mem (.global 5) with
    | bits k => rw [degree k (by rw [tag]; rfl)]
    | _ =>
      exfalso
      apply context_extract_failure edge.transition
      rw [←overwrite width₀,←global_value tag]
      cases ver <;> rfl
  apply edge_fixed_next edge
  intro _ _ _
  rw [←overwrite width₀,←global_value eq]
  cases ver <;> exact ⟨_,rfl⟩

theorem BindGeometry.no_fallback (calls : BindGeometry lib ver)
    (view : HelperAt ver 3 n ℓ ptr mem)
    (degree : SixthDegree mem) (run : AcceptsFrom lib (bindFor ver) post 74 mem) : False := by
  have rej := bind_errors ver calls.clean
  obtain ⟨m₁,e₁,r₁⟩ := rej.edge (k := 77) run (by cases ver <;> decide +kernel)
  obtain ⟨m₂,e₂,_⟩ := rej.edge (k := 80) r₁ (by cases ver <;> decide +kernel)
  obtain ⟨held,lanes⟩ := calls.read_fallback view e₁.transition
  have eq := (degree.saved held).fallback lanes e₂
  contradiction

theorem BindState.read_width (st : BindState ver n ℓ ptr n width mem)
    (calls : BindGeometry lib ver) (degree : SixthDegree mem)
    (run : AcceptsFrom lib (bindFor ver) post 71 mem) :
    ∃ t, BindState ver n ℓ ptr n 8 t ∧ AcceptsFrom lib (bindFor ver) post 75 t := by
  have rej := bind_errors ver calls.clean
  obtain ⟨m₁,e₁,r₁⟩ := rej.edge (k := 73) run (by cases ver <;> decide +kernel)
  obtain ⟨k,branch,m₂,e₂,r₂⟩ := rej.next (pcs := [74,75]) r₁ (by cases ver <;> decide +kernel)
  obtain ⟨save,lanes⟩ := calls.read_lanes st.helper e₁.transition
  have ready := st.held (row_kept save)
  have held := quiet_saved (keep := bindKeep) e₂.transition calls.clean
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  have out := ready.held (row_kept held)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at branch
  rcases branch with rfl | rfl
  · exact (calls.no_fallback out.helper ((degree.saved save).saved held) r₂).elim
  have test : signal (bindFor ver) 73 65 m₁ = some (unequal 8 width) := by
    rw [←overwrite lanes,←overwrite ready.lanes.1]
    cases ver <;> rfl
  have same := e₂.equal_words rej.top (by cases ver <;> decide +kernel)
    test (by decide) ready.lanes.2
  subst width
  exact ⟨_,out,r₂⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
