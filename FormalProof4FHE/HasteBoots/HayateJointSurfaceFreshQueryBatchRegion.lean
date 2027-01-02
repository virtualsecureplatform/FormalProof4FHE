module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchCallback

@[expose] public section
/-! Preserve the shared inputs at every matrix and extraction visitor iteration. -/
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
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
structure VisitorInvariant (g : Visitor) (pin : Nat) (P : Heap → Prop) : Prop where
  vector : g ≠ .rotation
  kept : ∀ {m m'}, P m → SavedSlots [2,3] m m' → P m'
  write : ∀ {m}, P m → ∀ r, P (replace m (.allocation (Visitor.keyCell pin)) r)

variable {g : Visitor} {P : Heap → Prop}

theorem VisitorInvariant.next (inv : VisitorInvariant g pin P) (data : P p.mem)
    (safe : Storage lib) (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (more : p.next ≠ none)
    (ready : p.number = 4 → g.Loaded total (Visitor.keyCell pin) [] p.mem) :
    P p.after := by
  by_cases site : p.number = 4
  · obtain ⟨ev,hit,_⟩ := Visitor.reported (g := g) valid site ()
    obtain ⟨_,held,_,r,out⟩ := visitor_callback inv.vector safe valid site hit (ready site)
    exact inv.kept (inv.write (inv.kept data (held.thin (by decide))) r) (out.thin (by decide))
  have checked : (methods g.method).blocks.all (fun b =>
      [4,5,13,19].contains b.number || plainBlock [2,3] g.method b.number) = true := by
    have vector := inv.vector
    cases g <;> first | contradiction | decide +kernel
  have keep := List.all_eq_true.mp checked p.code (List.mem_of_find?_eq_some valid.project)
  have num₀ := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [←num₀,Bool.or_eq_true] at keep
  rcases keep with last | keep
  · have edge := Visitor.edge (g := g) valid (fun h => (more h).elim)
    simp [site] at last
    rcases last with h|h|h <;> rw [h] at edge <;> simp [Visitor.edges,more] at edge
  have vector := inv.vector
  have code : reservedIn g.method [2,3] = true := by cases g <;> first | contradiction | rfl
  have held := safe.step (j := p.number) code ⟨p,_,_,valid,rfl,rfl,rfl⟩ keep
  rw [show inKey g.method = false by cases g <;> first | contradiction | rfl] at held
  exact inv.kept data held.kept

theorem VisitorInvariant.through (inv : VisitorInvariant g pin P) (safe : Storage lib)
    (run : Execution (handler lib fuel depth) lib.cleanup g.method post y pc mem x ps)
    (init : P mem)
    (loaded : ∀ e ∈ ps, e.number = 4 → g.Loaded total (Visitor.keyCell pin) [] e.mem) :
    ∀ p ∈ ps, P p.mem := by
  induction run with
  | done => simp
  | @cons p ps valid rest ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | q
    · exact init
    have more : p.next ≠ none := by
      intro eq
      rw [eq] at rest
      cases rest
      cases q
    exact ih (inv.next init safe valid more (loaded p List.mem_cons_self))
      (fun r mem => loaded r (List.mem_cons_of_mem _ mem)) e q

theorem VisitorInvariant.inputs (inv : VisitorInvariant g pin P) (safe : Storage lib)
    (run : Execution (handler lib fuel depth) lib.cleanup g.method post y (some 0) mem x ps)
    (init : P mem)
    (loaded : g.Loaded total (Visitor.keyCell pin) [] mem)
    (success : MachineCode.passed g.method post) :
    ∀ p ∈ ps, P p.mem := by
  apply inv.through (total := total) safe run init
  intro p member site
  have turn : p ∈ Visitor.turns ps := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr site⟩
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp turn
  exact ((Visitor.count_turns (g := g) safe run success loaded).2 _ _ hit).ready


theorem queryInvariant (pin : Nat) (ptr : Addr) (num width : Nat) :
    VisitorInvariant .known pin (fun m => VisitorInput pin m ptr num width) :=
  ⟨by intro h; contradiction,fun h live => h.kept live,fun h r => h.write r⟩

theorem VisitorInput.next (data : VisitorInput pin p.mem ptr num width)
    (safe : Storage lib) (valid : p.Valid (handler lib fuel depth) lib.cleanup 64)
    (more : p.next ≠ none)
    (ready : p.number = 4 → Visitor.known.Loaded total (Visitor.keyCell pin) [] p.mem) :
    VisitorInput pin p.after ptr num width :=
  (queryInvariant pin ptr num width).next (total := total) data safe valid more ready

theorem VisitorInput.through (safe : Storage lib)
    (run : Execution (handler lib fuel depth) lib.cleanup 64 post y pc mem x ps)
    (init : VisitorInput pin mem ptr num width)
    (loaded : ∀ e ∈ ps, e.number = 4 → Visitor.known.Loaded total (Visitor.keyCell pin) [] e.mem) :
    ∀ p ∈ ps, VisitorInput pin p.mem ptr num width :=
  (queryInvariant pin ptr num width).through (total := total) safe run init loaded

theorem visitor_inputs (safe : Storage lib)
    (run : Execution (handler lib fuel depth) lib.cleanup 64 post y (some 0) mem x ps)
    (init : VisitorInput pin mem ptr num width)
    (loaded : Visitor.known.Loaded total (Visitor.keyCell pin) [] mem)
    (success : MachineCode.passed 64 post) :
    ∀ p ∈ ps, VisitorInput pin p.mem ptr num width :=
  (queryInvariant pin ptr num width).inputs safe run init loaded success
end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
