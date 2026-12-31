module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterReplay
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardRoute
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStatic

@[expose] public section
/-!
# Track the WHIR context builders from the schedule to the decimal field
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcContextFrame

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcForwardFrames (Held)
open HayateRustUllbcForwardArguments (AtCall)

def Globals (base : Heap) :=
  base (.global 4) = .bits 18446744069414584321 ∧ base (.global 5) = .bits 6

theorem statics {callback : Nat}
    (h : ∀ k, base (.global k) = HayateRustUllbcStatic.image callback k) :
    Globals base := ⟨h 4,h 5⟩

theorem inherited (vis : Visible base mem) (g : Globals base) : Globals mem := by
  obtain ⟨p,d⟩ := g
  have a := vis (.global 4) (by rw [p]; intro eq; contradiction)
  have b := vis (.global 5) (by rw [d]; intro eq; contradiction)
  rw [p] at a
  rw [d] at b
  exact ⟨a,b⟩

def ordinary := Datum.array (encode (utf8 "HasteBoots WHIR parameters v1"))
def lifted := Datum.array (encode (utf8 "HasteBoots LiftWHIR params v1"))
def modulus := stringValue (toString (18446744069414584321 : Nat))

theorem modulus_value : modulus = stringValue "18446744069414584321" := by
  unfold modulus
  congr 1
  rw [Nat.toString_eq_repr,Nat.repr_eq_ofList_toDigits]
  iterate 19 rw [Nat.toDigits_eq_ite (b := 10) (by decide), ite_eq_right (by decide)]
  rw [Nat.toDigits_eq_ite (b := 10) (by decide), ite_eq_left (by decide)]
  trans String.ofList
    ['1','8','4','4','6','7','4','4','0','6','9','4','1','4','5','8','4','3','2','1']
  · apply congrArg String.ofList
    simp
  decide +kernel

inductive Work (i : Nat) (base : Heap) (a : Address) : Option Nat → Heap → Prop
  | start {mem : Heap} (h : Start base a mem) : Work i base a (some 0) mem
  | slice {mem : Heap} (plain : i = plainContext.id) (h : Start base a mem)
      (label : mem (.localSlot 12) = ordinary) (ptr₀ : mem (.localSlot 5) = view 12 29) :
      Work i base a (some 2) mem
  | text {mem : Heap} (plain : i = plainContext.id) (h : Start base a mem)
      (label : mem (.localSlot 12) = ordinary) (ptr₀ : mem (.localSlot 5) = view 12 29)
      (decimal : mem (.localSlot 8) = modulus) : Work i base a (some 4) mem
  | raised {mem : Heap} (lift : i = liftContext.id) (h : Start base a mem)
      (decimal : mem (.localSlot 5) = modulus) : Work i base a (some 2) mem

def Carry (base mem : Heap) (i : Nat) (vals : List Datum) (pc : Option Nat) :=
  if i = plainContext.id ∨ i = liftContext.id then
    ∀ a, vals = [.pointer a none] → Work i base a pc mem
  else Held base mem i vals

theorem initial : Carry base (enter i base vs) i vs (some 0) := by
  rw [Carry]
  split
  · rename_i here
    rintro a rfl
    refine .start ⟨visible (mirror i base _),?_⟩
    have arity : [Datum.pointer a none].length = (sourceBody i).arity := by
      rcases here with rfl|rfl <;> rfl
    exact HayateRustUllbcMirror.argument (k := 0) (v := .pointer a none) arity rfl
  exact HayateRustUllbcForwardFrames.initial _ _ _

def afterMoves (i j : Nat) (mem : Heap) := ((moves i j mem).map Prod.snd).getD mem

theorem array (h : Start base a mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth plainContext.id 0 mem s r) :
    Work plainContext.id base a r.pc r.heap ∧ r.pc = some 2 := by
  let m := afterMoves plainContext.id 0 mem
  have moved : moves plainContext.id 0 mem =
      some (request plainContext.id 0 [ptr 12],m) := rfl
  have ok : response codec p read s plainContext.id 0 m [ptr 12] =
      some (⟨view 12 29,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  rw [heap,pos]
  refine ⟨.slice rfl ⟨h.vis.change ?_,h.one⟩ rfl rfl,rfl⟩
  intro q
  cases q <;> rfl


theorem plain_decimal (g : Globals base) (h : Start base a mem)
    (label : mem (.localSlot 12) = ordinary) (slice : mem (.localSlot 5) = view 12 29)
    (ran : Ran codec full eval p orders read env cleanup fuel depth plainContext.id 2 mem s r) :
    Work plainContext.id base a r.pc r.heap ∧ r.pc = some 4 := by
  let m := afterMoves plainContext.id 2
    (replace mem (.global 4) (.bits 18446744069414584321))
  have moved : moves plainContext.id 2 mem =
      some (request plainContext.id 2 [ptr 10],m) := by
    conv => lhs; rw [← overwrite (inherited h.vis g).1]
    rfl
  have ok : response codec p read s plainContext.id 2 m [ptr 10] =
      some (⟨modulus,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  rw [heap,pos]
  refine ⟨.text rfl ⟨h.vis.change ?_,h.one⟩ label slice rfl,rfl⟩
  intro q
  trans replace mem (.global 4) (.bits 18446744069414584321) (push q)
  · cases q <;> rfl
  rw [overwrite (inherited h.vis g).1]

theorem lift_decimal (g : Globals base) (h : Start base a mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth liftContext.id 0 mem s r) :
    Work liftContext.id base a r.pc r.heap ∧ r.pc = some 2 := by
  let m := afterMoves liftContext.id 0
    (replace mem (.global 4) (.bits 18446744069414584321))
  have moved : moves liftContext.id 0 mem =
      some (request liftContext.id 0 [ptr 7],m) := by
    conv => lhs; rw [← overwrite (inherited h.vis g).1]
    rfl
  have ok : response codec p read s liftContext.id 0 m [ptr 7] =
      some (⟨modulus,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  rw [heap,pos]
  refine ⟨.raised rfl ⟨h.vis.change ?_,h.one⟩ rfl,rfl⟩
  intro q
  trans replace mem (.global 4) (.bits 18446744069414584321) (push q)
  · cases q <;> rfl
  rw [overwrite (inherited h.vis g).1]

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcContextFrame
