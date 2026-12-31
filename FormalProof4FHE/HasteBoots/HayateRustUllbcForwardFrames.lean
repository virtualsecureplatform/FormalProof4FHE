module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardTransfer

@[expose] public section
/-!
# Preserve the caller and input slots through the two routing branches
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardFrames

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuards (keeps)
open HayateRustUllbcSeparate (preserved)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcDigestReturns (ready preserves unchanged at_method)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcDriver (Handler Receipt call block Next)
open HayateRustUllbcExit (checked Dispose leave)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll)
open HayateRustUllbcForwardSites
open HayateRustUllbcForwardTransfer (checked_sites)
open HayateRustUllbcHeap (Address Root)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcRelocate (push address value)
open HayateRustUllbcStore (replace)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcExit (branch)
open HayateRustUllbcBranchReads (Agrees read_slot)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcCall (Service Request prepare)
open HayateRustUllbcSchedule (clear)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u g z : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {h : Handler S} {ref job : SiteRef} {ph : Phase}
    {how : Poll} {op : Instruction} {name : String}
variable {base init cur : Heap} {xs : List Datum} {p q : Address} {mode size idx len : Nat}
    {v : Datum} {lib : Service} {seg : Segment} {req : Request} {writes : List Write}
def raw (i j : Nat) := (source i j).getD ⟨j,[],.ret⟩

def gate (i : Nat) (bb : BasicBlock) :=
  (i == tableBlock.id && (bb.number == 0 || bb.number == 2)) ||
    ((i == plainContext.id && (bb.number == 0 || bb.number == 2)) ||
      (i == liftContext.id && bb.number == 0))

def plain : End → Bool
  | .bool .. | .check .. | .switchInt .. => false
  | _ => true

def beforeCall (i : Nat) (b : BasicBlock) :=
  gate i b || (sends i b (instructions i b).length && plain b.exit)

theorem gates : family.all (fun i => (sourceBody i).blocks.all (beforeCall i)) = true := by
  decide +kernel

/-- The non-forwarding prefix branches on the table dimensions or
    prepares the context tuple with a borrowed label and decimal field. -/
def Prefix (i : Nat) (bb : BasicBlock) :=
  (i = tableBlock.id ∧ (bb = raw i 0 ∨ bb = raw i 2)) ∨
  (i = plainContext.id ∧ (bb = raw i 0 ∨ bb = raw i 2)) ∨
  (i = liftContext.id ∧ bb = raw i 0)

theorem branches (sel : Selected i) (hit : source i bb.number = some bb) :
    Prefix i bb ∨
    (sends i bb (instructions i bb).length = true ∧ plain bb.exit = true) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp gates i sel) bb (source_mem hit)
  simp only [beforeCall,gate,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  refine ok.imp_left ?_
  have same {n : Nat} (eq : bb.number = n) : bb = raw i n := by
    rw [eq] at hit
    rw [raw,hit]
    rfl
  rintro (⟨h,eq⟩|⟨h,eq⟩|⟨h,eq⟩)
  · exact .inl ⟨h,eq.imp same same⟩
  · exact .inr (.inl ⟨h,eq.imp same same⟩)
  exact .inr (.inr ⟨h,same eq⟩)

/-- All calls are made while the five original input slots and the
    older frames are still available. -/
structure Held (base mem : Heap) (i : Nat) (xs : List Datum) : Prop where
  image : Mirror base mem
  one : mem (.localSlot 1) = enter i base xs (.localSlot 1)
  two : mem (.localSlot 2) = enter i base xs (.localSlot 2)
  three : mem (.localSlot 3) = enter i base xs (.localSlot 3)
  four : mem (.localSlot 4) = enter i base xs (.localSlot 4)
  five : mem (.localSlot 5) = enter i base xs (.localSlot 5)
  direct : i ≠ tableBlock.id → mem = enter i base xs

theorem initial (i : Nat) (base : Heap) (xs : List Datum) :
    Held base (enter i base xs) i xs := ⟨mirror _ _ _,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

def args (mode : Nat) (p : Address) (idx size : Nat) (q : Address) (len : Nat) :=
  [Datum.bits mode,.pointer p none,.bits idx,.bits size,.pointer q (some len)]

def Layout (i : Nat) (xs : List Datum) :=
  i = tableBlock.id → ∃ mode p idx size q len, xs = args mode p idx size q len
theorem pop_flag (moved : HayateRustUllbcExit.readBits cur (.move (.slot d 2098)) =
    some (n,out)) : out = replace cur (.localSlot d) .vacant := by
  obtain ⟨v,got,_,take⟩ := HayateRustUllbcExit.bits moved
  rw [HayateRustUllbcMove.take,got] at take
  exact (Prod.mk.inj (Option.some.inj take)).2.symm

theorem zero (held : Held base mem tableBlock.id (args mode p idx size q len))
    (ran : block h cleanup tableBlock.id (raw tableBlock.id 0) mem s = some r) :
    Held base r.heap tableBlock.id (args mode p idx size q len) := by
  have a : mem (.localSlot 1) = .bits mode := held.one
  rw [← overwrite a] at ran
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw tableBlock.id 0).exit = .bool (.move (.slot 6 2098)) 1 2 := rfl
  rw [term] at go
  have eq := (branch go).elim (fun h => pop_flag h.1) (fun h => pop_flag h.1)
  rw [eq]
  refine ⟨?_,rfl,held.two,held.three,held.four,held.five,fun h => (h rfl).elim⟩
  intro root
  refine Eq.trans ?_ (held.image root)
  cases root <;> rfl
theorem two (held : Held base mem tableBlock.id (args mode p idx size q len))
    (ran : block h cleanup tableBlock.id (raw tableBlock.id 2) mem s = some r) :
    Held base r.heap tableBlock.id (args mode p idx size q len) := by
  have a : mem (.localSlot 4) = .bits size := held.four
  rw [← overwrite a] at ran
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw tableBlock.id 2).exit = .bool (.move (.slot 10 2098)) 5 6 := rfl
  rw [term] at go
  have eq := (branch go).elim (fun h => pop_flag h.1) (fun h => pop_flag h.1)
  rw [eq]
  refine ⟨?_,held.one,held.two,held.three,rfl,held.five,fun h => (h rfl).elim⟩
  intro root
  refine Eq.trans ?_ (held.image root)
  cases root <;> rfl

theorem next (ordinary : i ≠ plainContext.id ∧ i ≠ liftContext.id)
    (sel : Selected i) (hit : source i bb.number = some bb)
    (held : Held base mem i xs) (layout : Layout i xs)
    (ran : block h cleanup i bb mem s = some r)
    (later : sends i bb (instructions i bb).length = false) : Held base r.heap i xs := by
  rcases branches sel hit with (⟨rfl,b⟩|⟨e,_⟩|⟨e,_⟩)|⟨off,_⟩
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := layout rfl
    rcases b with rfl|rfl
    · exact zero held ran
    exact two held ran
  · exact (ordinary.1 e).elim
  · exact (ordinary.2 e).elim
  rw [off] at later
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardFrames
