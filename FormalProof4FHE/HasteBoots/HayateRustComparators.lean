module
public import FormalProof4FHE.HasteBoots.HayateRustJumps

@[expose] public section
/-!
# Equality from the results of identified Rust comparisons
-/
namespace FormalProof4FHE.HasteBoots.HayateRustComparators

open HayateRustMir HayateRustCalls HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustJumps
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type}
inductive Kind
  | version
  | dimension
  | empty
  | digest
  | suite

def kind : Target → Option Kind
  | .foreign "mir::version" => some .version
  | .foreign "mir::dimension" => some .dimension
  | .foreign "mir::empty_trailer" => some .empty
  | .foreign "core::cmp::PartialEq::ne" => some .digest
  | .foreign "core::cmp::impls::impl::ne" => some .suite
  | _ => none

def plain (m : Method) (ref : SiteRef) := !(m.sites ref.letter).equal

def known (m : Method) (ref : SiteRef) :=
  plain m ref || (kind (m.sites ref.letter).target).isSome

def workerOk (m : Method) : Option SiteRef → Bool
  | none => true
  | some ref => plain m ref

def resultOk (m : Method) (ref : SiteRef) : Poll → Bool
  | .expectFalse => known m ref
  | _ => plain m ref

def tested (m : Method) : Instruction → Bool
  | .visit ref => plain m ref
  | .invoke ref _ how worker => resultOk m ref how && workerOk m worker
  | _ => true

def endOk (m : Method) : Terminator → Bool
  | .bool _ _ _ (some ref) => known m ref
  | _ => true

/-- The success polarity and operator come from the release block,
    including the false arm of a check on the trailer length. -/
def valid (m : Method) :=
  m.blocks.all fun b => b.instructions.all (tested m) && endOk m b.endOp

abbrev Operations (α : Type) := Kind → Value α → Value α → Nat → Prop

def Reflects (ops : Operations α) :=
  ∀ k x y, ops k x y 0 → x = y

def produced (ops : Operations α) (m : Method) (ref : SiteRef) (c : Call α) (n : Nat) :=
  ∀ k, kind (m.sites ref.letter).target = some k → ops k (c.arg 0) (c.arg 1) n

/-- Read the comparison result at its Rust destination. The semantics
    covers both outcomes, with no branch success assumed. -/
def observed (ops : Operations α) (m : Method) (ref : SiteRef)
    (ts : Log α S) (n : Nat) :=
  match ts.getLast? with
  | some (.call _ _ v) => produced ops m ref v.call n
  | _ => True

def instruction (ops : Operations α) (m : Method) (ts : Log α S) (r : Register) :
    Instruction → Prop
  | .invoke ref d _ _ => observed ops m ref ts (r d)
  | _ => True

def exit (ops : Operations α) (m : Method) (ts : Log α S) (r : Register) :
    Terminator → Prop
  | .bool d _ _ (some ref) => observed ops m ref ts (r d)
  | _ => True

def Equal (m : Method) (ts : Log α S) :=
  ∀ ref v, Tick.call ref true v ∈ ts → (m.sites ref.letter).equal = true →
    v.call.arg 0 = v.call.arg 1

variable {ops : Operations α} {m : Method} {ts : Log α S} {worker : Option SiteRef}
    {c : Call α} {ref : SiteRef} {r t : Register} {op : Instruction}
    {last : Terminator} {dst : Nat}

theorem checked (exact : Reflects ops) (ok : known m ref = true)
    (out : produced ops m ref c 0) (used : (m.sites ref.letter).equal = true) :
    c.arg 0 = c.arg 1 := by
  obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp
    (show (kind (m.sites ref.letter).target).isSome = true from
      by simpa only [known,plain,used,Bool.not_true,Bool.false_or] using ok)
  exact exact _ _ _ (out _ h)

theorem workers (w : Workers worker ts) (ok : workerOk m worker = true) :
    Equal m ts := by
  intro a x mem used
  cases w with
  | none => cases mem
  | callbacks b xs =>
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    cases eq
    simp [workerOk,plain,used] at ok

theorem assigned (reflect : Reflects ops)
    (step : Step op r ts t) (ok : tested m op = true)
    (actual : instruction ops m ts t op) : Equal m ts := by
  cases step with
  | put | unwrap => intro a x h;cases h
  | visit _ ref x =>
    intro a y mem used
    cases List.mem_singleton.mp mem
    simp [tested,plain,used] at ok
  | invoke _ ref d n how x calls =>
    obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro a y mem used
    rcases List.mem_append.mp mem with left|right
    · exact workers calls rest _ _ left used
    have eq := List.mem_singleton.mp right
    have same := (Tick.call.inj eq)
    obtain ⟨rfl,pass,rfl⟩ := same
    cases how with
    | result | expectTrue => simp [resultOk,plain,used] at ok
    | expectFalse =>
      have zero := beq_iff_eq.mp (Eq.symm pass : (n == 0) = true)
      simp only [instruction,observed,List.getLast?_concat,HayateRustMir.set,ite_true,zero]
        at actual
      exact checked reflect ok actual used

theorem jumped (reflect : Reflects ops)
    (step : Jump m.checked r last ts dst) (ok : endOk m last = true)
    (actual : exit ops m ts r last) : Equal m ts := by
  intro a y mem used
  cases step <;> try cases mem
  case no d u v e x zero =>
    cases e with
    | none => cases mem
    | some ref =>
      have eq := List.mem_singleton.mp mem
      cases eq
      simp only [exit,markers,observed,List.getLast?_singleton,zero] at actual
      exact checked reflect ok actual used
end
end FormalProof4FHE.HasteBoots.HayateRustComparators
