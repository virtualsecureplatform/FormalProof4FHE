module
public import FormalProof4FHE.HasteBoots.HayateRustMachinePath
public import FormalProof4FHE.HasteBoots.HayateRustDirect
public import FormalProof4FHE.HasteBoots.HayateRustOpening

@[expose] public section
/-!
# Reading the Boolean result selected by each successful Rust call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBoolean

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
open HayateRustControlValues
open HayateRustRegisterView
open HayateRustProjectTags
open HayateRustOutcomes HayateRustJumps
open HayateRustInstructions
open HayateRustMachinePath
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {bank : Bank α} {slot : Option Nat} {returned : Value α} {w : Option Term}
    {op : Instruction} {bits' : Nat}
variable {r t : Register} {bb : Block} {dest : Destinations}
    {xs ys : Log α S} {ops : List Instruction}
variable {code : MethodCode} {k : Certificate} {tag : Option Producer}
    {old : Option Fact} {d i : Nat}
variable {shape : Views} {rhs : Rhs} {n₀ : Nat}
variable {how : Poll} {failed : Bool} {worker : Option SiteRef} {v : Span α S}
variable {cmp : HayateRustComparators.Operations α}
def predicates : List String :=
  [HayateRustDirect.groupCheck,HayateRustChecks.borrowCount,
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::correct_totals",
   "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::terminal",
   "sumcheck::packed::proof_dimensions","algebra::goldilocks::impl::eq",
   "pcs::utils::merkle_tree::impl::check_multi","pcs::whir::whir_final_cosets",
   "pcs::whir::whir_lift_total","pcs::whir::whir_plain_total",
   "snarks::packed_pbs::canonical::classical::public_key::pq128_gate_count"]

def required (n : String) : Option Bool :=
  if n = HayateRustOpening.compare then some false
  else if n ∈ predicates then some true
  else none

def expected (fn : Target) := required (fn.method HayateRustSource.library)

def Reports (fn : Target) (a : Call α) :=
  ∀ b, expected fn = some b → a.out.tag = b.toNat

def Taken (m : Method) (ts : Log α S) :=
  ∀ ref v, Tick.call ref true v ∈ ts → Reports (m.sites ref.letter).target v.call
def right (b : Bool) (tag : Option Producer) : Poll → Bool
  | .result => false
  | .expectTrue => b
  | .expectFalse => !b && match tag with
    | some .boolean => false
    | _ => true

def rule (m : Method) (ref : SiteRef) (tag : Option Producer) (how : Poll) : Bool :=
  match expected (m.sites ref.letter).target with
  | none => true
  | some b => right b tag how

def irrelevant (m : Method) : Option SiteRef → Bool
  | none => true
  | some ref => (expected (m.sites ref.letter).target).isNone

def oneCall (m : Method) (tag : Option Producer) : Instruction → Bool
  | .visit ref => irrelevant m (some ref)
  | .invoke ref _ how worker => irrelevant m worker && rule m ref tag how
  | _ => true

def inspect (m : Method) (ops : MethodCode) (block : Nat) : Nat → List Instruction → Bool
  | _, [] => true
  | n, op :: tail => oneCall m (ops.write block n) op && inspect m ops block (n+1) tail

def ending (m : Method) : Terminator → Bool
  | .bool _ _ _ ref => irrelevant m ref
  | _ => true

def validCalls (m : Method) (ops : MethodCode) : Bool :=
  m.blocks.all fun b => inspect m ops b.number 0 b.instructions && ending m b.endOp

theorem read_true {n : Nat} (h : Poll.accept .expectTrue ((n == 1).toNat) = true) :
    n = 1 := by
  by_cases h' : n = 1
  · exact h'
  simp [Poll.accept,h'] at h

theorem read_false {v : Value α} (h : Poll.accept .expectFalse (negative v) = true) :
    v = .flag false := by
  cases v <;> try contradiction
  rename_i b
  cases b
  · rfl
  · contradiction

theorem received {b : Bool} (tested : right b tag how = true)
    (taken : how.accept (outcome model a bank w tag failed c how) = true) :
    c.out.tag = b.toNat := by
  cases how with
  | result => cases tested
  | expectTrue =>
    have eq : b = true := tested
    rw [eq]
    exact read_true taken
  | expectFalse =>
    obtain ⟨no,sep⟩ := Bool.and_eq_true_iff.mp tested
    have nb := Bool.not_eq_true' _ |>.mp no
    have ok : c.out = .flag false := by
      cases tag with
      | none => exact read_false taken
      | some v =>
        cases v <;> first | exact read_false taken | cases sep
    rw [nb,ok]
    rfl
theorem reports_of_none {m : Method} {ref : SiteRef} {c : Call α}
    (h : irrelevant m (some ref) = true) : Reports (m.sites ref.letter).target c := by
  intro b he
  simp [irrelevant,he] at h

theorem accepted (run : Advance shape model a bank w tag r op ts t)
    (checked : oneCall m tag op = true) : Taken m ts := by
  intro s v mem
  cases run with
  | put | unwrap => cases mem
  | visit ref e =>
    cases List.mem_singleton.mp mem
    exact reports_of_none checked
  | invoke ref d failed how e workers =>
    obtain ⟨wk,ok⟩ := Bool.and_eq_true_iff.mp checked
    rcases List.mem_append.mp mem with left|right
    · cases workers with
      | none => cases left
      | callbacks worker items =>
        obtain ⟨_,_,eq⟩ := List.mem_map.mp left
        cases eq
        exact reports_of_none wk
    obtain ⟨rfl,taken,rfl⟩ := Tick.call.inj (List.mem_singleton.mp right)
    intro b hb
    rw [rule,hb] at ok
    exact received ok taken.symm

theorem jumps {endOp : Terminator} (h : Jump m.checked r endOp ts dst)
    (checked : ending m endOp = true) : Taken m ts := by
  intro ref v mem
  cases h <;> try cases mem
  case no d a b marker item _ =>
    cases marker with
    | none => cases mem
    | some ref =>
      cases List.mem_singleton.mp mem
      exact reports_of_none checked

variable {other : Invoke α S} {finalBank : Bank α}

theorem transfer (h : Calls general p m model a invoke bank x ts y)
    (ok : Taken m ts)
    (forward : ∀ {fn c x y}, Reports fn c → invoke fn c x y → other fn c x y) :
    Calls general p m model a other bank x ts y := by
  induction h with
  | done => exact .done _
  | passed args child _ ih =>
    exact .passed args (forward (ok _ _ List.mem_cons_self) child)
      (ih fun ref z mem => ok ref z (List.mem_cons_of_mem _ mem))
  | failed ref c _ ih =>
    exact .failed ref c (ih fun ref z mem => ok ref z (List.mem_cons_of_mem _ mem))

theorem block
    (h : BlockRun general cmp shape code p m model a invoke bb n ops r bank returned x ts t finalBank y)
    (forward : ∀ {fn c x y}, Reports fn c → invoke fn c x y → other fn c x y)
    (ok : inspect m code bb.number n ops = true) :
    BlockRun general cmp shape code p m model a other bb n ops r bank returned x ts t finalBank y := by
  induction h with
  | nil => exact .nil _ _ _ _ _
  | more run operation now rest ih =>
    obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .more run operation (transfer now (accepted run test) forward) (ih tail)

theorem path
    (h : Path general cmp shape code p m model a invoke pc r bank x ts y)
    (forward : ∀ {fn c x y}, Reports fn c → invoke fn c x y → other fn c x y)
    (ok : validCalls m code = true) :
    Path general cmp shape code p m model a other pc r bank x ts y := by
  induction h with
  | done => exact .done _ _ _
  | enter atBlock run term operation edge next ih =>
    obtain ⟨body,finish⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ atBlock)
    exact .enter atBlock (block run forward body) term operation
      (transfer edge (jumps term finish) forward) ih
end
end FormalProof4FHE.HasteBoots.HayateRustBoolean
