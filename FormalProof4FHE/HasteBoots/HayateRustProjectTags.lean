module
public import FormalProof4FHE.HasteBoots.HayateRustRegisterView
public import FormalProof4FHE.HasteBoots.HayateRustControlValues

@[expose] public section
/-!
# Control updates on a single bank of Rust locals
-/
namespace FormalProof4FHE.HasteBoots.HayateRustProjectTags

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
open HayateRustControlValues
open HayateRustRegisterView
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
/-- Compute the unprojected register component. Only an untracked
    assignment can use the arbitrary word n. -/
def integer (model : Model α) (a : Call α) (bank : Bank α) (r : Register)
    (tag : Option Producer) (n : Nat) : Rhs → Nat
  | .tag k => k
  | .read i => r i
  | .any =>
    match tag with
    | some (.compare v k) => (HayateRustControlValues.read model a bank v == k).toNat
    | _ => n

def stored (model : Model α) (a : Call α) (w : Option Term) (bank : Bank α)
    (returned : Value α) : Cell α :=
  (w.bind (calculate model a bank returned)).getD .hole

def word (model : Model α) (a : Call α) (bank : Bank α) (r : Register)
    (d : Nat) (tag : Option Producer) (n : Nat) (rhs : Rhs)
    (w : Option Term) (returned : Value α) (shape : Views) : Nat :=
  (shape d).project (stored model a w bank returned)
    (integer model a bank (HayateRustRegisterView.registers shape bank r) tag n rhs)

theorem assigned (out : output op = some d) :
    HayateRustRegisterView.registers shape (assign model a op w bank returned) (HayateRustMir.set r d n) =
      HayateRustMir.set (HayateRustRegisterView.registers shape bank r) d
        ((shape d).project (stored model a w bank returned) n) := by
  funext i
  by_cases eq : i = d
  · subst i
    simp only [HayateRustRegisterView.registers,assign,out,HayateRustMir.set,ite_true,stored]
  · simp only [HayateRustRegisterView.registers,assign,out,HayateRustMir.set,ite_eq_right eq]

theorem copy (same : alias i w = true) :
    stored model a w bank returned = (bank i).getD .hole := by
  unfold alias at same
  split at same
  all_goals try contradiction
  all_goals
    obtain rfl := beq_iff_eq.mp same
    simp only [stored,Option.bind_some,calculate,dependencies,List.mem_singleton,forall_eq,
      compute,Cell.unary]
    cases bank i <;> simp

theorem viewed {v : View} {dest : Cell α} {src : Producer}
    (ok : produces v (some src) = true) :
    produced model a bank (v.project dest n) dest src := by
  cases src <;> try cases ok
  all_goals
    obtain rfl := of_decide_eq_true ok
    rfl

theorem preserves (ok : localOk shape d w tag rhs = true) :
    rhs.allows (HayateRustRegisterView.registers shape bank r) (word model a bank r d tag n rhs w returned shape) := by
  cases rhs with
  | any => trivial
  | tag v =>
    have same : shape d = .separate := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    rw [word,same]
    rfl
  | read i =>
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with sep|both
    · rw [word,of_decide_eq_true sep]
      rfl
    obtain ⟨eq,ident⟩ := Bool.and_eq_true_iff.mp both
    rw [word,of_decide_eq_true eq,copy ident,integer,Rhs.allows]
    unfold HayateRustRegisterView.registers
    cases shape i <;> rfl
theorem produced_word {src : Producer} (ok : localOk shape d w (some src) rhs = true) :
    produced model a bank (word model a bank r d (some src) n rhs w returned shape)
      (stored model a w bank returned) src := by
  cases rhs with
  | any =>
    cases src
    case compare v k =>
      have sep : shape d = .separate := of_decide_eq_true ok
      rw [word,sep]
      rfl
    all_goals exact viewed ok
  | tag => cases (Bool.and_eq_true_iff.mp ok).2
  | read i => exact viewed (Bool.and_eq_true_iff.mp ok).1

def nextTag (model : Model α) (a : Call α) (bank : Bank α) (r : Register)
    (shape : Views) (d : Nat) (tag : Option Producer) (n : Nat) (rhs : Rhs) :=
  HayateRustMir.set r d (integer model a bank (HayateRustRegisterView.registers shape bank r) tag n rhs)

theorem update (ok : localOk shape d w tag rhs = true) :
    let old := HayateRustRegisterView.registers shape bank r
    let data := assign model a (.put d rhs) w bank returned
    let t := HayateRustRegisterView.registers shape data (nextTag model a bank r shape d tag n rhs)
    Step (D := Span α S) (.put d rhs) old [] t ∧
      Capture model a (.put d rhs) tag bank data t := by
  dsimp only [nextTag]
  rw [assigned (d := d) (by rfl)]
  constructor
  · exact .put _ _ _ _ (preserves ok)
  · cases tag with
    | none => trivial
    | some src =>
      unfold Capture
      simp only [output,HayateRustMir.set,ite_true,assign]
      exact produced_word ok
end
end FormalProof4FHE.HasteBoots.HayateRustProjectTags
