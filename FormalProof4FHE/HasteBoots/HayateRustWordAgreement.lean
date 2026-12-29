module
public import FormalProof4FHE.HasteBoots.HayateRustLiveWords

@[expose] public section
/-!
# Independence from dead Rust words at copies, guards and computed assignments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWordAgreement

open HayateRustSource (tags methods count)
open HayateRustMir
open HayateRustSource.Words (Expr)
open HayateRustWordSites (expression reads)
open HayateRustTagReads (prior before successors observe kill)
open HayateRustWordFlow (entry exit calls extra needed)
open HayateRustRegisterView (Views)
open HayateRustTagOrigins (Origin)
open HayateRustLiveWords (live)
open HayateRustRegisterView (registers)
open HayateRustCalls (Call Model)
open HayateRustCells (Bank)
open HayateRustSwitches (Producer)
open HayateRustProjectTags (nextTag integer)
open HayateRustWordEval (raw eval)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d pc n : Nat} {bb : Block} {term : Terminator} {op : Instruction}
    {xs : List Statement} {ops : List Instruction} {ds : List Nat} {e : Expr}
    {r t : Register} {o : Origin} {shape : Views}
variable {α : Type} {model : Model α} {a : Call α} {bank : Bank α}
    {tag : Option Producer} {rhs : Rhs} {v w : Nat}
/-- The two register files may differ outside the live set. -/
def Agree (ds : List Nat) (r t : Register) := ∀ d ∈ ds, r d = t d

theorem Agree.mono {es : List Nat} (h : Agree ds r t) (sub : ∀ d ∈ es, d ∈ ds) :
    Agree es r t := fun d mem => h d (sub d mem)

theorem Agree.observed (h : Agree (observe shape d ds) r t) :
    registers shape bank r d = registers shape bank t d := by
  cases view : shape d with
  | separate =>
    rw [observe,ite_eq_left view] at h
    simp only [registers,view,h d List.mem_cons_self]
  | _ => simp only [registers,view]; rfl

theorem Agree.tail (h : Agree (observe shape d ds) r t) : Agree ds r t := by
  rw [observe] at h
  split at h
  · exact fun q mem => h q (List.mem_cons_of_mem d mem)
  · exact h
theorem Agree.written (h : Agree (kill d ds) r t) (eq : d ∈ ds → v = w) :
    Agree ds (HayateRustMir.set r d v) (HayateRustMir.set t d w) := by
  intro q mem
  by_cases he : q = d
  · subst q
    simp [HayateRustMir.set,eq mem]
  · simp only [HayateRustMir.set,ite_eq_right he]
    exact h q (List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr he⟩)

theorem Agree.assign (h : Agree (before shape (.put d rhs) ds) r t)
    (input : rhs = .any → d ∈ ds → v = w) :
    Agree ds (nextTag model a bank r shape d tag v rhs)
      (nextTag model a bank t shape d tag w rhs) := by
  cases rhs with
  | tag => exact h.written fun _ => rfl
  | any =>
    apply Agree.written h
    intro mem
    simp only [integer,input rfl mem]
  | read src =>
    rw [before] at h
    split at h
    · exact h.tail.written fun _ => h.observed
    · rename_i absent
      exact h.written fun mem => (absent (List.contains_iff_mem.mpr mem)).elim
theorem Agree.eval (h : Agree (extra i j k) r t)
    (present : expression i j k = some e) :
    eval (raw a o r) e = eval (raw a o t) e := by
  rw [extra,present] at h
  apply (HayateRustWordEval.depends (e := e) _).1
  intro d mem
  simp only [raw,HayateRustTagOrigins.replace,h d mem]

theorem Agree.split (h : Agree (live i j term k (op :: ops)) r t) :
    Agree (extra i j k) r t ∧
      Agree (before (tags i) op (live i j term (k+1) ops)) r t :=
  ⟨fun d mem => h d (List.mem_append_left _ mem),
    fun d mem => h d (List.mem_append_right _ mem)⟩
theorem Agree.entry_live (top : i < count) (hit : bb ∈ (methods i).blocks)
    (h : Agree (entry i (bb.number+1)) r t) :
    Agree (live i bb.number bb.endOp 0 bb.instructions) r t :=
  h.mono fun _ => HayateRustLiveWords.start top hit

theorem Agree.asserted {test : HayateRustSource.Assertions.Test}
    (top : i < count) (hit : bb ∈ (methods i).blocks)
    (h : Agree (exit i bb.number bb.endOp) r t)
    (eq : HayateRustAssertSites.lookup i bb.number = some test) :
    r test.slot = t test.slot := by
  rw [(HayateRustAssertSites.associated top hit eq).1] at h
  simp only [exit,eq] at h
  exact h _ List.mem_cons_self

theorem Agree.returned {ref : Option SiteRef} (h : Agree (exit i j (.ret ref)) r t)
    (check : (methods i).checked = true) :
    registers (tags i) bank r 0 = registers (tags i) bank t 0 := by
  simp only [exit,check,ite_true] at h
  exact h.observed

theorem Agree.successor (h : Agree (exit i j term) r t) (hit : pc ∈ successors term) :
    Agree (entry i pc) r t := by
  have full : Agree ((successors term).flatMap (entry i)) r t := by
    cases term with
    | bool | switchInt => exact Agree.tail h
    | ret =>
      simp only [exit] at h
      split at h
      · exact h.tail
      · exact h
    | assertOk =>
      simp only [exit] at h
      split at h
      · exact fun q hq => h q (List.mem_cons_of_mem _ hq)
      · exact h
    | _ => exact h
  exact fun q mem => full q (List.mem_flatMap.mpr ⟨pc,hit,mem⟩)
end
end FormalProof4FHE.HasteBoots.HayateRustWordAgreement
