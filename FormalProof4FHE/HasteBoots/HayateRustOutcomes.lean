module
public import FormalProof4FHE.HasteBoots.HayateRustProjectTags

@[expose] public section
/-!
# Recovering return tags from actual comparison and call outcomes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOutcomes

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
/-- Comparison pseudo-calls have a local binary operation for their
    result. A negative predicate with no returned Boolean is treated
    as a failure. A Result uses only its Rust discriminant. -/
def negative : Value α → Nat
  | .flag false => 0
  | _ => 1

def outcome (model : Model α) (a : Call α) (bank : Bank α) (w : Option Term)
    (tag : Option Producer) (failed : Bool) (c : Call α) : Poll → Nat
  | .result => failed.toNat
  | .expectTrue => (c.out.tag == 1).toNat
  | .expectFalse => match tag with
    | some .boolean => ((stored model a w bank (.fields [])).value.tag == 1).toNat
    | _ => negative c.out

theorem immediate (ret : assignedReturn w = true) :
    stored model a w bank returned = .plain returned := by
  unfold assignedReturn at ret
  split at ret
  next =>
    simp [stored,calculate,dependencies,compute]
  · cases ret

theorem returned_independent {v : Term} {u : Value α} (h : simple v = true) :
    compute model a bank returned v = compute model a bank u v := by
  induction v <;> try rfl
  case ret => cases h
  case field i x ih | less x i ih | unary i x ih => rw [compute,ih h,compute]
  case binary op x y ix iy =>
    have ok : simple x && simple y := by cases op <;> first | exact h | cases h
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rw [compute,ix left,iy right,compute]

theorem local_bool {u : Value α} (h : computedTest w = true) :
    stored model a w bank returned = stored model a w bank u := by
  unfold computedTest at h
  split at h
  next x y =>
    have ok : simple (.binary .unequal x y) = true := h
    simp only [stored,Option.bind_some,calculate]
    rw [returned_independent (returned := returned) (u := u) ok]
  · cases h

def issued (how : Poll) (n : Nat) (ref : SiteRef) (v : Span α S) (xs : Log α S) :=
  xs ++ [Tick.call ref (how.accept n) v]

theorem last :
    result (issued how n ref v xs) =
      if how.accept n then v.call.out else .fields [] := by
  simp only [issued,result,List.getLast?_concat]
  cases how.accept n <;> rfl

theorem controls {mode : View}
    (ok : called mode w how tag = true) :
    let n := outcome model a bank w tag failed v.call how
    let dest := stored model a w bank (if how.accept n then v.call.out else .fields [])
    mode.project dest n = n ∧
    ∀ src, tag = some src → produced model a bank n dest src := by
  cases tag with
  | none =>
    have sep : mode = .separate := of_decide_eq_true ok
    rw [sep]
    exact ⟨rfl,fun _ h => by cases h⟩
  | some src =>
    cases src with
    | tag | copyPresence | compare => cases ok
    | negative =>
      cases how <;> try cases ok
      obtain ⟨eq,ret⟩ := Bool.and_eq_true_iff.mp ok
      rw [of_decide_eq_true eq]
      dsimp only [outcome]
      refine ⟨rfl,?_⟩
      rintro _ equ
      cases equ
      rw [produced]
      intro h
      rw [immediate ret,h]
      change v.call.out = Value.flag false
      unfold negative at h
      split at h <;> first | assumption | contradiction
    | boolean =>
      cases how with
      | result => cases ok
      | expectTrue =>
        obtain ⟨eq,ret⟩ := Bool.and_eq_true_iff.mp ok
        rw [of_decide_eq_true eq]
        dsimp only [outcome]
        rw [immediate ret]
        cases h : (v.call.out.tag == 1)
        · exact ⟨rfl,by rintro _ e;cases e;rfl⟩
        · refine ⟨?_,?_⟩
          · exact congrArg Bool.toNat h
          · rintro _ e
            cases e
            exact congrArg Bool.toNat h.symm
      | expectFalse =>
        obtain ⟨eq,localTest⟩ := Bool.and_eq_true_iff.mp ok
        rw [of_decide_eq_true eq]
        dsimp only [outcome]
        simp only [local_bool (u := .fields []) localTest]
        exact ⟨rfl,by rintro _ e;cases e;rfl⟩
theorem recorded (ok : called (shape d) w how tag = true)
    (work : Workers worker xs) :
    let n := outcome model a bank w tag failed v.call how
    let op := Instruction.invoke ref d how worker
    let ts := issued how n ref v xs
    let old := HayateRustRegisterView.registers shape bank r
    let data := assign model a op w bank (result ts)
    let t := HayateRustRegisterView.registers shape data (HayateRustMir.set r d n)
    Step op old ts t ∧ Capture model a op tag bank data t := by
  dsimp only
  rw [last,assigned (d := d) (by rfl)]
  have both := controls (model := model) (a := a) (bank := bank) (failed := failed)
    (v := v) ok
  rw [both.1]
  refine ⟨.invoke _ _ _ _ _ _ work,?_⟩
  unfold Capture
  cases h : tag with
  | none => trivial
  | some src =>
    simp only [output,HayateRustMir.set,ite_true,assign]
    subst tag
    exact both.2 src rfl
end
end FormalProof4FHE.HasteBoots.HayateRustOutcomes
