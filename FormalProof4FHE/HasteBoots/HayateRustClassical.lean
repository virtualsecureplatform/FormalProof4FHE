module
public import FormalProof4FHE.HasteBoots.HayateRustFrameResults

@[expose] public section
/-!
# Branches following a successful classical transcript observation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustClassical

open HayateRustFlow HayateRustCalls HayateRustRun HayateRustAtFrame
open HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {es : List (Line α S)} {model : Model α} {a : Call α}
def observer := "helper::transcript::impl::is_classical"

/-- The only guards removed test an actual returned boolean. -/
def mode (js : List Nat) (g : Guard) :=
  match g.expr with
  | .ret j => !js.contains j || g.admits 1
  | _ => true

def marked (j : Nat) : Action → Bool
  | .visit i => i == j
  | _ => false

/-- Every incoming edge at a test was the call assigning its operand.
This also rules out testing an old value carried by a loop. -/
def complete (b : Body) (js : List Nat) :=
  (js.all fun j => (b.sites j).once && match (b.sites j).target with
    | .foreign name => name == observer
    | _ => false) &&
  b.guards.all fun g =>
    match g.expr with
    | .ret j => !js.contains j || (g.src != 1 &&
        b.code.all fun e => e.dst != g.src || marked j e.act)
    | _ => true

def ClassicalReads (b : Body) (es : List (Line α S)) :=
  ∀ e ∈ es, (b.sites e.letter).target = .foreign observer → e.data.call.out = .flag true

def Known (b : Body) (js : List Nat) (r : Local α) (pc : Nat) :=
  ∀ g ∈ b.guards, g.src = pc → ∀ j ∈ js, g.expr = .ret j → (r j).tag = 1

variable {js : List Nat} {fn : Body} {r : Local α}

theorem checked (ok : complete fn js = true)
    (path : Accepts (fn.active model a r) es)
    (fixed : ∀ e ∈ es, Bound model a r (fn.sites e.letter) e.letter e.data.call)
    (modeRead : ClassicalReads fn es) : Accepts (narrow fn.code fn.guards (mode js)) es := by
  obtain ⟨initial,walk⟩ := path
  obtain ⟨slots,links⟩ := Bool.and_eq_true_iff.mp ok
  have reach : ∀ g ∈ fn.guards, ∀ j ∈ js, g.expr = .ret j →
      g.src ≠ 1 ∧ ∀ e ∈ fn.code, e.dst = g.src → marked j e.act = true := by
    intro g hg j hj eq
    have incoming := List.all_eq_true.mp links g hg
    rw [eq] at incoming
    simp only [List.contains_iff_mem.mpr hj,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      bne_iff_ne,List.all_eq_true] at incoming
    refine ⟨incoming.1,fun e he ends => ?_⟩
    simpa [ends] using incoming.2 e he
  have start : Known fn js r 1 :=
    fun g hg src j hj test => absurd src (reach g hg j hj test).1
  refine ⟨initial,?_⟩
  generalize 1 = pc at walk start ⊢
  induction walk with
  | halt => exact .halt _
  | @step edge s t choice data member enabled _ ih =>
    obtain ⟨he,guards⟩ := List.mem_filter.mp member
    refine .step choice data (List.mem_filter.mpr ⟨he,?_⟩) enabled ?_
    · apply List.all_eq_true.mpr
      intro g hg
      have test := List.all_eq_true.mp guards g hg
      by_cases applies : g.applies edge = true
      · have eq := (Bool.and_eq_true_iff.mp applies).1
        simp only [applies,Bool.not_true,Bool.false_or]
        simp only [applies,Bool.not_true,Bool.false_or] at test
        unfold mode
        split
        next j used =>
          by_cases hj : j ∈ js
          · have tag := start g hg (beq_iff_eq.mp eq) j hj used
            rw [used,eval,tag] at test
            simp [test]
          · simp [hj]
        · rfl
      · simp [applies]
    · apply ih (fun e mem => fixed e (List.mem_append_right _ mem))
        (fun e mem => modeRead e (List.mem_append_right _ mem))
      intro g hg src j hj test
      have visit := (reach g hg j hj test).2 edge he src.symm
      have call : edge.act = .visit j := by
        cases d : edge.act <;> simp [d,marked] at visit
        rw [visit]
      have member : (⟨j,true,data⟩ : Line α S) ∈ emit choice data edge.act ++ t := by
        rw [call]; exact List.mem_cons_self
      obtain ⟨once,selected⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp slots j hj)
      have site : (fn.sites j).target = .foreign observer := by
        split at selected
        · rename_i name hit
          rw [beq_iff_eq.mp selected] at hit
          exact hit
        · cases selected
      have out : r j = data.call.out := by
        have used : if (fn.sites j).once then r j = data.call.out else True :=
          (fixed _ member).1
        simpa only [once,ite_true] using used
      rw [out,modeRead _ member site]; rfl
theorem restricted {i : Nat} {x y : S} {invoke : HayateRustOperands.Invoke α S}
    (h : Facts model invoke i a x y es)
    (ok : complete (library i) js = true) (modeRead : ClassicalReads (library i) es) :
    Accepts (narrow (library i).code (library i).guards (mode js)) es := by
  obtain ⟨_,run,bound⟩ := h.active
  exact checked ok run bound modeRead
end
end FormalProof4FHE.HasteBoots.HayateRustClassical
