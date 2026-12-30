module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeBreadthEnd

@[expose] public section
/-! The complete extracted breadth-first transforms agree with
the integer model on the caller's suballocation. Include the entry
arguments, normal return and every stage in the induction. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Node
open NativeGoldNtt (stage breadth depthFirst)
variable (s : Node) (r : ℕ) (x : Row)

variable (wide : Bool)

def args : List V := (if wide then [token] else []) ++
  [span s.base s.n,unit,unit,table s.tw.length (wordAt s.tw),.word s.depth,.word s.half]

def closure : V := .data 0 fun j => (s.args true)[j]?.getD .empty

def params : List V := if wide then [s.closure] else s.args false

def buffer := (kind wide).mem s.cap x

theorem complete (h : s.Valid) (lo : tailSize wide ≤ r) (hi : r ≤ s.log) :
    DoneAt (kind wide).vm (kind wide).body (s.test r x wide)
      (s.output wide (s.breadthRow r x)) := by
  induction r generalizing x with
  | zero =>
    cases wide
    · exact s.bottom_scalar x
    · cases lo
  | succ r ih =>
    by_cases done : r+1 = tailSize wide
    · cases wide
      · cases done
      · change r+1 = 2 at done
        rw [done]
        exact s.bottom_four x h
    rw [← s.after_update r x]
    have run := ih (s.updated r x) (by omega) (by omega)
    exact run.after (s.sweep r x wide h (by omega) hi)

def initial :=
  let l := kind wide
  l.frame (s.counter s.log x) x 11

theorem enter (h : s.Valid) :
    let l := kind wide
    (s.initial x wide).has (Code.invoke l.vm l.body 4
      (Code.external l.body (s.params wide) (s.buffer x wide)) ()) := by
  have a := congrArg (Cell.word (X := Data)) (s.first_size h)
  have b := congrArg (Cell.word (X := Data)) s.first_scale.symm
  have c := congrArg (Cell.word (X := Data)) ((s.shift_eq h).trans s.first_start.symm)
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,a,b,c,trivial⟩

def breadthCall : Effect := invoke (kind wide).vm (kind wide).body

theorem breadth_eq (h : s.Valid) :
    breadthCall wide (s.params wide) (s.buffer x wide) =
      some (s.output wide (s.breadthRow s.log x)) := by
  have lo : tailSize wide ≤ s.log := by have := h.min; cases wide <;> simp [tailSize]; omega
  exact (s.complete s.log x wide h lo le_rfl).finish (s.enter x wide h)

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
