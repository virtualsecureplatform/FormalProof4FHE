module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeCounters

@[expose] public section
/-! Combine the loop test, twiddle suffix, complete stage and
counter updates in each extracted breadth-first body. -/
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

def kind : Loop := if wide then .packed else .scalar
def tailSize : ℕ := if wide then 2 else 0
def test := (kind wide).frame (s.counter r x) x 11
def indexed := (kind wide).frame (s.pass r x) x (if wide then 14 else 12)

theorem main (h : s.Valid) (lo : tailSize wide ≤ r) (lt : r < s.log) :
    (kind wide).Valid (s.pass r x) := by
  refine ⟨s.valid r x h lt,?_⟩
  cases wide
  · exact Nat.mod_one _
  · exact multiple (a := 2) (b := r) lo

theorem branch (lo : tailSize wide ≤ r) (lt : r < s.log) :
    (kind wide).Step (s.test (r+1) x wide) (if wide then 2 else 1) (s.indexed r x wide) := by
  intro bank
  cases wide
  · let l := kind false
    let m := (s.test (r+1) x false).before l.vm l.body bank 0
    have e : l.vm.run l.body ((s.test (r+1) x false).start bank) 1 =
        Progress.atBlock (if decide (s.count r < s.n) then 12 else 13) m := rfl
    change (s.indexed r x false).has (l.vm.run _ _ 1)
    rw [e,decide_eq_true (s.step_scalar r lt)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · let l := kind true
    let m := (s.test (r+1) x true).before l.vm l.body bank 1
    have e : l.vm.run l.body ((s.test (r+1) x true).start bank) 2 =
        Progress.atBlock (if decide (s.count r < s.n/4) then 14 else 15) m := rfl
    change (s.indexed r x true).has (l.vm.run _ _ 2)
    rw [e,decide_eq_true (s.step_four r lo lt)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem select_twiddles (h : s.Valid) (lt : r < s.log) :
    (kind wide).Step (s.indexed r x wide) 1 ((kind wide).beginAt (s.pass r x)) := by
  intro bank
  let l := kind wide
  let m := (s.indexed r x wide).before l.vm l.body bank 0
  have e : l.vm.run l.body ((s.indexed r x wide).start bank) 1 =
      Code.resume (if wide then 31 else 27) (if wide then 17 else 15)
        ((if s.index r ≤ s.tw.length then some (.vector (s.tw.length-s.index r)
          (fun i => Scalar.item (wordAt s.tw (s.index r+i)))) else none).map (·,m)) := by
    cases wide <;> rfl
  have size := s.end_le r h lt
  have len := h.len
  rw [e,ite_eq_left (show s.index r ≤ s.tw.length by omega)]
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def updated := s.write x (s.layer r x)

theorem advance (h : s.Valid) (lt : r < s.log) :
    (kind wide).Step ((kind wide).endAt (s.pass r x)) 2 (s.test r (s.updated r x) wide) := by
  intro bank
  have a := congrArg (Cell.word (X := Data)) (next_size r)
  have b := congrArg (Cell.word (X := Data)) (s.next_scale r h lt)
  have c := congrArg (Cell.word (X := Data)) (s.next_start r h lt)
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,a,b,c,trivial⟩

theorem sweep (h : s.Valid) (lo : tailSize wide ≤ r) (lt : r < s.log) :
    (kind wide).Step (s.test (r+1) x wide)
      ((if wide then 2 else 1)+1+(kind wide).duration (s.pass r x)+2)
      (s.test r (s.updated r x) wide) :=
  (((s.branch r x wide lo lt).trans (s.select_twiddles r x wide h lt)).trans
    ((kind wide).whole _ (s.main r x wide h lo lt))).trans (s.advance r x wide h lt)

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
