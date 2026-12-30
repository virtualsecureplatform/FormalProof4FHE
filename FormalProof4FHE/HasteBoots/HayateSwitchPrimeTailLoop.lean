module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeTailRead
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeTailWrite

@[expose] public section
/-! Traverse the entire zipped slice at either of the last
two widths. Count the final exhausted next and discriminant switch. -/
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

namespace Tail
variable (q : Pass) (last : Bool) (i : ℕ)

theorem step (h : Valid q last) (hi : i < q.n/8) :
    Step (head q last i) 11 (head q last (i+1)) :=
  (((((((((select q last i hi).trans (permute q last i)).trans
    (fetch q last i h hi)).trans (separate q last i)).trans (do_times q last i)).trans
    (do_plus q last i)).trans (do_minus q last i)).trans (reassemble q last i)).trans
    (cast_out q last i h hi)).trans (publish q last i h hi)

theorem visit (h : Valid q last) (hi : i ≤ q.n/8) :
    Step (head q last 0) (i*11) (head q last i) := by
  induction i with
  | zero => intro b; cases last <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (step q last i h hi)

theorem exhausted (h : Valid q last) :
    Step (head q last (q.n/8)) 2 (doneAt q last) := by
  intro b
  let j := q.n/8
  let m := (head q last j).before vm body b 0
  have e : vm.run body ((head q last j).start b) 1 =
      Code.resume (124+offset last) (pc last 48 96)
        (if j < j then some (.present (item q last j),m.write (123+offset last)
          (it q last (j+1))) else some (.absent,m)) := by cases last <;> rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,e,ite_eq_right (lt_irrefl j)]
  have u : q.upto (at8 q j) = q.y := by
    have := h.groups8
    rw [at8,show 8*j = q.n by unfold j; omega,q.upto_end h.toValid]
  cases last <;> exact ⟨rfl,rfl,congrArg (mem q) u,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem complete (h : Valid q last) :
    Step (head q last 0) (q.n/8*11+2) (doneAt q last) :=
  (visit q last _ h le_rfl).trans (exhausted q last h)

end Tail

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
