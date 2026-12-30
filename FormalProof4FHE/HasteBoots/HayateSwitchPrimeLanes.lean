module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeGroups

@[expose] public section
/-! Initialise the zipped halves, including the AVX2 splat.
The last next restores the group invariant and reaches the outer loop. -/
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

namespace Loop
variable (l : Loop) (q : Pass) (j i : ℕ)

theorem lane_count (h : l.Valid q) : l.ix (l.count q) = q.t := by
  have := h.divisible
  cases l <;> change q.t % _ = 0 at this <;> first
    | change q.t % 1 = 0 at this; change 1*(q.t/1) = q.t; omega
    | change q.t % 4 = 0 at this; change 4*(q.t/4) = q.t; omega

def parts := l.loc q.t q.t (q.t/4) (q.t/4)

theorem lane_zip :
    pairUp (l.parts q) (l.parts q)
      (fun i => pointer l.slot l.width (l.low q j i))
      (fun i => pointer l.slot l.width (l.high q j i)) = l.lanes q j 0 := by
  have e : l.parts q = l.count q := by cases l <;> simp [parts,count,width,loc]
  rw [pairUp,min_self,e]
  rfl

theorem enter : l.Step (l.halves q j) (l.loc 3 3 7 7) (l.head q j 0) := by
  intro b
  have a : q.upto (q.pos j) = l.current q j 0 := (q.zero _).symm
  have u := congrArg (l.mem q.cap) a
  have z := l.lane_zip q j
  cases l <;> exact ⟨rfl,rfl,z,rfl,rfl,u,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem choose (lt : i < l.count q) :
    l.Step (l.head q j i) 2 (l.selected q j i) := by
  intro b
  let m := (l.head q j i).before l.vm l.body b 0
  have e : l.vm.run l.body ((l.head q j i).start b) 1 =
      Code.resume (l.loc 55 61 70 75) (l.loc 38 45 89 53)
        (if i < l.count q then some (.present (l.pair q j i),
          m.write (l.loc 54 60 69 74) (l.lanes q j (i+1))) else some (.absent,m)) :=
    by cases l <;> rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,e,ite_eq_left lt]
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem leave (h : l.Valid q) :
    l.Step (l.head q j (l.count q)) 3 (l.outer q (j+1)) := by
  intro b
  let k := l.count q
  let m := (l.head q j k).before l.vm l.body b 0
  have e : l.vm.run l.body ((l.head q j k).start b) 1 =
      Code.resume (l.loc 55 61 70 75) (l.loc 38 45 89 53)
        (if k < k then some (.present (l.pair q j k),
          m.write (l.loc 54 60 69 74) (l.lanes q j (k+1))) else some (.absent,m)) :=
    by cases l <;> rfl
  rw [show 3 = 1+2 from rfl,Machine.run_add,e,ite_eq_right (lt_irrefl k)]
  have a : l.current q j k = q.upto (q.pos (j+1)) := by
    rw [current,show l.ix k = q.t from l.lane_count q h,q.next]
  have u := congrArg (l.mem q.cap) a
  cases l <;> exact ⟨rfl,rfl,rfl,u,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Loop

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
