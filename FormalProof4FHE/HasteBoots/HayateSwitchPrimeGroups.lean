module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeLoop

@[expose] public section
/-! Read the group iterator from the chunk and twiddle slices.
Lengths force the exact number of iterations, and the split separates
two complete halves. -/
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

structure Valid : Prop extends q.Valid where
  divisible : q.t % l.width = 0

theorem size (h : l.Valid q) :
    q.n / (2*q.t) = q.m ∧ 2*q.t < 2^64 := by
  have e := h.size
  have w := h.width
  have u := Nat.mul_le_mul_left (2*q.t) h.groups
  have := h.end_le
  have := h.small
  exact ⟨by rw [← e,Nat.mul_div_cancel_left _ (by omega)],by omega⟩

theorem chunk_zip (h : l.Valid q) : l.Step (l.beginAt q) 4 (l.outer q 0) := by
  intro b
  let m := (l.beginAt q).before l.vm l.body b 0
  let k := 2*q.t%2^64
  have e : l.vm.run l.body ((l.beginAt q).start b) 1 =
      Code.resume (l.loc 33 39 37 42) (l.loc 17 18 21 18)
        ((if k = 0 then none else some (.iter (q.n/k)
          (fun i => span (q.b+k*i) k) 0)).map (·,m)) := by cases l <;> rfl
  obtain ⟨div,lt⟩ := l.size q h
  have w := h.width
  have ends := h.twiddles
  rw [show 4 = 1+3 from rfl,Machine.run_add,e,show k = 2*q.t from Nat.mod_eq_of_lt lt,
    ite_eq_right (by omega),div]
  have zip : pairUp q.m (q.count-q.start) (fun i => span (q.pos i) (2*q.t))
      (fun i => Scalar.item (q.factor i)) = groups q 0 := by
    rw [pairUp,min_eq_left (by omega)]
    rfl
  have a : q.x = q.upto (q.pos 0) := q.upto_begin.symm
  cases l <;> refine ⟨rfl,rfl,zip,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ <;>
    first | exact congrArg (scalarBuffer q.cap) a | exact congrArg (wideBuffer q.cap) a

theorem take_group (lt : j < q.m) : l.Step (l.outer q j) 2 (l.active q j) := by
  intro b
  let m := (l.outer q j).before l.vm l.body b 0
  have e : l.vm.run l.body ((l.outer q j).start b) 1 =
      Code.resume (l.loc 39 45 43 48) (l.loc 24 25 36 25)
        (if j < q.m then some (.present (.pair (span (q.pos j) (2*q.t))
          (Scalar.item (q.factor j))),m.write (l.loc 38 44 42 47) (groups q (j+1)))
        else some (.absent,m)) := by cases l <;> rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,e,ite_eq_left lt]
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem split_at : l.Step (l.active q j) 1 (l.halves q j) := by
  intro b
  let m := (l.active q j).before l.vm l.body b 0
  have e : l.vm.run l.body ((l.active q j).start b) 1 =
      Code.resume (l.loc 47 53 51 56) (l.loc 31 32 46 32)
        ((if q.t ≤ 2*q.t then some (.pair (span (q.pos j) q.t)
          (span (q.pos j+q.t) (2*q.t-q.t))) else none).map (·,m)) :=
    by cases l <;> rfl
  rw [e,ite_eq_left (by omega),show 2*q.t-q.t = q.t by omega]
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem exhausted (h : l.Valid q) : l.Step (l.outer q q.m) 2 (l.endAt q) := by
  intro b
  let m := (l.outer q q.m).before l.vm l.body b 0
  have e : l.vm.run l.body ((l.outer q q.m).start b) 1 =
      Code.resume (l.loc 39 45 43 48) (l.loc 24 25 36 25)
        (if q.m < q.m then some (.present (.pair (span (q.pos q.m) (2*q.t))
          (Scalar.item (q.factor q.m))),m.write (l.loc 38 44 42 47) (groups q (q.m+1)))
        else some (.absent,m)) := by cases l <;> rfl
  rw [show 2 = 1+1 from rfl,Machine.run_add,e,ite_eq_right (lt_irrefl q.m)]
  have a : q.upto (q.pos q.m) = q.y := by rw [q.final_pos h.toValid,q.upto_end h.toValid]
  have u := congrArg (l.mem q.cap) a
  cases l <;> exact ⟨rfl,rfl,u,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Loop

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
