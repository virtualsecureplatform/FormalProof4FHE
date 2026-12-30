module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifStageStart

@[expose] public section
/-! Branch on the Rust stage length, the nonzero prefix and the
exact number of chunks. The round descriptor records the values of
the corresponding loop variables before one pass. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers
open Parallel (Padded Zeros Limits bulk dense sparse serial tiles)

namespace Top


structure Round where
  t : ℕ
  e : ℕ
  c : ℕ
  h : ℕ
  a : ℕ
  w : F

namespace Round

variable (q : Round) (v : Row)

def len := q.h+q.h
def total := q.c*q.len
def initial := state q.total q.len q.a q.t q.e q.w v
def delta := state q.total q.len q.a q.t (q.e+1) q.w v
def output := done q.len (layer q.h q.w) v q.c
def final := state q.total q.h (min q.a q.h) q.t (q.e+1) (q.w^2) (q.output v)

def iterating (pc : ℕ) : Frame Row := ⟨pc,(q.delta v).live,v⟩

def live : Live Data :=
  [(42,.word q.h),(2,.word q.total),(17,slice 0 q.total),(28,.word q.len),(29,base q.w),
    (30,.word q.a),(35,.iter q.t Cell.word (q.e+1))]

def frame (pc : ℕ) (extra : Live Data := []) : Frame Row :=
  ⟨pc,extra ++ q.live,v⟩

theorem next (lt : q.e < q.t) :
    Path (q.initial v) 2 (q.iterating v 30) := by
  intro b
  let m := (q.initial v).before (vm ops) body b 0
  have e : (vm ops).run body ((q.initial v).start b) 1 =
      Code.resume 36 29 (if q.e < q.t then
        some (.present (.word q.e),m.write 35 (.iter q.t Cell.word (q.e+1)))
      else some (.absent,m)) := rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem stage (large : 64 ≤ q.h) :
    Path (q.iterating v 30) 1 (q.iterating v 34) := by
  intro b
  let m := (q.iterating v 30).before (vm ops) body b 0
  change Code.Entry.has _ (.atBlock (if decide (q.len < 128) then 33 else 34) m)
  rw [decide_eq_false (show ¬q.len < 128 by unfold len; omega)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem half : q.len >>> 1 = q.h := by
  rw [Nat.shiftRight_eq_div_pow,pow_one,len]
  omega

theorem active :
    Path (q.iterating v 34) 1 (q.frame v (if decide (q.a ≤ q.h) then 37 else 38)) := by
  intro b
  let m := (q.iterating v 34).before (vm ops) body b 0
  change Code.Entry.has _ (.atBlock (if decide (q.a ≤ (q.len >>> 1)) then 37 else 38) m)
  rw [q.half]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact congrArg Cell.word q.half

theorem branch (lt : q.e < q.t) (large : 64 ≤ q.h) :
    Path (q.initial v) 4 (q.frame v (if decide (q.a ≤ q.h) then 37 else 38)) :=
  ((q.next v lt).trans (q.stage v large)).trans (q.active v)

theorem divides (pos : 0 < q.h) : q.total / q.len = q.c :=
  Nat.mul_div_cancel q.c (show 0 < q.len by unfold len; omega)

theorem safe (pos : 0 < q.h) : decide (q.len = 0) = false :=
  decide_eq_false (by unfold len; omega)

def low := q.frame v (if decide (q.c ≥ 4) then 45 else 46) [(47,.word q.a)]

theorem quotient (pos : 0 < q.h) :
    Cell.binary .div (X := Data) (.word q.total) (.word q.len) = .word q.c := by
  rw [Cell.binary,ite_eq_right (show q.len ≠ 0 by unfold len; omega),q.divides pos]

theorem low_branch (pos : 0 < q.h) : Path (q.frame v 37) 2 (q.low v) := by
  intro b
  let m := (q.frame v 37).before (vm ops) body b 0
  have step : (vm ops).run body ((q.frame v 37).start b) 1 =
      if decide (q.len = 0) = false then Progress.atBlock 41 m else .stopped := rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,step,q.safe pos,ite_eq_left rfl]
  let m' : Locals Data Row := ⟨Bank.update globals m.slots
    (((body.blocks.find? (fun x => x.number == 41)).getD ⟨0,[],.ret⟩).body),m.state⟩
  let cond : Operand := .move (.slot 52 579)
  change Code.Entry.has _ ((vm ops).finish m' (.bool cond 45 46))
  have value : Bank.operand (vm ops).globals m'.slots cond =
      Cell.binary .ge (Cell.binary .div (.word q.total) (.word q.len)) (.word 4) := rfl
  rw [Machine.finish,value,q.quotient pos]
  change Code.Entry.has _ (.atBlock (if decide (q.c ≥ 4) then 45 else 46) m')
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem dense_branch (pos : 0 < q.h) (many : 4 ≤ q.c) : Path (q.frame v 38) 2 (q.frame v 47) := by
  intro b
  let m := (q.frame v 38).before (vm ops) body b 0
  have step : (vm ops).run body ((q.frame v 38).start b) 1 =
      if decide (q.len = 0) = false then Progress.atBlock 42 m else .stopped := rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,step,q.safe pos,ite_eq_left rfl]
  let m' : Locals Data Row := ⟨Bank.update globals m.slots
    (((body.blocks.find? (fun x => x.number == 42)).getD ⟨0,[],.ret⟩).body),m.state⟩
  let cond : Operand := .move (.slot 102 579)
  change Code.Entry.has _ ((vm ops).finish m' (.bool cond 47 48))
  have value : Bank.operand (vm ops).globals m'.slots cond =
      Cell.binary .ge (Cell.binary .div (.word q.total) (.word q.len)) (.word 4) := rfl
  rw [Machine.finish,value,q.quotient pos]
  change Code.Entry.has _ (.atBlock (if decide (q.c ≥ 4) then 47 else 48) m')
  rw [decide_eq_true many]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Round

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
