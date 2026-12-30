module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSparseRun

@[expose] public section
/-! The full-chunk branch of the top stages. At the cursor both
operands still refer to the original coefficient values. The sum and
difference are computed from those saved operands. -/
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

namespace Parallel

namespace Dense



structure Job where
  h : ℕ
  w : F
  l : Row
  r : Row

abbrev body := Code.denseChunk
def vm := machine body Exponent.power
abbrev Path := Code.Path vm body

variable (q : Job) (i : ℕ)

def left : Row := fun j => q.l j + q.r j
def right : Row := fun j => (q.l j - q.r j) * q.w^j

def cap := Cell.pair (.word q.h) (base q.w)
def args : List V := [cap q,ok (slice 0 (q.h+q.h))]
def initial := Buffers.start body (args q) (vec q.h q.l) (vec q.h q.r) ()

def live (a pos : ℕ) : Live Data :=
  [(1,cap q),(4,.ptr 51),(5,.ptr 52),(9,base (q.w^i)),(13,.iter q.h Cell.word pos),
   (51,vec q.h (patch a q.l (left q))),(52,vec q.h (patch i q.r (right q)))]

def head : Frame Unit := ⟨7,live q i i i,()⟩

def frame (pc : ℕ) (extra : Live Data) (a : ℕ := i) : Frame Unit :=
  ⟨pc,extra ++ live q i a (i+1),()⟩

theorem enter : (head q 0).has (vm.run body (initial q) 4) := by
  let u := ((Code.args (args q) ()).write 51 (vec q.h q.l)).write 52 (vec q.h q.r)
  let m : Locals Data Unit := ⟨Bank.update globals u.slots (body.blocks.headD ⟨0,[],.ret⟩).body,()⟩
  have e : vm.run body (initial q) 1 =
      Code.resume 6 2 (calls 51 Exponent.power 467 [slice 0 (q.h+q.h),.word q.h] m) := rfl
  rw [head,live,patch_zero,patch_zero,pow_zero,show (4 : ℕ) = 1+3 from rfl,
    Machine.run_add,e,split_reply]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def next := frame q i 11 [(14,.present (.word i))]
def readL := frame q i 14 [(18,.word i),(20,.word i)]
def readR := frame q i 16 [(18,.word i),(19,base (q.l i)),(25,.word i)]
def sum := frame q i 18 [(18,.word i),(19,base (q.l i)),(24,base (q.r i)),(29,base (left q i))]

theorem advance (lt : i < q.h) : Path (head q i) 2 (next q i) := by
  intro b
  let m := (head q i).before vm body b 0
  have e : vm.run body ((head q i).start b) 1 =
      Code.resume 14 9 (if i < q.h then
        some (.present (.word i),m.write 13 (.iter q.h Cell.word (i+1)))
      else some (.absent,m)) := rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem check_left (lt : i < q.h) : Path (next q i) 1 (readL q i) := by
  intro b
  let m := (next q i).before vm body b 0
  change Code.Entry.has _ (guard m (i < q.h) 14)
  rw [guard_ok _ lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem check_right (lt : i < q.h) : Path (readL q i) 1 (readR q i) := by
  intro b
  let m := (readL q i).before vm body b 0
  change Code.Entry.has _ (guard m (i < q.h) 16)
  rw [guard_ok _ lt]
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact pick i lt _ _

theorem add (lt : i < q.h) : Path (readR q i) 1 (sum q i) := by
  intro b
  let m := (readR q i).before vm body b 0
  change Code.Entry.has _ (Code.resume 29 18 ((fields 511 [base (q.l i),
    if i < q.h then cells (patch i q.r (right q)) i else .empty]).map (·,m)))
  rw [pick i lt]
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact pick i lt _ _

end Dense

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
