module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifPair

@[expose] public section
/-! Check the WHIR lane loop on the 32-point fallback, including
the two slice reads, the stride multiplication and the twiddle
bounds check. All five stage widths are covered by the same invariant. -/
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
open Buffers

def guard {X H : Type} (m : Locals X H) (p : Prop) [Decidable p] (pc : ℕ) : Progress X H :=
  if decide p = true then .atBlock pc m else .stopped

theorem guard_ok {X H : Type} (m : Locals X H) {p : Prop} [Decidable p] (h : p) (pc : ℕ) :
    guard m p pc = .atBlock pc m := ite_eq_left (decide_eq_true h)

namespace Lanes


def body := resolve Code.difLanes

def applyWith (op : Ops) (cap x y w : V) : Option V := do
  let result ← Code.evaluate (Code.plain op) Code.difButterfly 4 [cap,triple x y w]
  pure (.pair (result.field 0) (result.field 1))

def butterfly := applyWith fields

def engine (op : Ops) := Code.plain (X := Data) fun
  | 270,[.vector n _] => some (.word n)
  | 517,[cap,args] => applyWith op cap (args.field 0) (args.field 1) (args.field 2)
  | _,_ => none

abbrev vm := engine fields

structure Task where
  half : ℕ
  stride : ℕ
  w : F
  l : Row
  r : Row

namespace Task

variable (q : Task) (i : ℕ)

def left : Row := fun j => q.l j + q.r j
def right : Row := fun j => (q.l j - q.r j) * q.w^(j*q.stride)

def params : List V :=
  [.ptr 46,.ptr 47,Powers.partialVec q.w 16,.word 0,.word q.stride,.absent]

def live : Live Data :=
  [(1,.ptr 46),(2,.ptr 47),(3,Powers.partialVec q.w 16),(4,.word 0),(5,.word q.stride),
   (6,.absent),(7,.word i),(46,vec q.half (patch i q.l q.left)),(47,vec q.half (patch i q.r q.right))]

def frame (pc : ℕ) (extra : Live Data := []) : Frame Unit := ⟨pc,extra ++ q.live i,()⟩

def initial := Buffers.start body q.params (vec q.half q.l) (vec q.half q.r) ()

theorem enter : (q.frame 0 1).has (vm.run body q.initial 1) := by
  unfold frame live
  rw [patch_zero,patch_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem first (lt : i < q.half) :
    Code.Path vm body (q.frame i 1) 2 (q.frame i 4) := by
  intro b
  let m := (q.frame i 1).before vm body b 1
  change Code.Entry.has _ (.atBlock (if decide (i < q.half) then 4 else 5) m)
  rw [decide_eq_true lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def index := (((0+i) % 2^64)*q.stride) % 2^64

theorem size (eq : q.half*q.stride = 16) :
    q.half ≤ 16 ∧ q.stride ≤ 16 ∧ 0 < q.stride := by
  have pos : 0 < q.half*q.stride := by omega
  have y := Nat.pos_of_mul_pos_left pos
  have x := Nat.pos_of_mul_pos_right pos
  exact ⟨eq ▸ Nat.le_mul_of_pos_right _ y,eq ▸ Nat.le_mul_of_pos_left _ x,y⟩

theorem offset (eq : q.half*q.stride = 16) (lt : i < q.half) :
    q.index i = i*q.stride ∧ i*q.stride < 16 := by
  have small := q.size eq
  have h : i*q.stride < 16 := (Nat.mul_lt_mul_of_pos_right lt small.2.2).trans_eq eq
  unfold index
  rw [zero_add,Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,h⟩

def checked := q.frame i 7 [(13,.word (i*q.stride))]

theorem check_twiddle (eq : q.half*q.stride = 16) (lt : i < q.half) :
    Code.Path vm body (q.frame i 4) 1 (q.checked i) := by
  intro b
  let m := (q.frame i 4).before vm body b 0
  change Code.Entry.has _ (guard m (q.index i < 16) 7)
  have h := q.offset i eq lt
  rw [guard_ok _ (h.1.trans_lt h.2)]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact congrArg Cell.word h.1

def tw := base (q.w^(i*q.stride))
def boundL := q.frame i 9 [(12,q.tw i),(23,.absent),(26,.word i)]
def boundR := q.frame i 11 [(12,q.tw i),(23,.absent),(25,base (q.l i)),(31,.word i)]

theorem check_left (eq : q.half*q.stride = 16) (lt : i < q.half) :
    Code.Path vm body (q.checked i) 1 (q.boundL i) := by
  intro b
  let m := (q.checked i).before vm body b 0
  change Code.Entry.has _ (guard m (i < q.half) 9)
  rw [guard_ok _ lt]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change (if i*q.stride < 16 then Powers.contents q.w 16 (i*q.stride) else .empty) = q.tw i
  rw [ite_eq_left (q.offset i eq lt).2,Powers.contents,ite_eq_left (q.offset i eq lt).2]
  rfl

theorem check_right (lt : i < q.half) :
    Code.Path vm body (q.boundL i) 1 (q.boundR i) := by
  intro b
  let m := (q.boundL i).before vm body b 0
  change Code.Entry.has _ (guard m (i < q.half) 11)
  rw [guard_ok _ lt]
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact pick i lt _ _

end Task

end Lanes

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
