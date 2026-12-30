module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseRun

@[expose] public section
/-! Guard evaluation for public projected schedules. Only positions
and shape are constrained here. The proof-supplied symbols and auxiliary
hashes are arbitrary, including buffers of the wrong length. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


structure Request where
  root : Digest
  d : ℕ
  ids : List ℕ
  width : ℕ
  xs : List Raw
  aux : List Digest

structure Shape (a : Request) : Prop where
  depth : a.d ≤ 32
  nonempty : a.ids ≠ []
  sorted : a.ids.Pairwise (· < ·)
  below : ∀ i ∈ a.ids, i < 2^a.d
  pos : 0 < a.width
  size : a.width * a.ids.length < 2^64

def Request.opening (a : Request) : V :=
  .pair (.custom (.raw a.xs)) (.pair (.custom (.hashes a.aux)) .empty)

def Request.args (a : Request) : List V :=
  [a.opening,.custom (.hash a.root),.word a.d,positions a.ids,.word a.width]

def Request.pre (a : Request) (pc : ℕ) (extra : Live Data := []) : Frame :=
  ⟨pc,extra ++ [(1,a.opening),(2,.custom (.hash a.root)),(3,.word a.d),
    (4,positions a.ids),(5,.word a.width)],[]⟩

variable {a : Request}

theorem Shape.fits (ok : Shape a) : a.ids.length < 2^64 :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ok.pos) ok.size

theorem Shape.last (ok : Shape a) : a.ids.length - 1 < a.ids.length := by
  have := List.length_pos_iff.mpr ok.nonempty
  omega

theorem Shape.small (ok : Shape a) : ∀ i ∈ a.ids, i < 2^32 :=
  fun i hi => lt_of_lt_of_le (ok.below i hi) (Nat.pow_le_pow_right (by decide) ok.depth)

theorem guard_depth (fn : Hashing) (ok : Shape a) : Path fn (a.pre 0) 4 (a.pre 9) := by
  have d : Path fn (a.pre 0) 1 (a.pre (if decide (a.d > 32) then 1 else 2)) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have word : Path fn (a.pre 2) 1 (a.pre (if decide (a.d ≥ 64) then 4 else 5)) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have nonempty : Path fn (a.pre 5) 2 (a.pre (if decide (a.ids.length = 0) then 8 else 9)) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have bound := ok.depth
  have length := List.length_pos_iff.mpr ok.nonempty
  rw [decide_eq_false (show ¬(a.d > 32) by omega)] at d
  rw [decide_eq_false (show ¬(a.d ≥ 64) by omega)] at word
  rw [decide_eq_false (show a.ids.length ≠ 0 by omega)] at nonempty
  exact (d.trans word).trans nonempty

theorem guard_last (fn : Hashing) (ok : Shape a) :
    Path fn (a.pre 9) 2 (a.pre 13 [(15,.word (a.ids.length-1))]) := by
  intro b
  let m := (a.pre 9).before (vm fn) Code.sparse b 1
  let i := (a.ids.length + 2^64 - 1) % 2^64
  have idx : i = a.ids.length - 1 := by
    have := ok.fits
    have := ok.last
    unfold i
    omega
  change Code.Entry.has _ (if decide (i < a.ids.length) = true then .atBlock 13 m else .stopped)
  rw [ite_eq_left (decide_eq_true (idx ▸ ok.last))]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact congrArg Cell.word idx

theorem guard_max (fn : Hashing) (ok : Shape a) :
    Path fn (a.pre 13 [(15,.word (a.ids.length-1))]) 1 (a.pre 15) := by
  intro b
  let m := (a.pre 13 [(15,.word (a.ids.length-1))]).before (vm fn) Code.sparse b 0
  let i := a.ids.length - 1
  have lt : i < a.ids.length := ok.last
  have shift : (1 <<< (a.d % 64)) % 2^64 = 2^a.d := by
    have := ok.depth
    rw [Nat.mod_eq_of_lt (show a.d < 64 by omega),Nat.shiftLeft_eq,Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  have test : m.slots 13 = .flag false := by
    change Cell.binary .ge (if i < a.ids.length then .word (a.ids[i]?.getD 0) else .empty)
      (.word ((1 <<< (a.d % 64)) % 2^64)) = _
    rw [ite_eq_left lt,List.getElem?_eq_getElem lt,shift]
    exact congrArg Cell.flag (decide_eq_false (not_le.mpr (ok.below _ (List.getElem_mem lt))))
  change Code.Entry.has _ ((vm fn).finish m (.bool (.move (.slot 13 579)) 14 15))
  rw [Machine.finish,Bank.operand,Bank.view,test]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
