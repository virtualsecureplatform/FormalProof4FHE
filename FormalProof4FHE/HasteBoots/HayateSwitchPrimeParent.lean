module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeJoin

@[expose] public section
/-! Above the cutoff both kernels perform exactly one stage
before splitting. Derive the initial twiddle address and both halves
from the parent frame. -/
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
variable (child : Effect)

def deepStart := (s.recursiveKind wide child).beginAt (s.pass r x)
def deepEnd := (s.recursiveKind wide child).endAt (s.pass r x)
def deepShift := (((1 <<< (s.depth%64))%2^64)+(1*s.half)%2^64)%2^64

theorem large_start (h : s.Big r) :
    PathD wide child (s.depthFrame x wide 10) 2 (s.deepStart r x wide child) := by
  intro bank
  let p := body wide
  let vm := machine wide child
  let m := (s.depthFrame x wide 10).before vm p bank 1
  have e : vm.run p ((s.depthFrame x wide 10).start bank) 2 =
      Code.resume (if wide then 36 else 33) 16
        ((if s.deepShift ≤ s.tw.length then some (.vector (s.tw.length-s.deepShift)
          (fun i => Scalar.item (wordAt s.tw (s.deepShift+i)))) else none).map (·,m)) :=
    by cases wide <;> rfl
  have bound : s.index r ≤ s.tw.length := by
    rw [h.len]; exact (Nat.le_add_right _ _).trans (s.end_le r h.toValid (by rw [h.log_eq]; omega))
  have shift : s.deepShift = s.index r := by
    rw [deepShift,Nat.mul_comm 1 s.half]
    exact (s.shift_eq h.toValid).trans (s.parent_index r h).symm
  have width : s.n/2 = 2^r := by rw [s.half_size r h,Nat.mul_div_cancel_left _ (by decide)]
  rw [e,shift,ite_eq_left bound]
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg Cell.word width,rfl,rfl,trivial⟩

theorem large_stage (h : s.Big r) :
    PathD wide child (s.deepStart r x wide child)
      ((s.recursiveKind wide child).duration (s.pass r x)) (s.deepEnd r x wide child) := by
  have ok : (s.recursiveKind wide child).Valid (s.pass r x) := by
    refine ⟨s.valid r x h.toValid (by rw [h.log_eq]; omega),?_⟩
    cases wide
    · exact Nat.mod_one _
    · exact multiple (a := 2) (b := r) (by have := h.large; have := h.log_eq; omega)
  have run := (s.recursiveKind wide child).whole _ ok
  cases wide <;> exact run

def divided := s.depthFrame (s.updated r x) wide 34
  [(if wide then 111 else 86,.pair (span s.base (2^r)) (span (s.base+2^r) (2^r)))]

theorem split_parent (h : s.Big r) :
    PathD wide child (s.deepEnd r x wide child) 2 (s.divided r x wide) := by
  intro bank
  let vm := machine wide child
  let p := body wide
  let m := (s.deepEnd r x wide child).before vm p bank 1
  have e : vm.run p ((s.deepEnd r x wide child).start bank) 2 =
      Code.resume (if wide then 111 else 86) 34
        ((if s.n/2 ≤ s.n then some (.pair (span s.base (s.n/2))
          (span (s.base+s.n/2) (s.n-s.n/2))) else none).map (·,m)) := by cases wide <;> rfl
  have size := s.half_size r h
  rw [e,ite_eq_left (show s.n/2 ≤ s.n by omega),
    show s.n-s.n/2 = 2^r by omega,show s.n/2 = 2^r by omega]
  cases wide <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
