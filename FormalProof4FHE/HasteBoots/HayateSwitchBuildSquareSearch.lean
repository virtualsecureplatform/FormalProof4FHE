module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildOrder

@[expose] public section
/-! Execution of the inner Tonelli–Shanks search. The loop counts
completed squarings and tests equality after incrementing the index. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

namespace Sqrt
open ConcreteNTTInitializedSearch (search search_le multiply_lt power power_lt)
open ConcreteNTTInitializedSquareRoot (loop sqrt)

def vm := Code.plain modCalls
def p := Code.squareRoot

structure Stage where
  d : State
  m : ℕ
  c : ℕ
  t : ℕ
  r : ℕ

namespace Stage
variable (s : Stage) (i u : ℕ)

def locals : Live Unit :=
  [(1,divisor s.d),(6,.word s.m),(7,.word s.c),(11,.word s.t),(15,.word s.r)]
def row (pc : ℕ) : Frame := ⟨pc,s.locals,()⟩
def seek (pc : ℕ) : Frame :=
  ⟨pc,(27,.word i)::(28,.word u)::s.locals,()⟩

def finish (pc : ℕ) : Frame :=
  ⟨pc,(38,.word i)::(28,.word u)::s.locals,()⟩

attribute [local irreducible] times

theorem guard :
    Path vm p (s.seek i u 14) 1 (s.seek i u (if i < s.m then 15 else 16)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (i < s.m) then 15 else 16)
    ((s.seek i u 14).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

abbrev sq := ConcreteNTTInitializedSearch.multiply s.d u u

theorem step (hi : i+1 < radix) (hu : u < radix) :
    Path vm p (s.seek i u 15) 2
      (s.seek (i+1) (s.sq u) (if s.sq u = 1 then 20 else 21)) := by
  rw [← Nat.mod_eq_of_lt hi]
  intro b
  let e := s.seek i u 15
  let m := e.before vm p b 0
  have h : vm.run p (e.start b) 1 =
      Code.resume 32 18 ((times (divisor s.d) (.word u) (.word u)).map (·,m)) := rfl
  rw [Machine.run_add _ 1 1,h,times_nat s.d hu hu]
  let n := (Entry.mk 18 [] ()).before vm p (m.write 32 (.word (s.sq u))).slots 0
  change Entry.has _ (Progress.atBlock (if decide (s.sq u = 1) then 20 else 21) n)
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem stop : Path vm p (s.seek i u 16) 1 (s.seek i u 19) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
theorem hit : Path vm p (s.seek i u 20) 1 (s.seek i u 19) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
theorem again : Path vm p (s.seek i u 21) 1 (s.seek i u 14) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem branch :
    Path vm p (s.seek i u 19) 1 (s.finish i u (if i = s.m then 22 else 23)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (i = s.m) then 22 else 23)
    ((s.seek i u 19).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] seek

theorem scan (k : ℕ) (hm : s.m < radix) (hi : i+k = s.m) (hu : u < radix) :
    ∃ n, Path vm p (s.seek i u 14) n
      (s.seek (i+(search s.d k u).1) (search s.d k u).2 19) := by
  induction k generalizing i u with
  | zero =>
    have g := s.guard i u
    rw [ite_eq_right (by omega : ¬i < s.m)] at g
    exact ⟨_,g.trans (s.stop i u)⟩
  | succ k ih =>
    have g := s.guard i u
    rw [ite_eq_left (by omega : i < s.m)] at g
    have h := g.trans (s.step i u (by omega) hu)
    rw [search]
    by_cases found : s.sq u = 1
    · rw [ite_eq_left found] at h
      simp only [sq] at found
      simp only [sq,found,ite_true] at h ⊢
      exact ⟨_,h.trans (s.hit _ _)⟩
    rw [ite_eq_right found] at h
    unfold sq at found
    simp only [found,ite_false]
    obtain ⟨n,tail⟩ := ih (i+1) _ (by omega) (multiply_lt s.d u u)
    rw [Nat.add_assoc i 1,Nat.add_comm 1] at tail
    exact ⟨_,(h.trans (s.again _ _)).trans tail⟩

end Stage

end Sqrt

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
