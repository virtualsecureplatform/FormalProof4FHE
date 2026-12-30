module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameCount

@[expose] public section
/-! Induct over the loop in blocks 47 to 78 with the actual
iterator bound. The transcript entry has the same arguments and state. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
variable {H : Type} (vm : Machine X H) (a : Args X) (m : Locals X H) (t : H)

theorem cursor_id {a : Args X} {m : Locals X H} {i : Nat} (ok : Fixed a m)
    (eq : m.slots 47 = .iter a.limit a.item i) : cursor a m i = m := by
  rw [cursor,ok.id,← eq]
  have same : m.slots.put 47 (m.slots 47) = m.slots := by
    funext j
    rw [Bank.put]
    split
    · subst j
      rfl
    rfl
  exact congrArg (fun slots => Locals.mk slots m.state) same

def Args.good (a : Args X) (i : Nat) :=
  (a.round i).answers.len = a.answerSize i ∧ (a.round i).polys.len = a.polySize i

def Args.nonzero (a : Args X) := ∀ i, i < a.limit → (a.stage i).rows ≠ 0

theorem pass_one (nz : a.nonzero) {i : Nat} (lt : i < a.limit) :
    accepts vm 47 (cursor a m i) t ↔
      a.good i ∧ accepts vm 47 (cursor a (nextFrame vm a m i) (i+1)) t := by
  have keep := preserved vm a m i
  rw [cursor_id keep.2.1 keep.2.2,next_more _ _ _ _ lt,answers,
    to_count _ _ _ _ _ (nz i lt),polys,Args.good,and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl (along 1 rfl))

def walk : Nat → Nat → Locals X H → Locals X H
  | i,0,v => checkedAll vm a v i
  | i,k+1,v => walk (i+1) k (nextFrame vm a v i)

theorem walk_fixed (i k : Nat) :
    (walk vm a i k m).state = m.state ∧ Fixed a (walk vm a i k m) := by
  induction k generalizing i m with
  | zero => exact checkedAll_fixed vm a m i
  | succ k ih =>
    rw [walk]
    have h := ih (nextFrame vm a m i) (i+1)
    exact ⟨h.1.trans (preserved vm a m i).1,h.2⟩

theorem scan (nz : a.nonzero) (i k : Nat) (eq : i + k = a.limit) :
    accepts vm 47 (cursor a m i) t ↔
      (∀ j, i ≤ j → j < a.limit → a.good j) ∧ accepts vm 50 (walk vm a i k m) t := by
  induction k generalizing i m with
  | zero =>
    have done : ∀ j, i ≤ j → j < a.limit → a.good j := by
      intro j ge lt
      omega
    rw [and_iff_right done,walk]
    exact next_done _ _ _ _ (by omega)
  | succ k ih =>
    rw [pass_one vm a m t nz (i := i) (by omega),
      ih _ (i+1) (by omega),walk,← and_assoc]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨this,rest⟩ j ge lt
      by_cases h : j = i
      · exact h.symm ▸ this
      exact rest j (by omega) lt
    intro all
    exact ⟨all i (Nat.le_refl i) (by omega),fun j ge lt => all j (by omega) lt⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
