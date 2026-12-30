module
public import FormalProof4FHE.HasteBoots.HayateSwitchCompareWord

@[expose] public section
/-! The slice comparison stops at the first unequal limb. All
pointer offsets lie in the six-element slices, and the increment
cannot wrap. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Compare
open NativeFields NativeFieldRepresentation
open HayateGoldSix (K)
open Wire (Sextic value sextic)
open Source.Code (Entry Path Total)

abbrev vm := unary 488 limbNe
abbrev body := Code.sliceEq
abbrev PathTo := Path vm body

variable (x y : Sextic) (i : ℕ)

def frame (pc : ℕ) (extra : Live GoldWord := []) : Frame :=
  ⟨pc,[(1,array x),(2,array y),(3,.word 6),(4,.word i)] ++ extra,()⟩

def head := frame x y i 1
def checked := frame x y i 2
def test (b : Bool) := frame x y i 5 [(7,.flag b)]
def args := [array x,array y,Cell.word 6]

theorem enter : (head x y 0).has (Code.invoke vm body 1 (args x y) ()) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem bound (lt : i < 6) : PathTo (head x y i) 1 (checked x y i) := by
  intro b
  let m := (head x y i).before vm body b 0
  change Entry.has _ (.atBlock (if decide (i < 6) then 2 else 3) m)
  rw [decide_eq_true lt,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem call (lt : i < 6) :
    PathTo (checked x y i) 1 (test x y i (decide (¬agree x y i))) := by
  intro b
  let m := (checked x y i).before vm body b 0
  have deref (z : Sextic) (k : Bank GoldWord) :
      Cell.deref k (if i < 6 then cells z i else .empty) = .custom (atIndex z i) := by
    rw [ite_eq_left lt]
    rfl
  change Entry.has _ (Code.resume 7 5 ((limbNe [m.slots 8,m.slots 11]).map (·,m)))
  have first : m.slots 8 = .custom (atIndex x i) := deref x _
  have second : m.slots 11 = .custom (atIndex y i) := deref y _
  rw [first,second,limb_eq]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.flag (decide (goldValue (atIndex x i) ≠ goldValue (atIndex y i))) =
    (Cell.flag (decide (¬agree x y i)) : V)
  by_cases h : agree x y i <;> simp [agree] at h ⊢ <;> simp [h]

theorem increment (lt : i < 6) : PathTo (test x y i false) 2 (head x y (i+1)) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.word ((i+1)%2^64) = (Cell.word (i+1) : V)
  rw [Nat.mod_eq_of_lt (by omega)]

theorem match_step (lt : i < 6) (eq : agree x y i) :
    PathTo (head x y i) 4 (head x y (i+1)) := by
  have h := call x y i lt
  rw [decide_eq_false (not_not.mpr eq)] at h
  exact ((bound x y i lt).trans h).trans (increment x y i lt)

theorem mismatch (lt : i < 6) (ne : ¬agree x y i) (b : Bank GoldWord) :
    vm.run body ((head x y i).start b) 4 = .returned (.flag false) () := by
  have h := call x y i lt
  rw [decide_eq_true ne] at h
  obtain ⟨c,k⟩ := Entry.restart (((bound x y i lt).trans h) b)
  rw [show 4 = (1+1)+2 from rfl,Machine.run_add,k]
  rfl

end Compare
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
