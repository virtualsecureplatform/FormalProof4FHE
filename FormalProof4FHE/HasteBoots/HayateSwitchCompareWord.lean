module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeCompare
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsField
public import FormalProof4FHE.HasteBoots.HayateSwitchGoldWire

@[expose] public section
/-! Both instantiations of PartialEq::ne negate the result of the
specialized equality call. At a base limb this includes reduction of
each lazy representative by the extracted Goldilocks method. -/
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

abbrev V := Cell GoldWord
abbrev Frame := Entry GoldWord Unit
abbrev VM := Machine GoldWord Unit
abbrev Test := List V → Option V

def unary (id : ℕ) (f : Test) : VM :=
  Code.plain fun i xs => if i = id then f xs else none

def limb : Test
  | [.custom x,.custom y] => some (.flag (Words.source.equal x y))
  | _ => none

def limbNe (xs : List V) := Code.evaluate (unary 398 limb) Code.limbNe 2 xs

theorem limb_eq (x y : GoldWord) :
    limbNe [.custom x,.custom y] = some (.flag (decide (goldValue x ≠ goldValue y))) := by
  change some (Cell.flag (!Words.source.equal x y)) = _
  rw [Words.equal_field]
  by_cases h : goldValue x = goldValue y <;> simp [h]

def atIndex (x : Sextic) (i : ℕ) : GoldWord := if h : i < 6 then x ⟨i,h⟩ else 0
def cells (x : Sextic) := fun i => (Cell.custom (atIndex x i) : V)
def array (x : Sextic) : V := .vector 6 (cells x)

def agree (x y : Sextic) (i : ℕ) :=
  goldValue (atIndex x i) = goldValue (atIndex y i)

def same (x y : Sextic) (i : ℕ) :=
  ∀ j, i ≤ j → j < 6 → agree x y j

theorem same_step (x y : Sextic) {i : ℕ} (lt : i < 6) :
    same x y i ↔ agree x y i ∧ same x y (i+1) := by
  constructor
  · intro h
    exact ⟨h _ le_rfl lt,fun j le => h j (by omega)⟩
  · rintro ⟨h,t⟩ j le hj
    by_cases e : i = j
    · exact e ▸ h
    · exact t _ (by omega) hj

theorem value_eq (x y : Sextic) : same x y 0 ↔ value x = value y := by
  rw [value,value,HayateGoldSix.basis.equivFun.symm.injective.eq_iff]
  constructor
  · intro h
    funext j
    have eq := h j.val (Nat.zero_le _) j.isLt
    rw [agree,atIndex,atIndex,dite_eq_left j.isLt,dite_eq_left j.isLt] at eq
    exact eq
  · intro h j _ hj
    rw [agree,atIndex,atIndex,dite_eq_left hj,dite_eq_left hj]
    exact congrFun h ⟨j,hj⟩

end Compare
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
