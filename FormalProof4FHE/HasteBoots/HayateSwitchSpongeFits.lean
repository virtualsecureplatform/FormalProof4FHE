module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeLibrary

@[expose] public section
/-! Byte invariants for extending a row with a scalar or a slice.
Only positions below the length of the accumulated message are
constrained. Later writes cannot alter that prefix. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

def Fits (g : Store W) (xs : Bytes) := ∀ i, i < xs.length → byte (g i) = xs[i]?.getD 0

namespace Fits

variable {xs ys : Bytes} {f : Store W} {j a n : ℕ} {g : Grid W}

theorem nil (g : Store W) : Fits g [] := by
  intro i hi
  cases hi

theorem values_ok (xs : Bytes) : Fits (values (W := W) xs) xs := by
  intro i _
  exact byte_octet _

theorem patch_eq (h : Fits (g j) xs) (v : Fits f ys) (start : xs.length = a) (len : ys.length = n) :
    Fits (patch g j a n f j) (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases low : i < xs.length
  · rw [List.getElem?_append_left low,patch_other _ _ (by omega)]
    exact h i low
  · rw [List.getElem?_append_right (by omega : xs.length ≤ i),patch,ite_eq_left (by omega),start]
    exact v _ (by omega)

theorem place_eq (h : Fits (g j) xs) (v : V W) (start : xs.length = a) :
    Fits (place g j a v j) (xs ++ [byte v]) := by
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  by_cases low : i < xs.length
  · rw [List.getElem?_append_left low,place,ite_eq_left rfl,put,ite_eq_right (by omega)]
    exact h i low
  · have e : i = a := by omega
    subst i
    rw [List.getElem?_append_right (by omega),place,ite_eq_left rfl,put,ite_eq_left rfl,start,Nat.sub_self]
    rfl

theorem selected {n : ℕ} (v : Fin n → Byte) :
    Fits (W := W) (fun j => if h : j < n then octet (v ⟨j,h⟩) else .empty) (List.ofFn v) := by
  intro j hj
  rw [List.length_ofFn] at hj
  simp only [List.getElem?_ofFn,dite_eq_left hj,byte_octet]
  rfl

end Fits

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
