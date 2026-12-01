module
public import FormalProof4FHE.HasteBoots.NativeGoldArithmetic
public import FormalProof4FHE.HasteBoots.NativeExtensionDescriptor
public import FormalProof4FHE.HasteBoots.NativePrefixCodec
@[expose] public section

/-! The native degree-three `cubic_mul` used by classical_profile::basis.
Products retain the original raw arithmetic order. Only the subsequent
native `.value()` conversion canonicalizes coordinates for the descriptor. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldProfileBasis
open NativeFieldRepresentation (GoldWord goldCanonical)
open NativeGoldArithmetic (add sub mul)
open NativePrefixCodec (Vector)
open NativeUsizeMessage (Usize)

abbrev Word := Fin 3 → GoldWord
def monomial (index : Fin 3) : Word := fun coordinate => if coordinate = index then 1 else 0

def cubic (a b : Word) : Word :=
  let a0b0 := mul (a 0) (b 0)
  let a1b1 := mul (a 1) (b 1)
  let a2b2 := mul (a 2) (b 2)
  let c0 := add a0b0 (mul (sub (sub (mul (add (a 1) (a 2)) (add (b 1) (b 2))) a1b1) a2b2) 7)
  let c1 := add (sub (sub (mul (add (a 0) (a 1)) (add (b 0) (b 1))) a0b0) a1b1) (mul a2b2 7)
  let c2 := add (sub (sub (mul (add (a 0) (a 2)) (add (b 0) (b 2))) a0b0) a2b2) a1b1
  ![c0,c1,c2]

def coordinate (i j k : Fin 3) : Usize :=
  ⟨goldCanonical (cubic (monomial i) (monomial j) k),
    (NativeFieldRepresentation.goldCanonical_lt _).trans_le (by decide)⟩

def products : Vector Usize :=
  ⟨(List.ofFn (fun i : Fin 3 => (List.ofFn (fun j : Fin 3 => List.ofFn (coordinate i j))).flatten)).flatten,
    by change 27 < 2^64; decide⟩

theorem coordinate_entry (i j k : Fin 3) :
    (coordinate i j k).val = NativeExtensionDescriptor.entry 3 7 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

theorem coordinate_small (i j k : Fin 3) : (coordinate i j k).val < 8 := by
  rw [coordinate_entry]
  unfold NativeExtensionDescriptor.entry
  split <;> split <;> decide

theorem coordinate_field (i j k : Fin 3) :
    (coordinate i j k).val =
      (NativeExtensionFields.goldilocksBasis.equivFun
        (NativeExtensionFields.goldilocksBasis i * NativeExtensionFields.goldilocksBasis j) k).val := by
  rw [coordinate_entry]
  symm
  apply NativeExtensionDescriptor.canonical_entry (by decide : 1 < NativeFields.goldilocksModulus) 7 (by decide)
    NativeExtensionFields.goldilocksBasis (AdjoinRoot.root NativeExtensionFields.goldilocksPolynomial)
    NativeExtensionFields.goldilocks_basis_power
  exact root_X_pow_sub_C_pow 3 (7 : NativeFields.Goldilocks)

theorem products_length : products.val.length = 27 := rfl

theorem products_small : ∀ value ∈ products.val, value.val < 8 := by
  intro value member
  obtain ⟨rows,rowMember,inside⟩ := List.mem_flatten.mp member
  obtain ⟨i,atI⟩ := List.mem_ofFn.mp rowMember
  subst rows
  obtain ⟨row,rowMember,inside⟩ := List.mem_flatten.mp inside
  obtain ⟨j,atJ⟩ := List.mem_ofFn.mp rowMember
  subst row
  obtain ⟨k,atK⟩ := List.mem_ofFn.mp inside
  subst value
  exact coordinate_small i j k

end FormalProof4FHE.HasteBoots.NativeGoldProfileBasis
