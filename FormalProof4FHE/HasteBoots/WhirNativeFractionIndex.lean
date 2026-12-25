module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSource
public import FormalProof4FHE.HasteBoots.WhirNativeAddressCoverage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionIndex
open WhirHonestNativeProjection (Projection data reg)
open WhirHonestNativePacked (address)
open WhirHonestNativeAllocation (equations gates)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open WhirLiftSource (Pairs original)
open WhirLiftPhysical (split)
open WhirJointSource (source offset)
open WhirNativeAddressCoverage (physical physicalVal)
open FlatMatrixFold (index index_succ_val)
open MatrixFold (Cube)
noncomputable section

/-- Separating the low coordinates preserves the low-bit-first
integer index. This is stronger than bijectivity of the address. -/
theorem separate {l h : ℕ} (u : Cube (l+h)) :
    let z := LookupSourceFlattening.split (c := l) (row := h) u
    (index (l+h) u).val = (index l z.1).val + 2^l * (index h z.2).val := by
  simp only [PackedEqualityCube.index_eq_sum_bits,LookupSourceFlattening.low_bits,
    LookupSourceFlattening.high_bits]
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_assoc,Finset.mul_sum]

theorem sourceIndex {n : ℕ} (sh : WhirPulled.Shape n) (u : Cube n) :
    (index n u).val = (source sh u).2.val + 2^sh.bits * (index sh.vars (source sh u).1).val := by
  let e : sh.bits + sh.vars = n := (Nat.add_comm _ _).trans sh.size
  have he {l h : ℕ} (e : l = h) (u : Cube h) :
      (index h u).val = (index l (e.symm ▸ u)).val := by cases e; rfl
  rw [he e u,separate]
  have lane := ExtensionQuery.nativeLanes_index sh.width (source sh u).2
  unfold source at lane ⊢
  simp only [Equiv.apply_symm_apply] at lane
  rw [lane]

theorem splitIndex {p : ℕ} (d : ℕ) (xs : Pairs p) (u : Cube xs.length) :
    (index xs.length u).val =
      (index (xs.drop d).length (split d xs u).1).val * 2^(xs.take d).length +
        (index (xs.take d).length (split d xs u).2).val := by
  induction d generalizing xs with
  | zero =>
    change _ = (index xs.length u).val * 2^0 + 0
    simp
  | succ d ih =>
    cases xs with
    | nil => cases u; rfl
    | cons x xs =>
      rcases u with ⟨b,u⟩
      change (index (xs.length+1) (b,u)).val =
        (index (xs.drop d).length (split d xs u).1).val * 2^((xs.take d).length+1) +
        (index ((xs.take d).length+1) (b,(split d xs u).2)).val
      rw [index_succ_val,index_succ_val,ih,pow_succ]
      ring

variable {s : Setup} {r : ℕ} (p : Projection s r) (c : Chain s equations gates)

theorem physicalIndex (u : Cube (s.layers+1)) :
    (physical p c u).val = (index _ u).val := by
  let q := original c (data p)
  let v := source (data p).shape u
  have size : (q.toList.take p.depth).length = p.depth := by
    rw [List.length_take,PackedSumcheckSubclaim.Query.length_toList]
    exact min_eq_left p.low
  have h := splitIndex p.depth q.toList (q.cubeEquiv v.1)
  rw [PackedSumcheckSubclaim.Query.index_cubeEquiv] at h
  have e : (index _ u).val = v.2.val + 4 * (index _ v.1).val :=
    sourceIndex (data p).shape u
  rw [physicalVal,e,h]
  let b := split p.depth q.toList (q.cubeEquiv v.1)
  change (index _ b.1).val*(2^p.depth*4) + ((index _ b.2).val*4+v.2.val) =
    v.2.val + 4*((index _ b.1).val*2^(q.toList.take p.depth).length+(index _ b.2).val)
  conv_rhs => rhs; rhs; lhs; rhs; rw [size]
  ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionIndex
