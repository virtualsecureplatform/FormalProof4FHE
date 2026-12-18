module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeStagePair

@[expose] public section
/-! Coverage of physical coefficient indices by logical lookup cells. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeAddressCoverage
open WhirHonestNativePacked (address blocks)
open WhirHonestNativeProjection (Projection data reg)
open WhirHonestNativeAllocation (equations gates)
open WhirLiftSource (original Pairs)
open WhirLiftPhysical (split)
open WhirJointSource (source offset)
open MatrixFold (Cube)
open WhirHonestNativeSources (job)
open WhirHonestNativeComparisons (br ks)
open WhirHonestNativeBanks (left right)
open NativeRootMessage (Digest)
noncomputable section

private theorem splitInj {p : ℕ} (d : ℕ) (xs : Pairs p) :
    Function.Injective (split d xs) := by
  induction d generalizing xs with
  | zero =>
    intro u v eq
    exact congrArg Prod.fst eq
  | succ d ih =>
    cases xs with
    | nil => intro u v _; cases u; cases v; rfl
    | cons x xs =>
      rintro ⟨b,u⟩ ⟨c,v⟩ eq
      have e := Prod.mk.inj (show ((split d xs u).1,(b,(split d xs u).2)) =
          ((split d xs v).1,(c,(split d xs v).2)) from eq)
      have k := Prod.mk.inj e.2
      rw [k.1,ih xs (Prod.ext e.1 k.2)]

variable {s : WhirLookupRegistration.Setup} {r : ℕ} (p : Projection s r)
    (c : WhirGkrLayout.Chain s equations gates)

private theorem transportInj {n m : ℕ} (h : n = m) :
    Function.Injective (fun w : Cube n => (h ▸ w : Cube m)) := by
  subst m; exact Function.injective_id

private theorem sourceInj : Function.Injective (source (data p).shape) := by
  intro u v eq
  have h : s.layers + 1 = 2 + p.vars := p.size.symm.trans (Nat.add_comm _ _)
  have cast : Function.Injective (fun w : Cube (s.layers+1) => (h ▸ w : Cube (2+p.vars))) := by
    exact transportInj h
  apply cast
  apply (LookupSourceFlattening.split (c := 2) (row := p.vars)).injective
  exact Prod.ext ((ExtensionQuery.nativeLanes (data p).shape.width).symm.injective
    (congrArg Prod.snd eq)) (congrArg Prod.fst eq)

theorem addressInj : Function.Injective (address p c) := by
  intro u v eq
  let sh := (data p).shape
  let q := original c (data p)
  let part := fun w => split p.depth q.toList (q.cubeEquiv (source sh w).1)
  have top := (FlatMatrixFold.index _).injective (congrArg Prod.fst eq)
  have low := congrArg (fun z => z.2.val) eq
  change (FlatMatrixFold.index _ (part u).2).val * 4 + (source sh u).2.val =
    (FlatMatrixFold.index _ (part v).2).val * 4 + (source sh v).2.val at low
  have a : (source sh u).2.val < 4 := (source sh u).2.isLt
  have b : (source sh v).2.val < 4 := (source sh v).2.isLt
  apply sourceInj p
  refine Prod.ext (q.cubeEquiv.injective (splitInj p.depth q.toList (Prod.ext top ?_))) ?_
  · apply (FlatMatrixFold.index _).injective
    exact Fin.ext (show (FlatMatrixFold.index _ (part u).2).val =
      (FlatMatrixFold.index _ (part v).2).val by omega)
  · exact Fin.ext (show (source sh u).2.val = (source sh v).2.val by omega)

theorem lowBound (u : Cube (s.layers+1)) :
    (address p c u).2.val < 2^p.depth * 4 := by
  let sh := (data p).shape
  let q := original c (data p)
  let part := split p.depth q.toList (q.cubeEquiv (source sh u).1)
  have low := (FlatMatrixFold.index _ part.2).isLt
  have size : (q.toList.take p.depth).length = p.depth := by
    erw [List.length_take,PackedSumcheckSubclaim.Query.length_toList,min_eq_left p.low]
  have h := low.trans_eq (congrArg (fun n => 2^n) size)
  have lane : (source sh u).2.val < 4 := (source sh u).2.isLt
  change (FlatMatrixFold.index _ part.2).val * 4 + (source sh u).2.val < _
  omega

def position (u : Cube (s.layers+1)) : Fin (blocks p c) × Fin (2^p.depth * 4) :=
  ((address p c u).1,⟨(address p c u).2.val,lowBound p c u⟩)

theorem positionBijective : Function.Bijective (position p c) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v eq
    have h := congrArg Prod.fst eq
    have k := congrArg (fun z => z.2.val) eq
    exact addressInj p c (Prod.ext h (Fin.ext k))
  · rw [Fintype.card_congr (FlatMatrixFold.index _),Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,blocks,List.length_drop,
      PackedSumcheckSubclaim.Query.length_toList]
    change 2^(s.layers+1) = 2^(p.vars-p.depth) * (2^p.depth * 4)
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel p.low,← p.size,pow_add]
    rfl

def linear := (Equiv.ofBijective (position p c) (positionBijective p c)).trans finProdFinEquiv

theorem linearVal (u : Cube (s.layers+1)) :
    (linear p c u).val = (address p c u).1.val * (2^p.depth*4) + (address p c u).2.val := by
  change (address p c u).2.val + (2^p.depth*4) * (address p c u).1.val = _
  exact (Nat.add_comm _ _).trans (congrArg (· + (address p c u).2.val) (Nat.mul_comm _ _))

theorem total : blocks p c * (2^p.depth*4) = 2^(s.layers+1) := by
  rw [blocks,List.length_drop,PackedSumcheckSubclaim.Query.length_toList]
  change 2^(p.vars-p.depth) * (2^p.depth * 4) = _
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel p.low,← p.size,pow_add]
  rfl

def physical := (linear p c).trans (finCongr (total p c))

theorem physicalVal (u : Cube (s.layers+1)) :
    (physical p c u).val = (address p c u).1.val * (2^p.depth*4) + (address p c u).2.val :=
  linearVal p c u

theorem widthVal (u : Cube (s.layers+1)) (d w : ℕ) (hd : p.depth = d) (hw : 2^d * 4 = w) :
    (physical p c u).val = (address p c u).1.val * w + (address p c u).2.val := by
  subst d
  subst w
  exact physicalVal p c u

variable (a : Fin 18 → Digest) (b : Fin 25 → Digest)

def rotation : Cube 21 ≃ Fin 2097152 :=
  physical (left br a) (job a b).left

def switching : Cube 11 ≃ Fin 2048 :=
  physical (right ks b) (job a b).right

theorem rotationVal (u : Cube 21) :
    (rotation a b u).val =
      (address (left br a) (job a b).left u).1.val * 262144 +
      (address (left br a) (job a b).left u).2.val :=
  widthVal (left br a) (job a b).left u 16 262144 rfl (by decide)

theorem switchingVal (u : Cube 11) :
    (switching a b u).val = (address (right ks b) (job a b).right u).2.val := by
  have h := physicalVal (right ks b) (job a b).right u
  have one : blocks (right ks b) (job a b).right = 1 := by
    rw [blocks,List.length_drop,PackedSumcheckSubclaim.Query.length_toList]
    rfl
  have lt := (address (right ks b) (job a b).right u).1.isLt.trans_eq one
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt),zero_mul,zero_add] at h
  exact h

/-- Independent coordinates for both copies of every padded rotation block. -/
def rotationOrder : Fin 2 × (Fin 1024 × Fin 1024) ≃ Cube 21 :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (rotation a b).symm

def switchingOrder : Fin 2 × Fin 1024 ≃ Cube 11 :=
  finProdFinEquiv.trans (switching a b).symm

theorem rotationOrderVal (k : Fin 2) (r j : Fin 1024) :
    (rotation a b (rotationOrder a b (k,r,j))).val =
      j.val + 1024*r.val + 1048576*k.val := by
  unfold rotationOrder
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem switchingOrderVal (k : Fin 2) (j : Fin 1024) :
    (switching a b (switchingOrder a b (k,j))).val = j.val + 1024*k.val := by
  unfold switchingOrder
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

open WhirHonestNativeSources (difference atPos nonce)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
variable (t : Trusted) (x y : Ciphertext 728)

theorem rotationCoefficient (k : Fin 2) (r j : Fin 1024) :
    let u := rotationOrder a b (k,r,j)
    let z := address (left br a) (job a b).left u
    difference t x y (z.1.val * 262144 + z.2.val) = atPos t x y (1024*r.val+j.val) := by
  dsimp only
  rw [← rotationVal,rotationOrderVal,difference,
    show (j.val + 1024*r.val + 1048576*k.val) % 1048576 = 1024*r.val+j.val by omega]

theorem switchingCoefficient (k : Fin 2) (j : Fin 1024) :
    let u := switchingOrder a b (k,j)
    let z := address (right ks b) (job a b).right u
    (if z.2.val < 2048 then nonce t x y z.2.val else 0) = nonce t x y j.val := by
  dsimp only
  rw [← switchingVal,switchingOrderVal,ite_eq_left (by omega : j.val + 1024*k.val < 2048)]
  unfold nonce
  congr 2
  exact Fin.ext (by simp)

open WhirLookupLayout (Req)
open WhirHonestNativeLookup (keys)
open WhirHonestNativeSlots (side)
open WhirHonestNativeSchema (index)

def requests : Fin 2 × Fin 9 ≃ Req (keys br) :=
  finProdFinEquiv.trans (finCongr List.length_ofFn.symm)

theorem requestSide (h : Fin 2) (l : Fin 9) :
    side (index br (requests (h,l))) = h := by
  apply Fin.ext
  change (l.val + 9*h.val)/9 = h.val
  omega

theorem requestLevel (h : Fin 2) (l : Fin 9) :
    (requests (h,l)).val % 9 = l.val := by
  change (l.val + 9*h.val)%9 = l.val
  omega

/-- Reordering these coordinates, including the two copies, preserves every lookup. -/
def rotationCells :
    (Fin 2 × Fin 9) × (Fin 2 × Fin 1024 × Fin 1024) ≃ Req (keys br) × Cube 21 :=
  Equiv.prodCongr requests (rotationOrder a b)

def switchingCells : Fin 13 × (Fin 2 × Fin 1024) ≃ Req (keys ks) × Cube 11 :=
  Equiv.prodCongr (finCongr List.length_ofFn.symm) (switchingOrder a b)

theorem rotationInput (h : Fin 2) (l : Fin 9) (k : Fin 2) (r j : Fin 1024) :
    let cell := rotationCells a b ((h,l),k,r,j)
    let z := address (left br a) (job a b).left cell.2
    cell.1.val % 9 = l.val ∧
      difference t x y (z.1.val * 262144 + z.2.val) (side (index br cell.1)) =
        atPos t x y (1024*r.val+j.val) h := by
  refine ⟨requestLevel h l,?_⟩
  exact congr (rotationCoefficient a b t x y k r j) (requestSide h l)

theorem switchingInput (l : Fin 13) (k : Fin 2) (j : Fin 1024) :
    let cell := switchingCells a b (l,k,j)
    let z := address (right ks b) (job a b).right cell.2
    cell.1.val = l.val ∧
      (if z.2.val < 2048 then nonce t x y z.2.val else 0) = nonce t x y j.val :=
  ⟨rfl,switchingCoefficient a b t x y k j⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeAddressCoverage
