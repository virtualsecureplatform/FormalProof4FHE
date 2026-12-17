module
public import FormalProof4FHE.HasteBoots.WhirVirtualNTT
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSources

@[expose] public section
/-! Role zero, width four. Physical row boundaries in the 41-table registry:
16 digits, product, four accumulators, two inputs, 16 keys and two flags. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePhysical
open NativeFields (Goldilocks)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext Acc)
open WhirHonestNativeSources (delta start difference controls)
open WhirHonestNativeSlots (rotation)
open WhirJointSource (Values)
open NativeBlindRotation (externalProduct)
noncomputable section

def sizes (i : Fin 41) : ℕ :=
  if i.val < 16 ∨ (21 ≤ i.val ∧ i.val < 23) ∨ 39 ≤ i.val then 3 else 6

theorem total : ∑ i : Fin 41, sizes i = 186 := by
  rw [← List.sum_ofFn]
  decide

def base (i : Fin 18) : ℕ := if i.val < 16 then 3*i.val else 180+3*(i.val-16)

def route (i : Fin 18) (j : Fin 8) : Option (Fin 186) :=
  if h : j.val%4 < 3 then some ⟨base i+j.val%4,by unfold base; split <;> omega⟩
  else none

variable (t : Trusted) (x y : Ciphertext 728)

def before (i : Fin 728) : Acc 1024 :=
  if i.val = 0 then start x y else (WhirPbsHonest.trace 8 (controls t x y)
    (start x y) (i.val-1)).2

def product (i : Fin 728) : Acc 1024 :=
  externalProduct 8 (t.key.blind i) (delta t x y i.val)

def accumulator (i : Fin 728) (j : Fin 5) : Acc 1024 :=
  let a := before t x y i
  let d := delta t x y i.val
  let e := product t x y i
  ![e,a,d+a,d,a+e] j

def full (data : Fin 728 → Acc 1024) (row k : ℕ) : Goldilocks :=
  let pos := row%3 * 262144 + k
  if h : pos < 745472 then
    data ⟨pos/1024,by omega⟩ (decide (3 ≤ row)) ⟨pos%1024,by omega⟩
  else 0

def src (j k : ℕ) := rotation (difference t x y (j*262144+k))

def ntt (a : Fin 1024 → Goldilocks) (i : Fin 1024) : Goldilocks :=
  ∑ j : Fin 1024, a j * NTTButterfly.nodes 10 (455906449640507599 : Goldilocks) i ^ j.val

theorem transformed (a : Fin 1024 → Goldilocks) (i : Fin 1024)
    (tab : ConcreteNTTGoldTable.Table) (built : ConcreteNTTGoldTable.newTable 10 = .created tab) :
    WhirVirtualNTT.embed (ntt a i) =
      WhirVirtualNTT.forward (l := 10) tab (WhirVirtualNTT.embed ∘ a) i := by
  have eq := (ConcreteNTTGoldTable.calibrated_root_words tab).2.2 built
  simp only [ntt,map_sum,map_mul,map_pow,WhirVirtualNTT.forward,Function.comp_apply,
    WhirVirtualNTT.node,eq,Nat.cast_ofNat]
  rfl

def keyRow (j : ℕ) :=
  let l := j/6
  full (fun u h => ntt (t.key.blind u (decide (8 ≤ l)) ⟨l%8,by omega⟩ h)) (j%6)

def rows (i : Fin 186) (k : ℕ) : Goldilocks :=
  if h : i.val < 48 then
    src t x y (i.val%3) k ⟨i.val/3,by omega⟩
  else if h' : i.val < 78 then
    full (fun u => accumulator t x y u ⟨(i.val-48)/6,by omega⟩) ((i.val-48)%6) k
  else if h'' : i.val < 84 then
    difference t x y (i.val%3*262144+k) ⟨(i.val-78)/3,by omega⟩
  else if _h''' : i.val < 180 then
    keyRow t (i.val-84) k
  else src t x y (i.val%3) k ⟨16+(i.val-180)/3,by omega⟩

theorem at_row (i : Fin 18) (j : Fin 3) (k : ℕ) :
    rows t x y ⟨base i+j.val,by unfold base; split <;> omega⟩ k = src t x y j.val k i := by
  unfold rows
  dsimp only
  by_cases h : i.val < 16
  · have a : base i+j.val < 48 := by unfold base; split <;> omega
    rw [dite_eq_left a,show (base i+j.val)%3 = j.val by unfold base; split <;> omega]
    exact congrArg _ (Fin.ext (by dsimp; unfold base; split <;> omega))
  · have a : 180 ≤ base i+j.val := by unfold base; split <;> omega
    rw [dite_eq_right (by omega),dite_eq_right (by omega),dite_eq_right (by omega),
      dite_eq_right (by omega),show (base i+j.val)%3 = j.val by unfold base; split <;> omega]
    exact congrArg _ (Fin.ext (by dsimp; unfold base; split <;> omega))

theorem zero (i : Fin 18) : rotation 0 i = 0 := by
  unfold rotation
  split <;> simp [WhirHonestNativeDigits.digit,WhirHonestNativeDigits.flag]

theorem packed (i : Fin 18) (j : Fin 8) (k : Fin (2^18)) :
    WhirHonestPointers.get (rows t x y)
      ((route i j).map (fun z => (z,k))) = src t x y j.val k.val i := by
  have same : src t x y j.val k.val = src t x y (j.val%4) k.val := by
    unfold src difference
    rw [show (j.val*262144+k.val)%1048576 =
      (j.val%4*262144+k.val)%1048576 by omega]
  rw [same]
  unfold route
  split
  · rename_i h
    exact at_row t x y i ⟨j.val%4,h⟩ k.val
  · rename_i h
    have small : k.val < 262144 := k.isLt
    have pad := WhirHonestNativeSources.padding t x y
      ⟨j.val%4*262144+k.val,by omega⟩ (by dsimp; omega)
    unfold src
    dsimp only at pad
    rw [pad,zero]
    rfl

open WhirHonestNativeSources (brWords ksWords Bound job)
open WhirHonestNativePacked (Storage blocks stageFrom stage)
open WhirHonestNativeBanks (left right)
open WhirHonestNativeComparisons (br ks)
open WhirHonestNativeSchema (blind switchBank blind_member switch_member)
open NativeRootMessage (Digest)
open WhirOtp (Memory)

variable (a : Fin 18 → Digest) (b : Fin 25 → Digest)

theorem height : blocks (left br a) (job a b).left = 8 := by
  rw [blocks,List.length_drop,PackedSumcheckSubclaim.Query.length_toList]
  rfl

def storage : Storage (left br a) (job a b).left (brWords t x y a b) :=
  ⟨rows t x y,fun i j => route i (j.cast (height a b)),
    fun i j k => packed t x y i (j.cast (height a b)) k⟩

def recipe (c : WhirHonestNativeConfig.Context) (h : Bound t x y a b)
    (memory first second : Memory) : WhirHonestNativeSeed.Recipe :=
  let l := stageFrom (left br a) (job a b).left (blind a).columns
    (brWords t x y a b) (storage t x y a b) h.rotation (fun _ _ => blind_member a _)
  let r := stage (right ks b) (job a b).right (switchBank b).columns
    (ksWords t x y a b) h.switching (fun _ _ => switch_member b _)
  WhirHonestNativeConfig.build c (blind a) (switchBank b) l r memory first second

end
end FormalProof4FHE.HasteBoots.WhirHonestNativePhysical
