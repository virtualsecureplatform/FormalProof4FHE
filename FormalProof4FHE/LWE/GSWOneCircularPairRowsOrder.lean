import FormalProof4FHE.LWE.GSWOneCircularPanelBlockSecurity

/-! # Keeping the two orientations of each unordered pair together -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairRows
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open Pivotal (mass Active initial earlier origin budget)
open Pivotal (shifted)
open NativeSparse (Random Tree)
open RowColumn (rate change Flat)
open NativeHints (Label restore)
open NativeHints (address reference baseLevel expose)
open PanelBlock (board mix prior allowance)

/-! ## Sorting the high product columns by their common reference -/

section

variable (k : ℕ)

local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)

local notation "Rows" => Finset (Fin (dimension k))

noncomputable def key (U : Rows) (c : Col) :=
  match address k c with
  | none => 0
  | some a => if a.1 ∈ U ∧ a.2.1 ∈ U then
      (reference k a.1 a.2.1).val + 1 else 0

noncomputable def order (U : Rows) := Tuple.sort (key k U)

theorem key_eq (U : Rows) {c : Col} {i j : I} {b : Fin Wg} (h : Active k c i j b) :
    key k U c = if i ∈ U ∧ j ∈ U then (reference k i j).val + 1 else 0 := by
  unfold key
  rw [h.1,NativeHints.address_pair]

theorem internal_iff (U : Rows) {c : Col} {i j : I} {b : Fin Wg} (h : Active k c i j b) :
    PanelBlock.internal k U c ↔ i ∈ U ∧ j ∈ U := by
  constructor
  · rintro ⟨u,v,r,h',hu,hv⟩
    have he := congrArg (address k) (h'.1.symm.trans h.1)
    rw [NativeHints.address_pair,NativeHints.address_pair] at he
    obtain ⟨rfl,he'⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨rfl,_⟩ := Prod.mk.inj he'
    exact ⟨hu,hv⟩
  exact fun hp ↦ ⟨i,j,b,h,hp⟩

theorem ordered (U : Rows) {c d : Col}
    (h : ((order k U).symm d).val ≤ ((order k U).symm c).val) :
    key k U d ≤ key k U c := by
  have he := Tuple.monotone_sort (key k U)
    (show (order k U).symm d ≤ (order k U).symm c from h)
  simpa only [Function.comp_apply,order,Equiv.apply_symm_apply] using he

theorem strictly (U : Rows) {c d : Col} (h : key k U d ≠ key k U c) :
    ((order k U).symm d).val < ((order k U).symm c).val ↔ key k U d < key k U c := by
  constructor
  · exact fun ht ↦ lt_of_le_of_ne (ordered k U ht.le) h
  intro ht
  exact lt_of_not_ge fun hn ↦ ht.not_ge (ordered k U hn)

theorem endpoint {u v i j : I} (h : reference k u v = reference k i j) :
    i = u ∨ i = v := by
  unfold NativeHints.reference at h
  have he := congrArg (address k) h
  rw [NativeHints.address_pair,NativeHints.address_pair] at he
  have h₁ := (Prod.mk.inj (Option.some.inj he)).1
  have h₂ := (Prod.mk.inj (Prod.mk.inj (Option.some.inj he)).2).1
  rcases le_total i j with hi|hi
  · rw [min_eq_left hi] at h₁
    rw [← h₁]
    exact min_choice _ _
  rw [max_eq_left hi] at h₂
  rw [← h₂]
  exact max_choice _ _

theorem distinct (U : Rows) {c d : Col} {i j : I} {b : Fin Wg}
    (h : Active k c i j b) (hd : PanelBlock.internal k (U.erase i) d) :
    key k U d ≠ key k U c := by
  obtain ⟨u,v,r,h',hu,hv⟩ := hd
  obtain ⟨hui,hu'⟩ := Finset.mem_erase.mp hu
  obtain ⟨hvi,hv'⟩ := Finset.mem_erase.mp hv
  rw [key_eq k U h',key_eq k U h,ite_eq_left (And.intro hu' hv')]
  split
  · intro he
    exact (endpoint k (Fin.ext (Nat.succ.inj he))).elim (Ne.symm hui) (Ne.symm hvi)
  omega

end

/-! ## Factoring each earlier row through one bit per unordered pair -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Y" => Affine.Body k
local notation "T" => (@Finset.univ (Fin (dimension k)) _)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)

local notation "high" => NativeHints.upperPart k Finset.univ

local notation "Rows" => Finset (Fin (dimension k))

local notation "Pairs" => Fin (dimension k) → Fin (dimension k) → Bool

/-- Only the bit at (min i j, max i j) is used, for distinct i,j in U. -/
def choose (r : Pairs) (d : Col) : Bool :=
  match address k d with
  | none => false
  | some a => r (min a.1 a.2.1) (max a.1 a.2.1)

noncomputable def paint (U : Rows) (r : Pairs) : Y := fun d ↦
  if PanelBlock.internal k U d ∧ choose k r d then high (fun _ ↦ true) d else 0

noncomputable def flags (U : Rows) (c : Col) (i : I) (s : Ks) : Pairs :=
  fun a b ↦ decide (a ∈ U.erase i ∧ b ∈ U.erase i ∧ s a = true ∧ s b = true ∧
    (reference k a b).val + 1 < key k U c)

theorem choice (r : Pairs) {d : Col} {u v : I} {a : Fin Wg}
    (h : Active k d u v a) : choose k r d = r (min u v) (max u v) := by
  unfold choose
  rw [h.1,NativeHints.address_pair]

theorem flag (U : Rows) (c : Col) (i : I) (s : Ks) {d : Col} {u v : I} {a : Fin Wg}
    (h : Active k d u v a) :
    choose k (flags k U c i s) d = true ↔
      u ∈ U.erase i ∧ v ∈ U.erase i ∧ s u = true ∧ s v = true ∧
        (reference k u v).val + 1 < key k U c := by
  rw [choice k _ h,flags,decide_eq_true_eq]
  rcases le_total u v with hu|hu
  · rw [min_eq_left hu,max_eq_right hu]
  have he : reference k v u = reference k u v := by
    rw [NativeHints.reference,NativeHints.reference,min_comm v u,max_comm v u]
  rw [min_eq_right hu,max_eq_left hu,he]
  tauto

theorem factor (U : Rows) {c : Col} {i j : I} {b : Fin Wg}
    (h : Active k c i j b) (s : Ks) :
    prior k (order k U) c (U.erase i) s = paint k U (flags k U c i s) := by
  funext d
  rw [PanelBlock.prior,paint]
  by_cases hd : PanelBlock.internal k (U.erase i) d
  · have he := strictly k U (distinct k U h hd)
    simp only [ite_eq_left hd,earlier,Pivotal.initial,he]
    obtain ⟨u,v,a,ha,hu,hv⟩ := hd
    have hu' := (Finset.mem_erase.mp hu).2
    have hv' := (Finset.mem_erase.mp hv).2
    have hf : PanelBlock.internal k U d := ⟨u,v,a,ha,hu',hv'⟩
    simp only [key_eq k U ha,ite_eq_left (And.intro hu' hv'),flag k U c i s ha]
    simp only [hf,hu,hv,true_and]
    simp only [ha.1,NativeHints.upper_pair k T _ u v a
      (Finset.mem_univ _) (Finset.mem_univ _) ha.2.1,ha.2.2]
    cases h₁ : s u <;> cases h₂ : s v <;> simp
  rw [ite_eq_right hd]
  refine (ite_eq_right ?_).symm
  rintro ⟨⟨u,v,a,ha,_,_⟩,hf⟩
  have ht := (flag k U c i s ha).mp hf
  exact hd ⟨u,v,a,ha,ht.1,ht.2.1⟩

theorem blank (U : Rows) {c : Col} {i j : I} {b : Fin Wg}
    (h : Active k c i j b) (hu : ¬(i ∈ U ∧ j ∈ U)) (s : Ks) :
    prior k (order k U) c (U.erase i) s = 0 := by
  rw [factor k U h]
  funext d
  rw [paint,Pi.zero_apply]
  refine ite_eq_right ?_
  rintro ⟨⟨u,v,a,ha,_,_⟩,hf⟩
  have ht := ((flag k U c i s ha).mp hf).2.2.2.2
  rw [key_eq k U h,ite_eq_right hu] at ht
  exact (Nat.not_lt_zero _ ht)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRows
