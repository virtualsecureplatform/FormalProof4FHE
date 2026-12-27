import FormalProof4FHE.LWE.GSWOneCircularGridExposurePairs

/-! # Adjusted responses and exact recovery of one more level -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridExposure

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)
open UpperClass (fiber phase)
open ParityGrid (Layout through)
open GridMoments (table supportAt layer)
open NativeHints (expose)
open NativeCarry (shift)

/-! ## One more low bit on adjusted responses -/

section

variable (k : ℕ)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "Word" => Finset (Fin t)
local notation "Pair" => Pos → Pos → Q
local notation "hClass" => group k (fiber k ι l) (phase k)

theorem upper {v : Y} (hv : v ∈ hClass) (b : Dig) (hb : cutoff k ≤ b.val) :
    ∃ (M : Word → ℤ) (E : Pair), ∀ i j,
      v (levelRow k (i,j.succ) b) =
        -((2:Q)^b.val) * (2 * (2^a * ((layer (a+2) M (supportAt ι i j) : Q) + 2 * E i j))) := by
  obtain ⟨M,_,_,_,h⟩ := form k ι l hv
  choose E he using digit k ι l M
  refine ⟨M,E,fun i j ↦ ?_⟩
  rw [h,← he]
  by_cases hij : i = j
  · subst j
    have hm : (supportAt ι i i).card ≤ a+2 := by simp [self]
    rw [GridMoments.affine_pair ι l M hm,Int.cast_zero,mul_zero,ite_self]
  exact ite_eq_left (show relevant k allBits (i,j,b) from
    ⟨Finset.mem_univ _,Finset.mem_univ _,hij,hb⟩)

abbrev entry (u : Y) (i j : Pos) (b : Dig) : Q := u (levelRow k (i,j.succ) b)

noncomputable def adjusted (u : Y) (i j : Pos) (b : Dig) : Q :=
  entry k u i j b - ∑ T ∈ (supportAt ι i j).powersetCard (a+3),
    entry k u (pivot ι T).1 (pivot ι T).2 b

theorem add_adjusted (u v : Y) (i j : Pos) (b : Dig) :
    adjusted k ι (u+v) i j b = adjusted k ι u i j b + adjusted k ι v i j b := by
  have he (i j : Pos) : entry k (u+v) i j b = entry k u i j b + entry k v i j b := rfl
  simp only [adjusted,he,Finset.sum_add_distrib]
  ring

theorem residual {v : Y} (hv : v ∈ hClass) (i j : Pos) (b : Dig) :
    ∃ e : Q, adjusted k ι v i j b = -((2:Q)^b.val) * (2 * (2^(a+1) * e)) := by
  by_cases hb : cutoff k ≤ b.val
  · obtain ⟨M,E,h⟩ := upper k ι l hv b hb
    refine ⟨E i j - ∑ T ∈ (supportAt ι i j).powersetCard (a+3),
      E (pivot ι T).1 (pivot ι T).2,?_⟩
    simp only [adjusted,entry,h,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [sum_layer ι M (supportAt ι i j),Int.cast_sum]
    ring
  obtain ⟨M,_,_,_,h⟩ := form k ι l hv
  have he (i j : Pos) : entry k v i j b = 0 := by
    rw [entry,h]
    exact ite_eq_right (fun ht ↦ hb ht.2.2.2)
  exact ⟨0,by simp [adjusted,he]⟩

noncomputable def longer (u : Y) (i j : Pos) (b : Dig) :=
  (adjusted k ι u i j b).val % 2^(b.val+a+2)

theorem longer_add {v : Y} (hv : v ∈ hClass) (u : Y) :
    longer k ι (u+v) = longer k ι u := by
  funext i j b
  obtain ⟨e,he⟩ := residual k ι l hv i j b
  rw [longer,longer,add_adjusted,he]
  rw [show b.val+a+2 = b.val+(a+1)+1 by omega]
  exact ParityGrid.low k b _ _

end

/-! ## A single extra bit per subset on the next level -/

section

theorem rebuild {x y p : ℕ} (hx : x < 2*p) (hy : y < 2*p)
    (he : x % p = y % p) (hh : decide (p ≤ x) = decide (p ≤ y)) : x = y := by
  have h : p ≤ x ↔ p ≤ y := by simpa using hh
  by_cases ha : p ≤ x
  · have hb := h.mp ha
    rw [Nat.mod_eq_sub_mod ha,Nat.mod_eq_sub_mod hb,Nat.mod_eq_of_lt (show x-p < p by omega),
      Nat.mod_eq_of_lt (show y-p < p by omega)] at he
    omega
  rwa [Nat.mod_eq_of_lt (show x < p by omega),Nat.mod_eq_of_lt (show y < p by omega)] at he

section

variable (k : ℕ)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))
local notation "Word" => Finset (Fin t)

noncomputable def extra (u : Y) (b : Dig) (T : Word) : Bool :=
  decide (2^(b.val+a+1) ≤ (entry k u (pivot ι T).1 (pivot ι T).2 b).val)

theorem top (u : Y) (i j : Pos) (b : Dig) (h : width k ≤ b.val+a+2) :
    longer k ι u i j b = (adjusted k ι u i j b).val := by
  apply Nat.mod_eq_of_lt
  have hw : modulus k ≤ 2^(b.val+a+2) := by
    exact (show modulus k = 2^width k by unfold modulus; rfl).le.trans
      (Nat.pow_le_pow_right (by decide) h)
  exact (ZMod.val_lt _).trans_le hw

theorem same {u v : Y} (h : through k a u = through k a v)
    (b : Dig) (hw : width k ≤ b.val+a+2) (T : Word) (he : extra k ι u b T = extra k ι v b T) :
    entry k u (pivot ι T).1 (pivot ι T).2 b = entry k v (pivot ι T).1 (pivot ι T).2 b := by
  have lt (x : Q) : x.val < 2*2^(b.val+a+1) := by
    apply (ZMod.val_lt x).trans_le
    rw [← pow_succ']
    exact (show modulus k = 2^width k by unfold modulus; rfl).le.trans
      (Nat.pow_le_pow_right (by decide) hw)
  apply ZMod.val_injective
  exact rebuild (lt _) (lt _)
    (congrFun (congrFun (congrFun h (pivot ι T).1) (pivot ι T).2) b) he

/-- Knowing the next digit at the fixed pairs suffices to recover
all pair responses at this level. -/
theorem reconstruct {u v : Y} (h : through k a u = through k a v)
    (hd : longer k ι u = longer k ι v) (b : Dig) (hw : width k ≤ b.val+a+2)
    (he : ∀ T : Word, T.card = a+3 → extra k ι u b T = extra k ι v b T) (i j : Pos) :
    entry k u i j b = entry k v i j b := by
  have ha : adjusted k ι u i j b = adjusted k ι v i j b := by
    apply ZMod.val_injective
    rw [← top k ι u i j b hw,← top k ι v i j b hw,hd]
  have hs : (∑ T ∈ (supportAt ι i j).powersetCard (a+3), entry k u (pivot ι T).1 (pivot ι T).2 b)
      = ∑ T ∈ (supportAt ι i j).powersetCard (a+3), entry k v (pivot ι T).1 (pivot ι T).2 b :=
    Finset.sum_congr rfl fun T ht ↦ same k ι h b hw T (he T (Finset.mem_powersetCard.mp ht).2)
  rw [adjusted,adjusted,hs] at ha
  exact sub_left_inj.mp ha

end

end

end FormalProof4FHE.LWE.GSWOneCircular.GridExposure
