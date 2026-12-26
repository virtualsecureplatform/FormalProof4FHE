import FormalProof4FHE.LWE.GSWOneCircularNativeBlockLimited

/-! # Disclosing all but one middle bit of each selected word -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Restriction (join masks Masks joined)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeNoisy (Fits Efficient slice shift average separated fixed)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Δ" => NativePad.base k
local notation "R" => ZMod (base k)
local notation "V" => Fin (dimension k) → ZMod (base k)

local notation "RawTest" => NativeNoisy.Test k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
open LeftoverHash (binarySubsetSum)
open NativeDouble (free)

open Tangent.Clique.Direct.Reorder.Block (cubic)
open NativeHold (advantageAt Index)

def evenWord (z : R) : R :=
  ↑(z.val % Δ + Δ * (2 * ((top k z).val / 2)))

def clean (T : Cells) (h : V) : V := fun j ↦
  if j ∈ T then evenWord k (h j) else h j

def cut (T : Cells) (F : RawTest) : RawTest :=
  fun p ↦ F (p.1,p.2.1,clean k T p.2.2)

theorem clean_eq (T : Cells) (h h' : V) (he : visible k T h h') :
    clean k T h = clean k T h' := by
  funext j
  have hj := he j
  by_cases hm : j ∈ T
  · rw [ite_eq_left hm] at hj
    simp only [clean,ite_eq_left hm,evenWord,hj.1,hj.2]
  simpa only [clean,ite_eq_right hm] using hj

theorem cut_fits (T : Cells) (F : RawTest) (r : ℕ) (hf : Fits k F r) :
    Fits k (cut k T F) r := fun C h ↦ hf C (clean k T h)

theorem cut_reads (T I : Cells) (hs : T ⊆ I) (F : RawTest) {d : ℕ}
    (he : Enough k d T.card) : Reads k d 1 I (cut k T F) := by
  refine ⟨fun _ _ ↦ T,fun _ _ ↦ hs,fun _ _ ↦ he,fun _ _ _ _ ↦ rfl,?_⟩
  intro C h
  refine ⟨{row k (slice k F C (clean k T h))},by simp,fun h' hv ↦ ?_⟩
  rw [Finset.mem_singleton,clean_eq k T h h' hv]
  rfl

theorem cut_none (F : RawTest) : cut k ∅ F = F := by
  have he (h : V) : clean k ∅ h = h := by funext j; simp [clean]
  funext p
  simp [cut,he]

def need := 2 * (k+1)^3 + 3 * (k+1)^2

theorem need_enough : Enough k (cubic k) (need k) := by
  unfold Enough cubic need
  rw [Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,by nlinarith [Nat.zero_le (k^4),Nat.zero_le (k^3),Nat.zero_le (k^2)]⟩

theorem inverse_square (hk : 1 ≤ k) : (k+1)^2 * need k ≤ 2*N := by
  rw [dim_formula,need]
  nlinarith [Nat.mul_le_mul_right ((k+1)^4) (show 3 ≤ 2*(k+1) by omega)]

theorem need_lt (hk : 1 ≤ k) : need k < N := by
  have ht := Nat.mul_le_mul_right (need k) (show 4 ≤ (k+1)^2 by nlinarith)
  have hp : 0 < need k := by unfold need; positivity
  have := inverse_square k hk
  omega

def first (i : Pos) : Cells :=
  Interaction.inside (S := Finset.univ.erase i) (Nat.min_le_right (need k) _)

theorem first_size (i : Pos) (hk : 1 ≤ k) : (first k i).card = need k := by
  rw [first,Interaction.inside_card,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,min_eq_left]
  have := need_lt k hk
  omega

theorem first_subset (i : Pos) : first k i ⊆ Finset.univ.erase i :=
  Interaction.inside_sub _

theorem first_secure (hl : Hard cubic) (P : Polynomial ℕ) (F : ∀ i, NativeNoisy.Test i)
    (hf : Efficient F P) (j : Index) :
    negligible (fun i ↦ ENNReal.ofReal (advantageAt i (j i) (cut i (first i (j i)) (F i)))) := by
  apply challenge_secure cubic hl P 1 _ (fun i ↦ cut_fits i _ _ _ (hf i))
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [Polynomial.eval_one]
  exact cut_reads i _ _ (first_subset i (j i)) _ (by rw [first_size i _ hi]; exact need_enough i)

def Stored (T : ∀ k, Fin (dimension k) → Finset (Fin (dimension k))) :=
  ∀ (P : Polynomial ℕ) (d : ∀ k, ViewObserver k), Small d P → ∀ j : Index,
    negligible (fun k ↦ ENNReal.ofReal
      (advantageAt k (j k) (cut k (T k (j k)) (test k (d k)))))

theorem stored_secure (hl : Hard cubic) : Stored first :=
  fun P d hd ↦ first_secure hl _ _ (NativeNoisy.test_efficient P d hd)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Stored (fun _ _ ↦ ∅) := by
  rw [Stored,NativeHold.circular_iff_fresh hl]
  simp only [cut_none]

end FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
