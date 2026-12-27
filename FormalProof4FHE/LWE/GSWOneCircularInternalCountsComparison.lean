import FormalProof4FHE.LWE.GSWOneCircularPublicSplitSecurity

/-! # Keeping only high off-diagonal pairs within a set -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.InternalCounts

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

/-! ## Only upper off-diagonal pairs within a chosen set -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cols" => Fin (count k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

local notation "set" => Finset (Fin (dimension k))

def active (T : set) (c : Cols) : Bool :=
  match address k c with
  | none => false
  | some p => decide (relevant k T p)

theorem active_pair (T : set) (i j : Pos) (b : Dig) :
    active k T (levelRow k (i,j.succ) b) = true ↔
      i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ cutoff k ≤ b.val := by
  simp [active,NativeHints.address_pair,relevant]

theorem disjoint (T : set) (s : Ks) (c : Cols) :
    (active k T c = true → body k T s c = 0) ∧
      (active k T c = false → upperPart k T s c = 0) := by
  refine NativeCarry.each k (P := fun j ↦ (active k T j = true → body k T s j = 0) ∧
    (active k T j = false → upperPart k T s j = 0)) ?_ ?_ c
  · intro i
    simp [active,NativeHints.address_public,NativeHints.upper_public]
  rintro ⟨i,j⟩ b
  cases j using Fin.cases with
  | zero =>
    have hh : ¬NativeHints.internal k T (i,0) := by simp [NativeHints.internal]
    simp [active,NativeHints.address_body,NativeHints.upper_elsewhere k _ _ _ _ hh]
  | succ j =>
    by_cases h : i ∈ T ∧ j ∈ T ∧ i ≠ j
    · obtain ⟨hi,hj,hn⟩ := h
      have hh : NativeHints.internal k T (i,j.succ) := by simp [NativeHints.internal,hi,hj,hn]
      refine ⟨fun _ ↦ NativeHints.level_zero k _ _ _ _ hh,fun hz ↦ ?_⟩
      rw [NativeHints.upper_pair k T s i j b hi hj hn]
      exact ite_eq_right fun ht ↦ Bool.noConfusion
        (((active_pair k T i j b).mpr ⟨hi,hj,hn,ht.1⟩).symm.trans hz)
    have hh : ¬ NativeHints.internal k T (i,j.succ) := by simpa [NativeHints.internal] using h
    refine ⟨fun ha ↦ ?_,fun _ ↦ NativeHints.upper_elsewhere k _ _ _ _ hh⟩
    obtain ⟨hi,hj,hn,_⟩ := (active_pair k T i j b).mp ha
    exact False.elim (h ⟨hi,hj,hn⟩)

theorem merge (T : set) (s : Ks) :
    mix k (active k T) (upperPart k T s) (body k T s) = body k T s + upperPart k T s ∧
    mix k (active k T) 0 (body k T s) = body k T s := by
  constructor <;> funext c <;> obtain ⟨h,g⟩ := disjoint k T s c <;>
    cases he : active k T c <;> simp_all [NativeAux.mix]

end

end

/-! ## Eliminating the exterior, diagonal, public and lower columns -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "adj" => observeBody k
local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

local notation "set" => Finset (Fin (dimension k))

def sample (s : Ks) (u : Y) := translated k s (0,u)

def reader (T : set) (D : offer) (s : Ks) (u : Y) : offer :=
  fun y ↦ sample k s u >>= combined k (active k T) D y

theorem reader_bound (T : set) {g : ℕ} {D : offer} (hD : Mixture wire D g) (s : Ks) (u : Y) :
    Mixture wire (reader k T D s u) g := by
  apply JointCompression.mixture (sample k s u) (D :=
    fun x y ↦ combined k (active k T) D y x)
  intro x
  have hh : (fun y ↦ combined k (active k T) D y x) =
      combined k (fun j ↦ !(active k T j)) D x := by
    funext y
    simp only [NativeAux.combined,NativeAux.combine_flip k (active k T) y x]
  rw [hh]
  exact (NativeAux.combined_small k _ _ hD).1 x

theorem at_key (T : set) (D : offer) (s : Ks) (u : Y) :
    score (translated k s (adjust k T (record k T s))) (reader k T D s u) =
      adj D s (mix k (active k T) u (body k T s)) := by
  rw [← NativeHints.proxy_body]
  exact NativeAux.pair_law k _ _ _ _ _

def closeAt (T : set) (d : ℕ) (D : offer) (δ : ℝ) :=
  ∀ (C : mat d) (V : Label k T → im d → View),
    (𝔼 s, |score (sample k s (upperPart k T s))
        (combined k (active k T) D (V (record k T s) (BinaryAux.code C s))) -
      score (sample k s 0)
        (combined k (active k T) D (V (record k T s) (BinaryAux.code C s)))|) ≤ δ

theorem compress {d g : ℕ} {D : offer} {ε δ : ℝ}
    (h : Close k d g ε) (hD : Mixture wire D g)
    (T : set) (ht : closeAt k T d D δ) :
    (𝔼 s, |adj D s (body k T s + upperPart k T s) - adj D s (body k T s)|) ≤
      (ε+ε) + δ := by
  have hh := JointCompression.compress k h (fun _ : Ks ↦ 1/Keys)
    (fun _ ↦ by positivity) id (fun s ↦ adjust k T (record k T s))
    (fun s ↦ reader k T D s (upperPart k T s)) (fun s ↦ reader k T D s 0)
    (fun s ↦ reader_bound k T hD s _) (fun s ↦ reader_bound k T hD s _) (δ := δ)
  have hold : (∑ _s : Ks, (1/Keys)) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ (by positivity)]
  rw [JointCompression.gap,PublicSplit.weight,hold,one_mul] at hh
  simp only [id_eq,at_key,fun s ↦ (merge k T s).1,fun s ↦ (merge k T s).2] at hh
  apply hh
  intro C V
  rw [JointCompression.selected,PublicSplit.weight]
  exact ht C (fun l u ↦ save (V u + adjust k T l))

end

end FormalProof4FHE.LWE.GSWOneCircular.InternalCounts
