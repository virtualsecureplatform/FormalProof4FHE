import FormalProof4FHE.LWE.GSWOneCircularPrecisionBudgetBatch

/-! # Pair counts from the mask bits used by a stored observer -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionGates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open NativeBlock (Price Apart Consistent shortfall)
open NativeInterior (outside outside_fixed outside_offset tagged)
open NativeMeasure (law real_law zero_law)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates (independent)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open Switch.Slice (whole)
open PrecisionBudget (Uses Thin limit)
open NativeParity (offset offset_run)
open NativePublic (run)
open NativePatch (patch)
open StoredParity.Circuit.Correction

/-! ## Counting distinct mask bits at each unordered pair -/

section

variable {q n w b : ℕ} [NeZero q]
abbrev Positions (n w : ℕ) := Finset (Triangle.Index n × Fin w × Fin n)
local notation "SetP" => Positions n w

def atPair (V : SetP) (u : Triangle.Index n) : Finset (Fin w × Fin n) :=
  Finset.univ.filter fun i ↦ (u,i) ∈ V

def heavy (V : SetP) (b : ℕ) :=
  Finset.univ.filter fun u ↦ b ≤ (atPair V u).card

theorem count_heavy (V : SetP) (b : ℕ) : (heavy V b).card * b ≤ V.card := by
  have he (u : Triangle.Index n) :
      (atPair V u).card = (V.filter (fun z ↦ z.1 = u)).card := by
    refine Finset.card_bij (fun i _ ↦ (u,i)) ?_ ?_ ?_
    · simp [atPair]
    · simp
    · rintro ⟨v,i⟩ h
      simp [atPair] at h ⊢
      grind
  calc
    _ = ∑ _ ∈ heavy V b, b := by simp
    _ ≤ ∑ u ∈ heavy V b, (atPair V u).card :=
      Finset.sum_le_sum fun _ h ↦ (Finset.mem_filter.mp h).2
    _ ≤ ∑ u, (atPair V u).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
    _ = _ := by
      simpa only [he,Finset.sum_const,smul_eq_mul,mul_one] using
        (Finset.sum_fiberwise V Prod.fst (fun _ ↦ (1:ℕ)))

variable (g : GSWGadget.Parameters q) (p : ℕ)
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "View" => StoredView g n p

def reads (f : View → Bool) (V : SetP) : Prop :=
  ∀ c u z, Switch.tag g p (whole n) c = some (u,z) →
    ∀ X Y : Raw, X.2 = Y.2 →
    (∀ i j, j ≠ c → X.1 i j = Y.1 i j) →
    (∀ l i, (u,l,i) ∈ V → (X.1 i c).val.testBit l.val = (Y.1 i c).val.testBit l.val) →
    f (storeTranscript g X) = f (storeTranscript g Y)

theorem wire {f : View → Bool} (hf : f ∈ stored g p n w) :
    ∃ V : SetP, V.card ≤ 1 ∧ reads g p f V := by
  obtain ⟨_,⟨⟨i,j,l⟩,rfl⟩,rfl⟩ := hf
  cases i with
  | none =>
    refine ⟨∅,by simp,?_⟩
    intro c u z hc X Y hy _ _
    simp [bit,readView_storeTranscript,hy]
  | some i =>
    let V : SetP := match Switch.tag g p (whole n) j with
      | none => ∅
      | some (u,_) => {(u,l,i)}
    refine ⟨V,?_,?_⟩
    · unfold V
      split <;> simp
    intro c u z hc X Y _ hq hv
    by_cases hj : j = c
    · subst j
      have hh := hv l i (by simp [V,hc])
      simp only [Function.comp_apply,bit,readView_storeTranscript,word,BitVec.getLsbD_ofNat,hh]
    simp [bit,readView_storeTranscript,hq i j hj]

theorem footprint {f : View → Bool} (hf : Builds (stored g p n w) {f} b) :
    ∃ V : SetP, V.card ≤ b+1 ∧ reads g p f V := by
  obtain ⟨A,ha,la,da⟩ := Switch.Slice.Partial.Graph.Gates.inputs_used hf {f} (by simp)
  choose! B hb hr using (fun v (h : v ∈ A) ↦ wire g p (w := w) (f := v) (ha h))
  refine ⟨A.biUnion B,?_,?_⟩
  · refine (Finset.card_biUnion_le (s := A) (t := B)).trans ((Finset.sum_le_sum hb).trans ?_)
    simpa [add_comm] using la
  intro c u z hc X Y hy hq hv
  refine da _ _ (fun v ha ↦ hr v ha c u z hc X Y hy hq ?_) f (by simp)
  exact fun l i hl ↦ hv l i (Finset.mem_biUnion.mpr ⟨v,ha,hl⟩)

end

/-! ## Finding a block where every changed column has few read bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Pos" => Fin (dimension k)
local notation "view" => StoredParity.Circuit.View k
local notation "Label" => Switch.tag (native k) (publicSamples k) (whole (dimension k))
local notation "VSet" => Positions (dimension k) (width k)
local notation "B" => PrecisionBudget.limit k

def Avoids (A : Cells) (V : VSet) :=
  ∀ u ∈ heavy V B, (Half.pair u).1 ∈ A → (Half.pair u).2 ∉ A

theorem outside_heavy (A : Cells) (V : VSet) (ha : Avoids k A V)
    (i j : Pos) (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    Triangle.slot i j hne ∉ heavy V B := by
  intro h
  specialize ha _ h
  rw [Triangle.slot,Half.pair_rank] at ha
  rcases lt_or_gt_of_ne hne with h'|h'
  · simp [min_eq_left h'.le,max_eq_right h'.le,hi,hj] at ha
  simp [min_eq_right h'.le,max_eq_left h'.le,hi,hj] at ha

theorem active_tag (A : Cells) (V : VSet) (ha : Avoids k A V)
    (s : Ks) (c : Col) (h : offset s (patch k A (binaryEmbed s)) c ≠ 0) :
    ∃ u z, Label c = some (u,z) ∧ u ∉ heavy V B := by
  rw [NativePatch.patch_offset] at h
  revert h
  refine NativePad.columns k (P := fun b ↦ -(binaryEmbed s ⬝ᵥ
    NativePatch.put k A (binaryEmbed s) b) ≠ 0 →
      ∃ u z, Label b = some (u,z) ∧ u ∉ heavy V B) ?_ ?_ c
  · intro a
    simp [NativePatch.public_slot]
  intro i r l
  cases r using Fin.cases with
  | zero => simp [NativePatch.body_slot]
  | succ j =>
    rw [NativePatch.mask_slot]
    split
    next hh =>
      obtain ⟨hi,hj,hne⟩ := hh
      obtain ⟨z,hz⟩ := tagged k i j hne l
      exact fun _ ↦ ⟨_,z,hz,outside_heavy k A V ha i j hi hj hne⟩
    · simp

def Limit (d b : ℕ) :=
  ∃ m : ℕ, 0 < m ∧ b < (m*N - m*(m*d)) * B

theorem block {d b : ℕ} (h : Limit k d b) (V : VSet) (hv : V.card ≤ b+1) :
    ∃ A : Cells, d ≤ A.card ∧ Avoids k A V := by
  obtain ⟨m,hm,hb⟩ := h
  let _ : NeZero m := ⟨hm.ne'⟩
  have ht : 0 < B := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hb)
  have he : (heavy V B).card ≤ m*N - m*(m*d) :=
    le_of_mul_le_mul_right ((count_heavy V _).trans (hv.trans hb)) ht
  have hi : 0 < m*N - m*(m*d) := Nat.pos_of_ne_zero (fun h ↦ by rw [h,zero_mul] at hb; omega)
  exact independent (m := m) (d := d) (heavy V B) (by omega)

def Reads (d : ℕ) (f : view → Bool) :=
  ∃ (A : Cells) (V : VSet), d ≤ A.card ∧ Avoids k A V ∧ reads g pub f V

theorem read_of_limit {f : view → Bool} {d b : ℕ} (hf : Builds S {f} b) (h : Limit k d b) :
    Reads k d f := by
  obtain ⟨V,hv,hr⟩ := footprint _ _ hf
  obtain ⟨A,hd,ha⟩ := block k h V hv
  exact ⟨A,V,hd,ha,hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionGates
