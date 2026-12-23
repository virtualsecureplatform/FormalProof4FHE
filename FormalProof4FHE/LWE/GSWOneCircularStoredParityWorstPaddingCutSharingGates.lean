import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSharingAverage

/-! # Circuit cost for a pair of linear responses -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded.Adaptive (left right)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

noncomputable def price (J : Polynomial ℕ) :=
  let u := 2*(Polynomial.X+1 : Polynomial ℕ)
  let v := u+u
  J+(swapCost+J)+1+(v*J+v*(swapCost+J)+Gates.addPrice v)

theorem compile (hk : 1 ≤ k) (h : Room) (o : Fin n) {f : Trial k l} {J : Polynomial ℕ}
    (hf : Cheap k f (J.eval k)) : Cheap k (glue k h o f) ((price J).eval k) := by
  have he : (price J).eval k = J.eval k+(swapCost.eval k+J.eval k)+1+
      (ww*J.eval k+ww*(swapCost.eval k+J.eval k)+adder ww) := by
    rw [Disclosure.Selective.Counts.high_width k hk,scale]
    simp only [price,Gates.addPrice,adder,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X]
  rw [he]
  refine ⟨(combine hf.1 (swap_gate k h o hf.1) (· && ·)).budget (Nat.le_add_right _ _),?_⟩
  intro g hg d
  rcases hg with rfl|⟨i,rfl⟩
  · exact (hf.2 Prod.snd (Or.inl rfl) d).budget (by omega)
  by_cases hi : i = Fin.castLE h.cols o
  · subst i
    have hu : Has raw ww (fun Y ↦ (f.answer Y).2) (ww*J.eval k) := by
      simpa only [Fintype.card_fin] using! bank _ (hf.2 Prod.snd (Or.inl rfl))
    have hv : Has raw ww (fun Y ↦ (f.answer (mirror o Y)).2)
        (ww*(swapCost.eval k+J.eval k)) := by
      simpa only [Fintype.card_fin] using! bank _
        (fun j ↦ swap_gate k h o (hf.2 Prod.snd (Or.inl rfl) j))
    have ht := plus (Gates.mod_size k) hu hv
    simp only [glue,Function.update_self]
    apply Builds.budget (ht.series (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
      (Set.mem_range_self d)))
    omega
  simp only [glue,Function.update_of_ne hi]
  exact (hf.2 (fun y ↦ y.1 i) (Or.inr ⟨i,rfl⟩) d).budget (by omega)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
