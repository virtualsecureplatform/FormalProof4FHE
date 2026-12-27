import FormalProof4FHE.LWE.GSWOneCircularActiveShiftSecurity

/-! # Reading the real markers with polynomial-size circuits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveMarkers
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)
open ShiftReports (vote)
open ZeroLeaves (Supported)
open MaskCoins (read draw reader correction)
open NativeWord (ones)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open ActiveShift (leave Good)

/-! ## Reading exterior marker bits when the whole mask is random -/

section

variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "R" => ZMod (modulus k)
local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "Marks" => Fin l ↪ Fin (count k)
local notation "Cells" => Index N M W
local notation "fixedCost" => Polynomial.eval k (queryPoly 0)
noncomputable def mapView (L : Pool) (p : Entry) (J : Marks) (c : Bool) (w : Coins) (X : O) :=
  let Y := readRaw X
  save (Y + MaskCoins.offset k L p J (fun _ ↦ c) w (read k p J Y.1))

theorem map_eq (L : Pool) (p : Entry) (J : Marks) (c : Bool) (w : Coins) (X : O) :
    mapView k L p J c w X =
      save (draw k L p J (readRaw X).1 w, (readRaw X).2 -
        correction k p J (fun _ ↦ c) (read k p J (readRaw X).1)) := by
  apply congrArg save
  simp only [MaskCoins.draw,MaskCoins.replace,MaskCoins.offset]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)

theorem low_word (x : R) :
    MaskCoins.low k x = (word W x).getLsbD 0 := by
  have hw : 0 < W := by unfold width scale; positivity
  rw [MaskCoins.low,ZMod.castHom_apply,ZMod.cast_eq_val,word,BitVec.getLsbD_ofNat,
    Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← (ZMod.val_injective (n := 2)).eq_iff,ZMod.val_natCast]
  simp [hw,ZMod.val_one_eq_one_mod]

theorem wire (p : Entry) (J : Marks) (i : Fin l) :
    (fun X : O ↦ read k p J (readRaw X).1 i) ∈ S := by
  have hw : 0 < W := by unfold width scale; positivity
  let j : Cells := (some p,J i,⟨0,hw⟩)
  have he : (fun X : O ↦ read k p J (readRaw X).1 i) = NativeShift.entry k j :=
    funext fun _ ↦ low_word k _
  rw [he]
  exact ⟨_,⟨j,rfl⟩,rfl⟩

theorem fixed_gate (j : Cells) (Z : Obs) :
    Builds S {fun X ↦ bit j (readRaw X + Z)} (fixedCost) := by
  have hj : Builds S {NativeShift.entry k j} (Polynomial.eval k (0 : Polynomial ℕ)) := by
    rw [Polynomial.eval_zero]
    exact single ⟨_,⟨j,rfl⟩,rfl⟩
  have hh := (NativeHints.read_gates k 0 _ hj Z).subst readRaw
  unfold pull at hh
  rw [Set.image_singleton] at hh
  simpa only [NativeHints.read,Function.comp_def,NativeShift.entry,unpack,
    readView_storeTranscript] using! hh

end

/-! ## One controlling marker per output bit -/

section

variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "Marks" => Fin l ↪ Fin (count k)
local notation "Cells" => Index N M W
local notation "fixedCost" => Polynomial.eval k (queryPoly 0)
open NativePublic (rowMask)

theorem by_column (L : Pool) (p : Entry) (J : Marks) (c : Bool) (w : Coins)
    (j : Cells) (d r : Coins) (h : MaskCoins.bits k J d j.2.1 = MaskCoins.bits k J r j.2.1)
    (X : Obs) :
    bit j (X + MaskCoins.offset k L p J (fun _ ↦ c) w d) =
      bit j (X + MaskCoins.offset k L p J (fun _ ↦ c) w r) := by
  obtain ⟨A,Y⟩ := X
  rcases j with ⟨_|a,i,b⟩
  · simp only at h
    simp only [bit,MaskCoins.offset,Prod.mk_add_mk,Pi.add_apply,Pi.neg_apply,
      MaskCoins.correction,
      ite_apply,h]
  simp only at h
  simp only [bit,MaskCoins.offset,Prod.mk_add_mk,Matrix.add_apply,Matrix.sub_apply,
    Matrix.neg_apply,MaskCoins.tag,rowMask,h]

theorem cell (L : Pool) (p : Entry) (J : Marks) (c : Bool) (w : Coins) (j : Cells) :
    Builds S {fun X ↦ bit j (readRaw (mapView k L p J c w X))} (fixedCost + fixedCost + 3) := by
  let Z := fun d ↦ MaskCoins.offset k L p J (fun _ ↦ c) w d
  let d := fun X : O ↦ read k p J (readRaw X).1
  have hh (b : Bool) := fixed_gate k j (Z (fun _ ↦ b))
  have eq (X : O) (r : Coins) (h : MaskCoins.bits k J (d X) j.2.1 = MaskCoins.bits k J r j.2.1) :
      bit j (readRaw (mapView k L p J c w X)) = bit j (readRaw X + Z r) := by
    simp only [mapView,unpack,readView_storeTranscript]
    exact by_column k L p J c w j _ _ h _
  by_cases hj : j.2.1 ∈ Set.range J
  · obtain ⟨i,hi⟩ := hj
    convert NativeOrientation.mux (wire k p J i) (hh true) (hh false) using 1
    congr 1
    funext X
    have he : MaskCoins.bits k J (d X) j.2.1 =
        MaskCoins.bits k J (fun _ ↦ d X i) j.2.1 := by
      simp only [← hi,MaskCoins.bits,binaryEmbed,assign_at]
    rw [eq X _ he]
    change _ = if d X i then _ else _
    cases d X i <;> simp
  convert (hh false).budget (show fixedCost ≤ fixedCost + fixedCost + 3 by omega) using 1
  congr 1
  funext X
  apply eq
  simp only [MaskCoins.bits,binaryEmbed,assign_out _ _ _ _ hj]

noncomputable def charge :=
  (size+1)*rowPolynomial*(Polynomial.X+1)^2*(queryPoly 0 + queryPoly 0 + 3)

theorem charge_eval : charge.eval k = (N+1)*M*W*(fixedCost + fixedCost + 3) := by
  simp only [charge,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem dynamic (L : Pool) (p : Entry) (J : Marks) (c : Bool) (w : Coins) :
    Builds S (pull (mapView k L p J c w) S) (charge.eval k) := by
  have he : pull (mapView k L p J c w) S = Set.range (fun j : Cells ↦ fun X ↦
      bit j (readRaw (mapView k L p J c w X))) := by
    unfold StoredParity.Circuit.wires stored pull batch
    rw [Set.image_image,← Set.range_comp]
    rfl
  rw [he,charge_eval]
  simpa only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,mul_assoc] using
    bank _ (cell k L p J c w)

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveMarkers
