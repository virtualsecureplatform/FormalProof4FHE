import FormalProof4FHE.LWE.GSWOneCircularGridUniformFixed

/-! # Original security and independent shared response changes -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridUniform

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open AffineRelations (group proxy fee terms)
open FreshLabels (Kernel)
open FreshEntropy (reserve)
open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message penalty)
open UpperClass (phase fiber)
open ParityGrid (Layout encode)
open GridPrecision (Words)
open RelationNoise (rotate)

/-! ## Removing the translation from the response experiment -/

section

open Parity (combine flipBy)
open ParityGrid (code)
section

variable {n r t : ℕ} (ι : Layout n t r) (l : Bits n)

theorem shift (x y : Bits t) :
    encode ι (encode ι l x) y = encode ι l (combine y x) := by
  funext i
  change (code ι y i ^^ (code ι x i ^^ l i)) = (code ι (combine y x) i ^^ l i)
  rw [ParityGrid.entry,ParityGrid.entry,ParityGrid.entry,ParityGrid.parity_xor,Bool.xor_assoc]

theorem twice (x : Bits t) : encode ι (encode ι l x) x = l := by
  funext i
  change (code ι x i ^^ (code ι x i ^^ l i)) = l i
  simp

theorem uniform_key (F : Bits n → ℝ) :
    (𝔼 s, F s) = 𝔼 u, 𝔼 x, F (encode ι u x) := by
  rw [Finset.expect_comm]
  have h (x : Bits t) : (𝔼 u, F (encode ι u x)) = 𝔼 s, F s :=
    Fintype.expect_equiv (flipBy (code ι x)) _ F fun _ ↦ rfl
  simp only [h,Fintype.expect_const]

end

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "adj" => observeBody k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))

local notation "Input" => Words k t (a+2)

theorem coset (x : Bits t) : fiber k ι (encode ι l x) = fiber k ι l := by
  ext s
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨combine y x,(shift ι l x y).symm⟩
  rintro ⟨y,rfl⟩
  exact ⟨combine y x,by rw [← shift,twice]⟩

theorem law (F : Y → ℝ) :
    (𝔼 w : Input, F (change k ι l w)) =
      𝔼 v : ClassRank.Directions k (phase k) (fiber k ι l), F v.val :=
  Fintype.expect_equiv (GridPrecision.parameters k ι l).toEquiv _ _ (fun _ ↦ rfl)

theorem independent (F : Y → ℝ) (x : Bits t) :
    (𝔼 w : Input, F (change k ι (encode ι l x) w)) =
      𝔼 w : Input, F (change k ι l w) := by
  rw [law,law,coset]

theorem strong {r g : ℕ} {ε : ℝ} (h : Bound k r g ε) (ht : r ≤ t)
    (D : offer) (hD : Mixture wire D g) (z : Y) :
    (𝔼 s, distance k ι s D s z) ≤ penalty k + fee k + ε := by
  rw [uniform_key ι]
  refine Finset.expect_le Finset.univ_nonempty fun m _ ↦ le_trans ?_ (finite k ι m h ht D hD z)
  refine Finset.expect_le_expect fun x _ ↦ le_of_eq ?_
  exact independent k ι m (fun v ↦ |adj D (encode ι m x) (sig (encode ι m x)+(v+z)) -
    score fair D|) x

end

end

/-! ## Original security as a comparison with independent moment words -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))

local notation "Input" => Words k t (a+2)

noncomputable def altered (D : offer) (s : Ks) :=
  𝔼 w : Input, adj D s (sig s + change k ι s w)

noncomputable def movement (D : offer) :=
  |𝔼 s, (fix D s s - altered k ι D s)|

include ι in
theorem average_zero {r g : ℕ} {ε : ℝ} (h : Bound k r g ε) (ht : r ≤ t)
    (D : offer) (hD : Mixture wire D g) :
    (𝔼 s, |fix D s (blank k) - score fair D|) ≤ ε := by
  rw [uniform_key ι]
  exact Finset.expect_le Finset.univ_nonempty fun m _ ↦ blank_bound k ι m h ht D hD

theorem center (D : offer) (s : Ks) :
    |altered k ι D s - score fair D| ≤ distance k ι s D s 0 := by
  unfold altered distance
  simp only [add_zero]
  conv_lhs => arg 1; rhs; rw [← Fintype.expect_const (ι := Input) (score fair D)]
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem comparison_gap {r g : ℕ} {ε : ℝ} (h : Bound k r g ε) (ht : r ≤ t)
    (D : offer) (hD : Mixture wire D g) :
    |adv D - movement k ι D| ≤ (penalty k + fee k + ε) + ε := by
  rw [advantage_eq,movement]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine le_trans ?_ (add_le_add (strong k ι h ht D hD 0) (average_zero k ι h ht D hD))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [sub_sub_sub_cancel_left]
  exact (abs_sub_le _ (score fair D) _).trans
    (add_le_add (center k ι D s) (abs_sub_comm _ _).le)

end

open PrecisionGates (twoWidths twoWidths_fits)
open GridExposure (Slots)

theorem security (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (ι : Slots i) (l : Bits (dimension i)) (D : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ z, (𝔼 x, distance i ι l D (encode ι l x) z) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := ordinary twoWidths twoWidths_fits hl P
  refine ⟨_,negligible_ofReal_add
    (negligible_ofReal_add NativeHints.penalty_small AffineRelations.small) he,?_⟩
  filter_upwards [h,GridExposure.price] with i hi hp
  intro ι l D hD z
  change reserve i (twoWidths (atRoot i)) + 3 ≤ GridExposure.seeds i at hp
  exact finite i ι l hi (by omega) D hD z

/-- The unresolved comparison uses an independent word per
subset of sizes five through eight. The masks and the errors
have their original law in both branches. -/
theorem circular_iff (hl : Hard twoWidths) (ι : ∀ i, Slots i) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (movement i (ι i) (D i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨ε,he,hh⟩ := ordinary twoWidths twoWidths_fits hl P
    have he' := negligible_ofReal_add
      (negligible_ofReal_add NativeHints.penalty_small AffineRelations.small) he
    refine negligible_of_eventuallyLE ?_
      (negligible_ofReal_add (h P D hD) (negligible_ofReal_add he' he))
    filter_upwards [hh,GridExposure.price] with i hi hp
    change reserve i (twoWidths (atRoot i)) + 3 ≤ GridExposure.seeds i at hp
    apply ENNReal.ofReal_le_ofReal
    have hx := comparison_gap i (ι i) hi (by omega) (D i) (hD i)
    linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]

/-! ## The public, direct and pair coordinates of the comparison -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))

local notation "Input" => Words k t (a+2)
local notation "supAt" => GridMoments.supportAt

theorem translate_word (w : Input) (i j : Pos) (b : Dig) :
    change k ι l w (levelRow k (i,j.succ) b) =
      if cutoff k ≤ b.val then
        -((2:Q)^b.val) * ((GridMoments.sign (l i ^^ l j) : Q) *
          (∑ T ∈ (supAt ι i j).powerset,
            if a+2 < T.card then (-2:Q)^(T.card-2) * ((w T).val : Q) else 0))
      else 0 := by
  change GridLift.high k ι l (GridPrecision.repr k w) (levelRow k (i,j.succ) b) = _
  rw [GridLift.high_pair,GridMoments.table,GridMoments.residual]
  simp [GridPrecision.repr,apply_ite (Int.cast (R := Q))]

theorem translated_public (w : Input) (j : Fin Pub) :
    change k ι l w (publicColumn (native k) (n := N) (p := Pub) j) = 0 := by
  change GridLift.high k ι l (GridPrecision.repr k w) _ = _
  simp only [GridLift.high,GridLift.trim,GridLift.at_public,ite_self]

theorem translated_linear (w : Input) (i : Pos) (b : Dig) :
    change k ι l w (levelRow k (i,0) b) = 0 := by
  change GridLift.high k ι l (GridPrecision.repr k w) _ = _
  simp only [GridLift.high,GridLift.trim,GridLift.at_linear,ite_self]

end

end

end FormalProof4FHE.LWE.GSWOneCircular.GridUniform
