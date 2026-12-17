import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedMark

/-! # Full stored-view decision game for messages determined by block parities -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub

open Tangent.Clique.Direct.Complement (mark zero_score real_score)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small)

noncomputable def accepted (D : ViewObserver k) (m : Secret k → Secret k) :=
  𝔼 s, Extrapolate.score (Twin.fixed (fresh k) M s) (mark g pub D (m s))

noncomputable def toZero (D : ViewObserver k) (m : Secret k → Secret k) :=
  |accepted k D m - Extrapolate.score (zero g N pub (fresh k)) D|

theorem original (D : ViewObserver k) : toZero k D id = advantage g N pub (fresh k) D := by
  have he : accepted k D id = Extrapolate.score (real g N pub (fresh k)) D :=
    (real_score (fresh k) g pub D).symm
  rw [toZero,he]
  rfl

theorem zero_bound (D : ViewObserver k) (m : Secret k → Secret k) :
    toZero k D m ≤ discrepancy k D m := by
  rw [toZero,accepted,zero_score,← Finset.expect_sub_distrib]
  simp only [discrepancy,difference,observe_blank]
  simp only [observe_mark]
  exact Finset.abs_expect_le _ _

/-- This statement bounds the decision advantage on all stored rows, including
every public row. There is no restriction on how the observer reads the key. -/
theorem parity_decision (hl : Hard r) (B P : Polynomial ℕ)
    (D : ∀ j, ViewObserver j) (hd : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small D B) (E : ∀ j, LayoutAt r j)
    (J : ∀ j, Links (r := r) j) (m : ∀ j, Secret j → Secret j)
    (hm : ∀ᶠ j in Filter.atTop, LabelList j (E j) (J j) (P.eval j) (m j)) :
    negligible (fun j ↦ ENNReal.ofReal (toZero j (D j) (m j))) := by
  obtain ⟨δ,hδ,hu⟩ := decision_uniform hl B P
  refine negligible_of_eventuallyLE ?_ hδ
  filter_upwards [hm] with j hj
  exact ENNReal.ofReal_le_ofReal ((zero_bound j _ _).trans
    (hu j _ (hd j) _ _ (parity_partition j (E j) (J j) hj)))

noncomputable def remaining (D : ViewObserver k) (m : Secret k → Secret k) :=
  |accepted k D id - accepted k D m|

theorem circular_iff_parity (hl : Hard r) (P : Polynomial ℕ) (E : ∀ j, LayoutAt r j)
    (J : ∀ j, Links (r := r) j) (m : ∀ j, Secret j → Secret j)
    (hm : ∀ᶠ j in Filter.atTop, LabelList j (E j) (J j) (P.eval j) (m j)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (D : ∀ j, ViewObserver j), Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small D B →
      negligible (fun j ↦ ENNReal.ofReal (remaining j (D j) (m j))) := by
  constructor
  · intro h B D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (h B D hd) (parity_decision hl B P D hd E J m hm))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [← original,remaining,toZero,toZero,abs_sub_comm (accepted j (D j) (m j))]
    exact abs_sub_le _ _ _
  intro h B D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (h B D hd) (parity_decision hl B P D hd E J m hm))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← original,remaining,toZero,toZero]
  exact abs_sub_le _ _ _

theorem identity_cost {q : ℕ} (h : Partitioned k e q id) : 2^(r k) ≤ q := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨F,c,m,pick,hp⟩ := hπ (fun _ ↦ false)
  have hi : Function.Injective pick := by
    intro a b hab
    have he := (hp a).2.trans ((congrArg m hab).trans (hp b).2.symm)
    exact congrArg Prod.fst ((merge).injective he)
  simpa [Bits] using Fintype.card_le_of_injective pick hi

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
