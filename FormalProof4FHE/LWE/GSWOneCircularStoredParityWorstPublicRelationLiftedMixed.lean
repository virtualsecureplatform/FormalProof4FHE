import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedResample

/-! # The remaining mixed difference on pairs of secrets with equal labels -/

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

open Tangent.Clique.Direct.Complement (zero_score)
variable {I : Type} (κ : Secret k → I) (D : ViewObserver k)

noncomputable def interaction (s t : Secret k) :=
  observe k D s s - observe k D s t + (observe k D t t - observe k D t s)

noncomputable def mixed := |paired κ (interaction k D)| / 2

theorem mixed_eq :
    mixed k κ D = |accepted k D id - paired κ (observe k D)| := by
  have he := exchange κ (fun s t ↦ observe k D s s - observe k D s t)
  have ha : paired κ (interaction k D) = 2 * (accepted k D id - paired κ (observe k D)) := by
    have h : paired κ (fun s _ ↦ observe k D s s) = accepted k D id := by
      rw [paired_first]
      simp only [accepted,observe_mark,id_eq]
    unfold paired at *
    simp only [interaction,Finset.expect_add_distrib,Finset.expect_sub_distrib] at *
    linarith only [h,he]
  rw [mixed,ha,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

noncomputable def redrawGap :=
  |paired κ (observe k D) - Extrapolate.score (zero g N pub (fresh k)) D|

theorem redraw_bound [Fintype I] : ∃ book : I → Secret k,
    redrawGap k κ D ≤ discrepancy k D (book ∘ κ) := by
  obtain ⟨book,hb⟩ := best_label κ (difference k D)
  refine ⟨book,le_trans ?_ hb⟩
  rw [redrawGap,zero_score,← paired_first κ]
  unfold paired
  rw [← Finset.expect_sub_distrib]
  refine le_trans (Finset.abs_expect_le _ _) (Finset.expect_le_expect fun s _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  simp only [difference,observe_blank]
  exact Finset.abs_expect_le _ _

theorem compare :
    |advantage g N pub (fresh k) D - mixed k κ D| ≤ redrawGap k κ D := by
  rw [← original,toZero,mixed_eq,redrawGap]
  refine le_trans (abs_abs_sub_abs_le_abs_sub _ _) ?_
  rw [sub_sub_sub_cancel_left]

variable {q : ℕ} (links : Links (r := r) k) (tag : Secret k → Fin q)

def summary (s : Secret k) := (labelOf k e links s,tag s)

theorem redraw_secure (hl : Hard r) (B P : Polynomial ℕ)
    (O : ∀ j, ViewObserver j) (ho : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O B)
    (E : ∀ j, LayoutAt r j) (J : ∀ j, Links (r := r) j)
    (T : ∀ j, Secret j → Fin (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (redrawGap j (summary j (E j) (J j) (T j)) (O j))) := by
  obtain ⟨δ,hδ,hu⟩ := decision_uniform hl B P
  refine negligible_of_le ?_ hδ
  intro j
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨book,hb⟩ := redraw_bound j (summary j (E j) (J j) (T j)) (O j)
  refine hb.trans (hu j _ (ho j) (E j) _ (parity_partition j (E j) (J j) ?_))
  exact ⟨fun y i ↦ book (y,i),T j,fun _ ↦ rfl⟩

theorem circular_iff_mixed (hl : Hard r) (P : Polynomial ℕ)
    (E : ∀ j, LayoutAt r j) (J : ∀ j, Links (r := r) j)
    (T : ∀ j, Secret j → Fin (P.eval j)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j),
      Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O B →
      negligible (fun j ↦ ENNReal.ofReal (mixed j (summary j (E j) (J j) (T j)) (O j))) := by
  constructor
  · intro h B O ho
    refine negligible_of_le ?_ (negligible_ofReal_add (h B O ho) (redraw_secure hl B P O ho E J T))
    intro j
    apply ENNReal.ofReal_le_ofReal
    have ht := (abs_le.mp (compare j (summary j (E j) (J j) (T j)) (O j))).1
    linarith only [ht]
  intro h B O ho
  refine negligible_of_le ?_ (negligible_ofReal_add (h B O ho) (redraw_secure hl B P O ho E J T))
  intro j
  apply ENNReal.ofReal_le_ofReal
  have ht := (abs_le.mp (compare j (summary j (E j) (J j) (T j)) (O j))).2
  linarith only [ht]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
