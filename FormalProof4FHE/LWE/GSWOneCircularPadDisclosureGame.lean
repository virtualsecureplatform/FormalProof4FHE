import FormalProof4FHE.LWE.GSWOneCircularStoredPadSecurity

/-! # Disclosure of the pad of a known plaintext -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PadDisclosure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabeledProjection (Simulates)

open Tangent.Clique.Direct
open Tangent.Clique (guessAt)

open StoredPad (atKey pad Allows)

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "Joint" => Finset (Fin (dimension k)) → ViewObserver k

def FitsImage (D : Joint) := Allows k (Finset.univ.image D).card

theorem labeled {J : Type} [Fintype J] (h : Allows k (Fintype.card J))
    (z : Rows → J) (G : J → offer) : FitsImage k (fun T ↦ G (z T)) := by
  have hh : (Finset.univ.image (fun T ↦ G (z T))).card ≤ Fintype.card J := by
    refine (Finset.card_le_card (t := Finset.univ.image G) ?_).trans
      (Finset.card_image_le.trans (Finset.card_univ.le))
    intro y hy
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨z T,Finset.mem_univ _,rfl⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)).trans h

theorem swap (s x : Ks) : pad k s x = pad k x s := by
  ext i
  rw [StoredPad.message,StoredPad.message,ne_comm]

theorem mean (x : Ks) (f : Rows → ℝ) : (𝔼 s, f (pad k s x)) = 𝔼 T, f T := by
  refine Fintype.expect_equiv (guessAt x).symm _ _ fun s ↦ ?_
  rw [swap]
  rfl

noncomputable def exposed (x : Ks) (D : Joint) := 𝔼 s, atKey k (D (pad k s x)) s x
noncomputable def hidden (x : Ks) (D : Joint) := 𝔼 T, 𝔼 s, atKey k (D T) s x
noncomputable def distance (x : Ks) (D : Joint) := |exposed k x D - hidden k x D|

theorem conditional (x : Ks) (D : Joint) (h : FitsImage k D) {ε : ℝ}
    (hc : ∀ T, Simulates k (D T) ε) :
    (𝔼 s, StoredPad.error k (D (pad k s x)) s x) ≤ fee ε := by
  let S := Finset.univ.image D
  have hs : Allows k (Fintype.card S) := by rw [Fintype.card_coe]; exact h
  let z : Ks → S := fun s ↦ ⟨D (pad k s x),Finset.mem_image.mpr
    ⟨pad k s x,Finset.mem_univ _,rfl⟩⟩
  apply StoredPad.point k hs z (fun _ ↦ x) (fun u ↦ u.val)
  rintro ⟨F,hF⟩
  obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hF
  exact hc T

theorem known (x : Ks) (D : Joint) (h : FitsImage k D) {ε : ℝ}
    (hc : ∀ T, Simulates k (D T) ε) :
    |exposed k x D - StoredPad.uniform k D| ≤ fee ε := by
  rw [exposed,StoredPad.uniform,← mean k x,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (conditional k x D h hc)

theorem fresh (hi : BodyLabels.reserve k ≤ N) (x : Ks) (D : Joint) {ε : ℝ}
    (hc : ∀ T, Simulates k (D T) ε) :
    |hidden k x D - StoredPad.uniform k D| ≤ fee ε := by
  rw [hidden,StoredPad.uniform,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_)
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair (D T))]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (StoredPad.simple k hi _ (hc T) x)

theorem compare (hi : BodyLabels.reserve k ≤ N) (x : Ks) (D : Joint) (h : FitsImage k D)
    {ε : ℝ} (hc : ∀ T, Simulates k (D T) ε) : distance k x D ≤ fee ε + fee ε :=
  (abs_sub_le _ (StoredPad.uniform k D) _).trans (add_le_add
    (known k x D h hc) ((abs_sub_comm _ _).le.trans (fresh k hi x D hc)))

end

end FormalProof4FHE.LWE.GSWOneCircular.PadDisclosure
