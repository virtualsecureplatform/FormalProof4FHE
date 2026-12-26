import FormalProof4FHE.LWE.GSWOneCircularControlRequestsReplay
import FormalProof4FHE.LWE.GSWOneCircularOrderRankAverage

/-! # Order the actual stored key using the requested message assignment -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ControlRequests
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

open NativeMoment (Trees Readable reserve)
open BooleanRestriction (Short bitValue)
open Tangent.Clique.Direct

/-! ## Moving intact controls costs no gates -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open OrderRank (chooseTest choose_score choose_value choose_size)
open NativePublic (run)
open Reorder (permute shuffle col)
variable (k : ℕ) {b : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))

def order (D : offer) (π : Perm) : offer :=
  fun X ↦ D (save (shuffle g pub π (readRaw X)))

theorem order_eq (D : offer) (π : Perm) (X : Obs) :
    order k D π (save X) = D (permute g pub π (save X)) := by
  simp only [order,unpack,readView_storeTranscript,Reorder.store]

theorem order_size (D : offer) (hd : Mixture S D b) (π : Perm) :
    Mixture S (order k D π) b := by
  let G := fun X : O ↦ save (shuffle g pub π (readRaw X))
  have hp : pull G S ⊆ S := by
    rintro _ ⟨_,⟨_,⟨⟨i,j,v⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨(i,col g pub π j,v),rfl⟩,?_⟩
    funext X
    simp only [Function.comp_apply,G,readView_storeTranscript]
    cases i <;> rfl
  obtain ⟨I,hI,μ,F,ha,hb,hc,he⟩ := hd
  refine ⟨I,hI,μ,fun i ↦ F i ∘ G,ha,hb,?_,fun _ ↦ he _⟩
  intro i
  have hg := Builds.series (.wires hp) ((hc i).subst G)
  rw [zero_add,show pull G {F i} = {F i ∘ G} from Set.image_singleton] at hg
  exact hg

def slots (π : Perm) : Equiv.Perm (Fin M) :=
  ⟨col g pub π,col g pub π.symm,Reorder.col_inv g pub π,Reorder.col_inv g pub π.symm⟩

theorem order_real (D : offer) (π : Perm) (s a : Ks) :
    observe k (order k D π) s a = observe k D s (a ∘ π) := by
  rw [observe_mark,observe_mark]
  let F := Tangent.Clique.Direct.Complement.mark g pub D (a ∘ π)
  have he : Tangent.Clique.Direct.Complement.mark g pub (order k D π) a =
      fun X ↦ F (NativePublic.permute (slots k π) X) := by
    funext X
    simp only [Complement.mark,liftObserver,order_eq,Reorder.store,F]
    rw [← Reorder.stamp_permute]
    rfl
  rw [he]
  exact NativePublic.permute_fixed _ _ _ _

theorem ideal_score (E : offer) : score idealView E = score fair (rawTest E) := by
  simp only [score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind]
  rfl

theorem order_ideal (D : offer) (π : Perm) :
    score idealView (order k D π) = score idealView D := by
  have hπ : Function.Bijective (shuffle g pub π) := by
    have h (τ : Perm) : Function.LeftInverse (shuffle g pub τ.symm) (shuffle g pub τ) := by
      intro X
      apply Prod.ext
      · exact Matrix.ext fun i j ↦ congrArg (X.1 i) (Reorder.col_inv g pub τ.symm j)
      funext j
      exact congrArg X.2 (Reorder.col_inv g pub τ.symm j)
    exact ⟨(h π).injective,(h π.symm).surjective⟩
  have he : rawTest (order k D π) = (rawTest D) ∘ shuffle g pub π := by
    funext X
    simp only [order,liftObserver,Function.comp_apply,unpack,readView_storeTranscript]
  rw [ideal_score,ideal_score,he,score,score]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  exact evalDist_bind_bijective_uniform_cross (shuffle g pub π) hπ (rawTest D)

end

/-! ## Uniform mixtures over a finite set of possible orders -/

section

open OrderRank (chooseTest choose_score choose_value choose_size)
variable {J X : Type} (B : Finset J) (hB : B.Nonempty) (F : J → X → ProbComp Bool)

noncomputable def random (B : Finset J) (h : B.Nonempty) (F : J → X → ProbComp Bool) :=
  let _ : Nonempty B := h.to_subtype
  let _ : SampleableType B := SampleableType.ofFintype _
  chooseTest ($ᵗ B) (fun j ↦ F j.val)

theorem random_size {T : Signals X} {b : ℕ} (h : ∀ j, Mixture T (F j) b) :
    Mixture T (random B hB F) b := by
  let _ : Nonempty B := hB.to_subtype
  let _ : SampleableType B := SampleableType.ofFintype _
  unfold random
  exact choose_size _ _ (fun j ↦ h _)

theorem random_score (P : ProbComp X) (c : ℝ)
    (h : ∀ j ∈ B, score P (F j) = c) :
    score P (random B hB F) = c := by
  let _ : Nonempty B := hB.to_subtype
  let _ : SampleableType B := SampleableType.ofFintype _
  unfold random
  exact choose_score _ P _ c (fun j ↦ h _ j.property)

theorem random_value (x : X) :
    Pr[= true | random B hB F x].toReal = 𝔼 j ∈ B, Pr[= true | F j x].toReal := by
  let _ : Nonempty B := hB.to_subtype
  let _ : SampleableType B := SampleableType.ofFintype _
  unfold random
  rw [choose_value,SquaredBias.expectation_uniform_eq_sum_div,Fintype.card_coe,
    Finset.expect_eq_sum_div_card]
  exact congrArg (· / (B.card : ℝ)) (Finset.sum_attach B
    (fun j ↦ Pr[= true | F j x].toReal))

end

/-! ## Averaging over all consistent control names -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open OrderRank (chooseTest choose_score choose_value choose_size)
open NativePublic (run)
open Reorder (permute shuffle col)
variable (k : ℕ) {b : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

/-- Draw a uniformly random matching order using only the fixed secret
and a template. If they have different weights, always reject. -/
noncomputable def prepared (D : offer) (a s : Ks) : offer :=
  if h : (compatible a s ∅).Nonempty then random _ h (order k D)
  else fun _ ↦ pure false

theorem prepared_size (D : offer) (hd : Mixture S D b) (a s : Ks) :
    Mixture S (prepared k D a s) b := by
  unfold prepared
  split
  next h => exact random_size _ h _ (order_size k D hd)
  exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ false,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ (Builds.constant _ false).budget (Nat.zero_le _),by simp⟩

theorem prepared_real (D : offer) (a s : Ks) (h : (compatible a s ∅).Nonempty) :
    observe k (prepared k D a s) s a = observe k D s s := by
  rw [prepared,dite_eq_left h,NativeHints.as_message]
  apply random_score
  intro π hπ
  rw [← NativeHints.as_message,order_real,((mem a s ∅).mp hπ).1]

theorem prepared_ideal (D : offer) (a s : Ks) (h : (compatible a s ∅).Nonempty) :
    score idealView (prepared k D a s) = score idealView D := by
  rw [prepared,dite_eq_left h]
  exact random_score _ _ _ _ _ (fun π _ ↦ order_ideal k D π)

noncomputable def value (D : offer) (X : O) (π : Perm) :=
  Pr[= true | D (permute g pub π X)].toReal

def Reads (u : ℕ) (D : offer) :=
  ∃ t, t+u ≤ N ∧ ∀ X, Forward N t (value k D X)

theorem prepared_score (D : offer) (h : Reads k (reserve k) D) (a : Ks) (X : Obs) :
    ∃ F : Ks → ℝ, Readable (reserve k) F ∧
      ∀ s, NativeBias.pay k (prepared k D a) X s =
        if (compatible a s ∅).Nonempty then F s else 0 := by
  obtain ⟨t,ht,hf⟩ := h
  obtain ⟨F,he,hm⟩ := complete a ∅ (hf (save X))
  refine ⟨F,he.readable (by omega),fun s ↦ ?_⟩
  rw [NativeBias.pay,prepared]
  split
  next hs =>
    rw [random_value,hm _ hs]
    exact Finset.expect_congr rfl fun π _ ↦ by rw [order_eq]; rfl
  simp

end

end FormalProof4FHE.LWE.GSWOneCircular.ControlRequests
