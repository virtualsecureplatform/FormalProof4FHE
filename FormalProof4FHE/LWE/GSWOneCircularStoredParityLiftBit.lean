import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftPrediction

/-! # One fixed secret coordinate characterizes full stored-key pseudorandomness -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
variable (i : Fin (dimension k)) (b : Bool)

abbrev Statistic := ∀ j, (Batch j → ℝ) → ℝ

def Secure (F : Statistic) : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ j, ViewObserver j), Small D P →
    negligible (fun j ↦ ENNReal.ofReal |F j (readout j (D j))|)

def moved (D : ViewObserver k) (z : Batch k) : ViewObserver k :=
  fun v ↦ D (save (unpack (native k) (publicSamples k) v + z))

theorem read_moved (D : ViewObserver k) (z : Batch k) :
    readout k (moved k D z) = fun X ↦ readout k D (X + z) := by
  funext X
  simp only [readout,moved,unpack,readView_storeTranscript]

variable (idx : ∀ j, Fin (dimension j))

theorem transport {F G : Statistic} (hs : Secure F)
    (h : ∀ j D, G j D =
      (expectation ($ᵗ Mask j) fun B ↦ F j (fun X ↦ D (X + delta j (idx j) true B))) -
      (expectation ($ᵗ Mask j) fun B ↦ F j (fun X ↦ D (X + delta j (idx j) false B)))) :
    Secure G := by
  intro P D hd
  let V := fun j (p : Bool × Mask j) ↦
    |F j (readout j (moved j (D j) (delta j (idx j) p.1 p.2)))|
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (V j) Finset.univ_nonempty
  let z := fun j ↦ delta j (idx j) (a j).1 (a j).2
  have hu : Small (fun j ↦ moved j (D j) (z j)) (queryPoly P) := by
    intro j
    rw [query_eval]
    obtain ⟨I,inst,p,f,hn,ht,hf,he⟩ := IntervalCover.Circuit.Gates.Decode.translated
      (native j) (publicSamples j) (show modulus j = 2^width j by unfold modulus; rfl)
      (hd j) (z j)
    exact ⟨I,inst,p,f,hn,ht,fun i ↦ (hf i).budget (Nat.le_succ _),he⟩
  have he := hs _ _ hu
  refine negligible_of_le ?_ (negligible_ofReal_add he he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [h]
  have hb (c : Bool) :
      |expectation ($ᵗ Mask j) (fun B ↦ F j (fun X ↦ readout j (D j) (X + delta j (idx j) c B)))|
        ≤ V j (a j) := by
    apply bounded
    intro B
    apply le_trans _ (ha j (c,B) (Finset.mem_univ _))
    simp only [V,read_moved,le_refl]
  exact (abs_sub _ _).trans (add_le_add (hb true) (hb false))

def Hidden : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ j, ViewObserver j), Small D P →
    negligible (fun j ↦ ENNReal.ofReal |forecast j (idx j) (D j) - 1/2|)

theorem hidden_iff :
    Hidden idx ↔ Secure (fun j ↦ contrast j (idx j)
      (StoredParity.signal (native j) (publicSamples j))) := by
  unfold Hidden Secure
  simp_rw [calibration]

theorem pseudo_iff :
    Pseudorandom ↔ Secure (fun j ↦ gap j (StoredParity.signal (native j) (publicSamples j))) := by
  unfold Pseudorandom Secure
  simp_rw [key_law]
  rfl

theorem pseudorandom_iff : Pseudorandom ↔ Hidden idx := by
  rw [hidden_iff,pseudo_iff]
  exact ⟨fun h ↦ transport idx h (fun j D ↦ divide j _ _ D),
    fun h ↦ transport idx h (fun j D ↦ recover j _ _ D)⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Hidden idx :=
  (circular_iff_oneWay hl).trans
    (pseudorandom_iff_oneWay.symm.trans (pseudorandom_iff idx))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage
