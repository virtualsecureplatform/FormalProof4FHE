import FormalProof4FHE.LWE.GSWOneCircularAffineRelationsApproximation

/-! # Observer criteria from the relations on a class of secrets -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.AffineRelations

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open NativeHints (effect effect_congr response)
section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adj" => observeBody k

/-- Only scores at the actual shifted fresh laws are compared. -/
def Constant (C : Set Ks) (D : offer) : Prop :=
  ∀ s ∈ C, ∀ v ∈ group k C sig, adj D s (sig s + v) = fix D s s

/-- The test receives the full mask and an arbitrary additive
observation of the bodies. No circuit assumption on the map is needed. -/
def Reads {V : Type} [AddCommGroup V] (D : offer) (K : Y →+ V) :=
  ∀ (A : Mask) (b c : Y), K b = K c → response k D A b = response k D A c

def LinearOn {V : Type} [AddCommGroup V] (C : Set Ks) (K : Y →+ V) :=
  ∃ (x : V) (d : Fin N → V), ∀ s ∈ C,
    K (sig s) = (∑ i, if s i then d i else 0) + x

theorem preserved {V : Type} [AddCommGroup V] {C : Set Ks} {K : Y →+ V}
    (hl : LinearOn k C K) {v : Y} (hv : v ∈ group k C sig) : K v = 0 := by
  obtain ⟨x,d,h⟩ := hl
  let f : Option (Fin N) → V := fun a ↦ Option.casesOn a x d
  refine same (fun a : C ↦ terms a.val) (fun a ↦ sig a.val) K f ?_ hv
  exact fun a ↦ (h _ a.property).trans (sum_terms a.val f).symm

theorem of_linear {V : Type} [AddCommGroup V] {C : Set Ks} {D : offer} {K : Y →+ V}
    (hd : Reads k D K) (hl : LinearOn k C K) : Constant k C D := by
  intro s _ v hv
  have he : effect k D v = effect k D 0 := by
    funext A b
    exact hd A _ _ (by rw [map_add,map_add,preserved k hl hv,map_zero])
  rw [NativeHints.genuine_body]
  simpa only [add_zero] using effect_congr k D s (sig s) v 0 he

theorem approximate {D : offer} {C : Set Ks} (hd : Constant k C D) :
    ∃ z : HelperEntropy.Observation k, ∀ s ∈ C,
      |fix D s s - score (translated k s z) D| ≤ fee k := by
  obtain ⟨A,b,h⟩ := proxy k C sig
  refine ⟨(-A,b),fun s hs ↦ ?_⟩
  obtain ⟨v,hv,hv'⟩ := h s hs
  simpa only [add_zero,hd s hs v hv] using hv' D 0

/-- The map may be chosen for each observed mask and body separately.
It suffices that equality with that one body fixes the acceptance score. -/
theorem local_tests {D : offer} {C : Set Ks}
    (h : ∀ (A : Mask) (b : Y), ∃ (V : Type) (_ : AddCommGroup V) (K : Y →+ V),
      LinearOn k C K ∧ ∀ c, K c = K b → response k D A c = response k D A b) :
    Constant k C D := by
  intro s _ v hv
  have he : effect k D v = effect k D 0 := by
    funext A b
    obtain ⟨V,hV,K,hk,ht⟩ := h A (b+0)
    apply ht
    rw [map_add,map_add,preserved k hk hv,map_zero]
  rw [NativeHints.genuine_body]
  simpa only [add_zero] using effect_congr k D s (sig s) v 0 he

end

end FormalProof4FHE.LWE.GSWOneCircular.AffineRelations
