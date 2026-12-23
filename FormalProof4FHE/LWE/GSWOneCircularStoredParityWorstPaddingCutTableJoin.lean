import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTableRun

/-! # When a table join introduces no spurious gate values -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

variable {l : ℕ}

/-- If a class is unused, a surviving value must still have a witness. -/
def tableExact (X : System k) (a : CutTable k l) :=
  ∀ p, a.entry p X = true → ∃ t,
    (p.1 ∈ Set.range a.tag → a.tag t = p.1) ∧ a.wire (labelInput k t X) = p.2

def joinsAt (X : System k) (a b : CutTable k l) (τ : Secret k → Fin l)
    (op : Bool → Bool → Bool) :=
  ∀ r s t, a.tag s = a.tag r → b.tag t = b.tag r →
    ∃ v, τ v = τ r ∧ op (a.wire (labelInput k v X)) (b.wire (labelInput k v X)) =
      op (a.wire (labelInput k s X)) (b.wire (labelInput k t X))

theorem initial_exact (X : System k) (a : CutTable k l) (ha : a ∈ tableInputs k l) :
    tableExact k X a := by
  obtain ⟨f',_,τ,rfl⟩ := ha
  intro p h
  rw [fiberTable] at h
  obtain ⟨t,ht,he⟩ := of_decide_eq_true h
  exact ⟨t,fun _ ↦ ht,he⟩

theorem constant_exact (X : System k) (τ : Secret k → Fin l) (d : Bool) :
    tableExact k X (tableConstant k τ d) := by
  intro p h
  have hd : p.2 = d := of_decide_eq_true h
  by_cases ht : p.1 ∈ Set.range τ
  · obtain ⟨t,he⟩ := ht
    exact ⟨t,fun _ ↦ he,hd.symm⟩
  exact ⟨fun _ ↦ false,fun hx ↦ (ht hx).elim,hd.symm⟩

theorem joined_exact (X : System k) (a b : CutTable k l) (τ : Secret k → Fin l)
    (op : Bool → Bool → Bool) (ha : tableExact k X a) (hb : tableExact k X b)
    (hj : joinsAt k X a b τ op) : tableExact k X (combineTable k a b τ op) := by
  intro p h
  rw [combineTable] at h
  obtain ⟨⟨i,z⟩,⟨ho,r,hr,hi',hz⟩,hx,hy⟩ := of_decide_eq_true h
  obtain ⟨s,hs,hx'⟩ := ha i hx
  obtain ⟨t,ht,hy'⟩ := hb z hy
  obtain ⟨v,hv,he⟩ := hj r s t ((hs ⟨r,hi'⟩).trans hi'.symm) ((ht ⟨r,hz⟩).trans hz.symm)
  rw [hx',hy'] at he
  exact ⟨v,fun _ ↦ hv.trans hr,he.trans ho⟩

theorem possible_exact (X : System k) (a : CutTable k l) (ha : tableExact k X a) :
    possibleCut k a X = hasCut k a.wire X := by
  apply Bool.eq_iff_iff.mpr
  rw [possibleCut,hasCut,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨t,_,ht⟩ := ha (i,true) h
    exact ⟨t,ht⟩
  rintro ⟨t,ht⟩
  have hh := a.valid t X
  rw [ht] at hh
  exact ⟨a.tag t,hh⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
