import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitCount

/-! # Partial recovery from outputs with polynomial translation rank -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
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
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


def FeaturesOn : Prop :=
  ∀ j ∈ S, ∀ b : Bool, ∃ (u : Batch k → Y → Fin r → ℝ) (v : RightFn),
    ∀ a z w, (if f (save (a + (0,expand k (w-z)))) j = b then (1:ℝ) else 0) =
      u a z ⬝ᵥ v w

theorem extend_bits (h : FeaturesOn k r f S) (hn : S.Nonempty) :
    ∃ g : Guess k, BitFeatures k r g ∧ (∀ v, takeBits k S (g v) = takeBits k S (f v)) ∧
      ∀ b, (∀ i, Builds (wires k) {fun v ↦ f v i} b) →
        ∀ i, Builds (wires k) {fun v ↦ g v i} b := by
  obtain ⟨a,ha⟩ := hn
  let p := fun i : I ↦ if i ∈ S then i else a
  have hp (i : I) : p i ∈ S := by unfold p; split <;> assumption
  refine ⟨fun v i ↦ f v (p i),fun i ↦ h (p i) (hp i),?_,fun _ hf i ↦ hf (p i)⟩
  intro v
  funext i
  simp [takeBits,p,i.property]

open Filter

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (P : Polynomial ℕ) (sets : ∀ j, Finset (Fin (dimension j)))

include hl hf in
theorem partial_secure (hn : ∀ j, (sets j).Nonempty)
    (hs : ∀ᶠ j in atTop, 2*j ≤ (sets j).card) (hm : ∀ j, FeaturesOn j (P.eval j) (F j) (sets j)) :
    negligible (fun j ↦ ENNReal.ofReal (partialWin j (F j) (sets j))) := by
  choose G hg he hb using fun j ↦ extend_bits _ _ _ _ (hm j) (hn j)
  have hq : Quiet G sets := by
    intro d
    obtain ⟨g,hg',hu,h⟩ := local_parity hl B G (fun j ↦ hb j _ (hf j)) P hg d
    exact ⟨g,hg',hu,fun j s _ ↦ h j s⟩
  have hu := quiet_secure G sets hs hq
  simpa only [partialWin,he] using hu

include hl hf in
theorem polynomial_secure (hm : ∀ j, BitFeatures j (P.eval j) (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  let s := fun j ↦ (Finset.univ : Finset (Fin (dimension j)))
  have hs (j : ℕ) : 2*j ≤ (s j).card := by
    simp only [s,Finset.card_univ,Fintype.card_fin]
    change 2*j ≤ 2 * (j+1)^5 * 1
    have := Nat.le_self_pow (show 5 ≠ 0 by decide) (j+1)
    omega
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (partial_ge j (F j) (s j)))
    (partial_secure hl B F hf P s (fun _ ↦ Finset.univ_nonempty)
      (Eventually.of_forall hs) (fun j i _ ↦ hm j i))

def SimpleBit (j : I) : Prop := FeaturesOn k r f {j}

noncomputable def simpleCount :=
  (Finset.univ.filter (fun j : I ↦ SimpleBit k r f j)).card

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
