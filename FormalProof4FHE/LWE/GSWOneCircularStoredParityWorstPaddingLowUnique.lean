import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSyndromeTradeoff

/-! # Simultaneous decoding forces uniqueness using only low digits -/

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

def offsetBody (s : Secret k) (a : VectorT) (p : Edge k) (e : T) :=
  dotProduct (binaryEmbed s) a + embedDigit k (productBit k s p) + e

theorem align_row (s t : Secret k) (hne : s ≠ t) (a : VectorT) (p : Edge k) (e d : T)
    (he : lower k (offsetBody k s a p e) = lower k (offsetBody k t a p d)) :
    ∃ c : Fin N → T, (∀ i, lower k (c i) = lower k (a i)) ∧
      offsetBody k s c p e = offsetBody k t c p d := by
  obtain ⟨i,hneI⟩ := Function.ne_iff.mp hne
  let z := offsetBody k t a p d - offsetBody k s a p e
  have hz : lower k z = 0 := by rw [show z = _ - _ from rfl,map_sub,he,sub_self]
  let u := if s i then z else -z
  have hu : lower k u = 0 := by simp [u,hz,apply_ite (lower k)]
  let r : Fin N → T := fun j ↦ if i = j then u else 0
  refine ⟨a + r,fun j ↦ ?_,?_⟩
  · simp [r,apply_ite (lower k),hu]
  have h (v : Secret k) (b : T) : offsetBody k v (a+r) p b =
      offsetBody k v a p b + (if v i then u else 0) := by
    rw [offsetBody,dotProduct_add]
    have hr : dotProduct (binaryEmbed v) r = (if v i then u else 0) := by
      simp [r,dotProduct,mul_ite,binaryEmbed]
    rw [hr,offsetBody]
    abel
  rw [h,h]
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hneI
  all_goals simp [u,hs,z]

def fitsLow (s : Secret k) (X : System k) (b : ℕ) :=
  ∀ p, ∃ e : T, (mag e).natAbs ≤ b ∧
    lower k (offsetBody k s (X p).1 p e) = lower k (X p).2

theorem low_unique (g : System k → Secret k) (p : Picks k) (b : ℕ) (X : System k)
    (h : universalAt k g p b (projection k p X)) (s t : Secret k)
    (hs : fitsLow k s X b) (ht : fitsLow k t X b) : s = t := by
  by_contra hn
  choose e hes he using hs
  choose d hdt hd using ht
  choose c hc heq using fun j ↦ align_row k s t hn (X j).1 j (e j) (d j)
    ((he j).trans (hd j).symm)
  let Y₀ := equations k c s e
  have hp : projection k p Y₀ = projection k p X := by
    funext j i
    exact hc (p j) i
  have hy : Y₀ = equations k c t d := by
    funext j
    exact Prod.ext rfl (heq j)
  apply hn
  have h₁ : g Y₀ = s := h Y₀ hp s (by
    intro j
    simpa only [Y₀,residual,equations,add_sub_cancel_left] using hes j)
  exact h₁.symm.trans (h Y₀ hp t (by
    rw [hy]
    intro j
    simpa only [residual,equations,add_sub_cancel_left] using hdt j))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
