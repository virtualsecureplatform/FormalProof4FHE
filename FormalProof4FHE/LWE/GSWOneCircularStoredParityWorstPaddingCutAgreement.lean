import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutXorBound

/-! # How many secrets can match one branch on a fixed transcript? -/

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

def agreesOn (a : CutBranch k) (X : System k) (s : Secret k) :=
  branchRule k a s X = cutBits k s

private theorem agreement_product (a : CutBranch k) (X : System k) (s t : Secret k)
    (hs : agreesOn k a X s) (ht : agreesOn k a X t) (j : Edge k) :
    xor (xor (s j.val.1) (t j.val.1)) (xor (s j.val.2) (t j.val.2)) =
      xor (s (a.pivot j)) (t (a.pivot j)) := by
  have h : ∀ b c d e f' g l : Bool, xor b l = xor c d → xor e l = xor f' g →
      xor (xor c f') (xor d g) = xor b e := by decide
  exact h _ _ _ _ _ _ (a.label X j) (congrFun hs j) (congrFun ht j)

theorem agreement_count (a : CutBranch k) (X : System k) :
    Fintype.card {s // agreesOn k a X s} ≤ N+1 := by
  let A := {s // agreesOn k a X s}
  by_cases h : Nonempty A
  · let t := Classical.choice h
    let coord := fun (i : Fin N) (s : A) ↦ xor (s.val i) (t.val i)
    let U := insert (fun _ : A ↦ false) (Finset.univ.image coord)
    have hu : U.card ≤ N+1 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        (Finset.card_image_le.trans (by simp)))
    have hm (i : Fin N) : coord i ∈ U :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem coord (Finset.mem_univ i))
    have hz : (fun _ : A ↦ false) ∈ U := Finset.mem_insert_self _ _
    apply le_trans _ hu
    apply xor_separation_bound U hz
    · intro f hf g hg
      have pair (j : Edge k) :
          (fun s ↦ xor (coord j.val.1 s) (coord j.val.2 s)) ∈ U := by
        have he : (fun s ↦ xor (coord j.val.1 s) (coord j.val.2 s)) = coord (a.pivot j) :=
          funext fun s ↦ agreement_product k a X _ _ s.property t.property j
        rw [he]
        exact hm _
      rcases Finset.mem_insert.mp hf with rfl|hf
      · simpa using hg
      rcases Finset.mem_insert.mp hg with rfl|hg
      · simpa using (show f ∈ U from Finset.mem_insert_of_mem hf)
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hg
      rcases lt_trichotomy i l with hil|hil|hil
      · exact pair ⟨(i,l),hil⟩
      · subst l; simpa using hz
      simp_rw [Bool.xor_comm (coord i _)]
      exact pair ⟨(l,i),hil⟩
    intro s u hsu
    obtain ⟨i,hne⟩ := Function.ne_iff.mp (show s.val ≠ u.val from fun e ↦ hsu (Subtype.ext e))
    refine ⟨coord i,hm i,?_⟩
    unfold coord
    cases t.val i <;> simp [hne]
  have he : IsEmpty A := not_nonempty_iff.mp h
  exact (Fintype.card_eq_zero_iff.mpr he).le.trans (Nat.zero_le _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
