import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTest

/-! # Choosing the decoder away from a prescribed code coordinate -/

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

theorem avoid_edge (hk : 1 ≤ k) (j : Edge k) : ∃ p : Picks k, ∀ a, p a ≠ j := by
  let n := (k+1)^5
  have hn : N = 2*n := by change 2*n*1 = _; rw [mul_one]
  have hr : r₀ + 1 ≤ n*n := by
    unfold publicSamples GSWQuadraticPreimageParameters.growth
    rw [hn]
    unfold n scale
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  let pair : Fin n × Fin n → Edge k := fun z ↦
    ⟨(⟨z.1.val,by omega⟩,⟨n+z.2.val,by omega⟩),by change z.1.val < n + z.2.val; omega⟩
  have hp : Function.Injective pair := by
    intro x y h
    have h₁ := congrArg (fun p : Edge k ↦ p.val.1.val) h
    have h₂ := congrArg (fun p : Edge k ↦ p.val.2.val) h
    exact Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_left_cancel (show n+x.2.val = n+y.2.val from h₂)))
  let u : Fin (r₀+1) ↪ Edge k :=
    ((Fin.castLEEmb hr).trans finProdFinEquiv.symm.toEmbedding).trans ⟨pair,hp⟩
  let v := Equiv.swap (u (Fin.last r₀)) j
  refine ⟨Fin.castSuccEmb.trans (u.trans v.toEmbedding),?_⟩
  intro a ha
  have hv : v (u a.castSucc) = v (u (Fin.last r₀)) := by
    rw [show v (u (Fin.last r₀)) = j from Equiv.swap_apply_left _ _]
    exact ha
  exact (Fin.ne_of_lt (Fin.castSucc_lt_last a)) (u.injective (v.injective hv))


def toggle (j : Edge k) (v : Edge k → Bool) : Edge k → Bool :=
  Function.update v j (!v j)

def cutDecision (F : System k → Bool) (j : Edge k) (C : Coefficients k)
    (s : Secret k) (e : NoiseT) : ℝ :=
  (if F (cutSystem k C s e (cutBits k s)) then 1 else 0) -
    (if F (cutSystem k C s e (toggle k j (cutBits k s))) then 1 else 0)

theorem cut_decision_bound (hk : 1 ≤ k) (g : System k → Secret k) (p : Picks k)
    (j : Edge k) (hp : ∀ a, p a ≠ j) (b : ℕ) (hb : 4*b < D)
    (s : Secret k) (e : NoiseT) (he : ∀ i, (mag (e i)).natAbs ≤ b) :
    1 - 2 * systemRisk k g p b ≤ 𝔼 C, cutDecision k (accepts k g b) j C s e := by
  unfold systemRisk
  rw [← restrict_uniform k p,← Fintype.expect_equiv (Equiv.subRight (incident k))
    (fun C ↦ if universalAt k g p b (restrictMasks k p (C - incident k)) then (0:ℝ) else 1)
    (fun C ↦ if universalAt k g p b (restrictMasks k p C) then (0:ℝ) else 1) (fun _ ↦ rfl)]
  conv_lhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ)]
  rw [Finset.mul_expect,← Finset.expect_sub_distrib]
  apply Finset.expect_le_expect
  intro C _
  by_cases h : universalAt k g p b (restrictMasks k p (C - incident k))
  · have ht : toggle k j (cutBits k s) ≠ cutBits k s := by
      intro hh
      have hx := congrFun hh j
      simp [toggle] at hx
    have hm := cut_correct k hk g p b hb C h s e he
    rw [ite_eq_left h,cutDecision,ite_eq_left ((hm _ (fun _ ↦ rfl)).mpr rfl),
      ite_eq_right (mt (hm (toggle k j (cutBits k s)) (fun a ↦ by simp [toggle,hp a])).mp ht)]
    norm_num
  rw [ite_eq_right h,cutDecision]
  split <;> split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
