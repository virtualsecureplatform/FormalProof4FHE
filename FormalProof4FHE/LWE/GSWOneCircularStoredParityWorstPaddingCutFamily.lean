import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutNormal

/-! # Fresh circular security from hiding a single cut-code error -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

/-- Noise can be sampled by any finite seed, independently of the two secrets. -/
noncomputable def cutAdvantage {Ω : Type} [Fintype Ω] (F : System k → Bool)
    (j : Edge k) (noise : Ω → (NoiseT)) :=
  𝔼 x : VectorT, 𝔼 s : Secret k, 𝔼 r, cutMean k F j x s (noise r)

private theorem cut_lower_uniform {α : Type} [Fintype α] [Nonempty α] {a : ℝ} {g : α → ℝ}
    (h : ∀ x, a ≤ g x) : a ≤ 𝔼 x, g x := by
  exact (Finset.expect_const (Finset.univ_nonempty (α := α)) a).symm.le.trans
    (Finset.expect_le_expect fun x _ ↦ h x)

theorem cut_advantage_lower {Ω : Type} [Fintype Ω] [Nonempty Ω] (hk : 1 ≤ k)
    (g : System k → Secret k) (p : Picks k) (b : ℕ) (hr : 4 * systemRisk k g p b < 1)
    (hb : 4*b < D) (j : Edge k) (hp : ∀ a, p a ≠ j) (noise : Ω → (NoiseT)) (he : ∀ r i, (mag (noise r i)).natAbs ≤ b) :
    1 < 2 * ((N:ℝ)+1) * cutAdvantage k (accepts k g b) j noise := by
  have h : 1 - 2 * systemRisk k g p b ≤ ((N:ℝ)+1) * cutAdvantage k (accepts k g b) j noise := by
    unfold cutAdvantage
    simp_rw [Finset.mul_expect]
    apply cut_lower_uniform
    intro x
    apply cut_lower_uniform
    intro s
    apply cut_lower_uniform
    intro r
    exact cut_transfer k hk g p j hp b hb (by linarith) x s _ (he r)
  rw [mul_assoc]
  linarith


theorem circular_of_cut_error (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ Q : Polynomial ℕ, ∀ᶠ i in atTop, ∃ j : Edge i,
      ∀ F : System i → Bool, Builds (systemWires i) {F} (J.eval i) →
        ∃ (m : ℕ) (noise : Fin (m+1) → Edge i → ZMod (radixSize i * radixSize i)),
          (∀ r a, (mag (noise r a)).natAbs ≤ Q.eval i) ∧
          2 * ((dimension i:ℝ)+1) * cutAdvantage i F j noise ≤ 1) : Circular := by
  by_contra hn
  obtain ⟨J,ε,hε,hh⟩ := short_of_failure hl hn
  obtain ⟨Q,hQ⟩ := h (testCost (systemCost+J))
  have ht := eventually_small (scaled (4 : Polynomial ℕ) hε)
  obtain ⟨i,⟨g,hg,hr⟩,⟨j,hs⟩,he,hb,hk⟩ :=
    ((hh (Q+size+1)).and_eventually
      (hQ.and (ht.and ((separated_eventually (2*Q)).and (eventually_ge_atTop 1))))).exists
  obtain ⟨p,hp⟩ := avoid_edge i hk j
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one,size_eq] at hr
  have hu := (system_bound i g p (Q.eval i)).trans hr
  have hf := accepts_gates i hk (g ∘ fromSystem i p) (systemCost+J) (fun o ↦ by
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (system_size i hk p).series ((hg o).subst (fromSystem i p))) (Q.eval i)
  obtain ⟨m,noise,hn',ha⟩ := hs _ hf
  norm_num at he hb
  exact (cut_advantage_lower i hk _ p (Q.eval i) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)) he)
    (by omega) j hp noise hn').not_ge ha

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
