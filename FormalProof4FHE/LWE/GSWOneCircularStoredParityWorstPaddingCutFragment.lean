import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPacking

/-! # Union bound over adaptive row selections -/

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

def fragment (b m : ℕ) (X : System k) := ∃ (s : Secret k) (e : Fin m ↪ Edge k), aligns k b s e X


private theorem event_bound {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι]
    (P : α → Prop) (A : ι → α → Prop) (r : ℕ)
    (hc : ∀ x, P x → ∃ i, A i x)
    (hb : ∀ i, Fintype.card {x // A i x} * r ≤ Fintype.card α) :
    (𝔼 x, if P x then (1:ℝ) else 0) * r ≤ Fintype.card ι := by
  let C := fun i ↦ Finset.univ.filter (A i)
  have hu : Finset.univ.filter P ⊆ Finset.univ.biUnion C := by
    intro x hx
    obtain ⟨i,h⟩ := hc x (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hn : (Finset.univ.filter P).card * r ≤ Fintype.card ι * Fintype.card α := by
    refine le_trans (Nat.mul_le_mul_right _ ((Finset.card_le_card hu).trans
      Finset.card_biUnion_le)) ?_
    rw [Finset.sum_mul]
    refine le_trans (b := ∑ _i : ι, Fintype.card α) (Finset.sum_le_sum ?_) (by simp)
    intro i _
    simpa only [C,Fintype.card_subtype] using hb i
  rw [Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast hn

theorem fragment_mass (b d m : ℕ) (hd : (4*b+2)*d ≤ D) :
    uniformMass k {X | fragment k b m X} * (d:ℝ)^m ≤
      ((2:ℝ)^N * ((N:ℝ)*N+1)^m) := by
  let I := Secret k × (Fin m ↪ Edge k)
  have hcount : Fintype.card I ≤ 2^N * (N*N+1)^m := by
    have hj : E₀ ≤ N*N := by
      simpa only [Fintype.card_prod,Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective
    have he := Fintype.card_le_of_injective
      (fun e : Fin m ↪ Edge k ↦ (e : Fin m → Edge k))
      (by intro e g h; apply Function.Embedding.ext; intro i; exact congrFun h i)
    rw [Fintype.card_fun,Fintype.card_fin] at he
    unfold I
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (by simp [Secret]) (he.trans (Nat.pow_le_pow_left (by omega) m))
  have hu := event_bound (fragment k b m) (fun p : I ↦ aligns k b p.1 p.2) (d^m)
    (by rintro X ⟨s,e,h⟩; exact ⟨(s,e),h⟩) (fun p ↦ aligned_count k b d hd p.1 p.2)
  rw [Nat.cast_pow] at hu
  exact hu.trans (by exact_mod_cast hcount)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
