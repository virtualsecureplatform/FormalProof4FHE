import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointFamily

/-! # What exposing the shifted error would reveal -/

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

abbrev visibleEdges (b : ℕ) (z : NoiseT) (p : Edge k) := b < (mag (z p)).natAbs

def visibleBits (b : ℕ) (z : NoiseT) : Secret k :=
  fun i ↦ decide (∃ p : Edge k, (p.val.1 = i ∨ p.val.2 = i) ∧ visibleEdges k b z p)

theorem digit_separation (hk : 1 ≤ k) : (mag (embedDigit k 1)).natAbs = D := by
  have hd : 1 < D := by
    rw [Disclosure.Selective.Counts.radix_size k hk]
    exact Nat.one_lt_two_pow (by unfold scale; omega)
  rw [embed_norm,LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hd,min_eq_left (by omega),mul_one]

theorem visible_pair (hk : 1 ≤ k) (b : ℕ) (hb : 2*b < D) (s : Secret k)
    (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b) (p : Edge k) :
    visibleEdges k b (shiftedError k s e) p ↔ s p.val.1 = true ∧ s p.val.2 = true := by
  have h₁ : b < (mag (embedDigit k 1 + e p)).natAbs := by
    have h := centeredRepr_sub_natAbs_le (embedDigit k 1 + e p) (e p)
    rw [add_sub_cancel_right,digit_separation k hk] at h
    have := he p
    omega
  have h₀ := (he p).not_gt
  cases hx : s p.val.1 <;> cases hy : s p.val.2 <;>
    simp [visibleEdges,shiftedError,productBit,binaryEmbed,hx,hy,h₀,h₁]

theorem visible_recovery (hk : 1 ≤ k) (b : ℕ) (hb : 2*b < D) (s : Secret k)
    (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b)
    (hs : ∃ i j, i ≠ j ∧ s i = true ∧ s j = true) :
    visibleBits k b (shiftedError k s e) = s := by
  obtain ⟨u,v,huv,hu,hv⟩ := hs
  funext i
  rw [Bool.eq_iff_iff,visibleBits,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,ht⟩
    obtain ⟨hx,hy⟩ := (visible_pair k hk b hb s e he p).mp ht
    rcases hp with rfl|rfl <;> assumption
  intro hi'
  obtain ⟨j,hj,hsj⟩ : ∃ j, i ≠ j ∧ s j = true := by
    by_cases h : i = u
    · exact ⟨v,h ▸ huv,hv⟩
    exact ⟨u,h,hu⟩
  rcases lt_or_gt_of_ne hj with h|h
  · exact ⟨⟨(i,j),h⟩,Or.inl rfl,(visible_pair k hk b hb s e he _).mpr ⟨hi',hsj⟩⟩
  exact ⟨⟨(j,i),h⟩,Or.inr rfl,(visible_pair k hk b hb s e he _).mpr ⟨hsj,hi'⟩⟩

theorem separated_eventually (Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, 2 * Q.eval i < radixSize i := by
  filter_upwards [eventually_polynomial_lt (2*Q),eventually_ge_atTop 1] with i h hi'
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat] at h
  rw [Disclosure.Selective.Counts.radix_size i hi']
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold scale; omega))

theorem visible_exceptions (hk : 1 ≤ k) (b : ℕ) (hb : 2*b < D)
    (e : Secret k → (NoiseT)) (he : ∀ s j, (mag (e s j)).natAbs ≤ b) :
    (Finset.univ.filter (fun s : Secret k ↦
      visibleBits k b (shiftedError k s (e s)) ≠ s)).card ≤ N+1 := by
  let unitBit : Fin N → Secret k := fun i j ↦ decide (j = i)
  let U := Finset.univ.image unitBit
  have hU : U.card ≤ N := Finset.card_image_le.trans (by simp)
  refine le_trans (b := (insert (fun _ ↦ false) U).card) (Finset.card_le_card ?_)
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hU))
  intro s hs
  have hx := (Finset.mem_filter.mp hs).2
  by_cases h : ∃ i, s i = true
  · obtain ⟨i,hi'⟩ := h
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    funext j
    rw [Bool.eq_iff_iff]
    simp only [unitBit,decide_eq_true_eq]
    refine ⟨fun hji ↦ hji.symm ▸ hi',fun hj ↦ ?_⟩
    by_contra hji
    exact hx (visible_recovery k hk b hb s (e s) (he s) ⟨j,i,hji,hj,hi'⟩)
  have hz : s = fun _ ↦ false := by
    funext i
    cases hsi : s i
    · rfl
    exact (h ⟨i,hsi⟩).elim
  exact Finset.mem_insert.mpr (Or.inl hz)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
