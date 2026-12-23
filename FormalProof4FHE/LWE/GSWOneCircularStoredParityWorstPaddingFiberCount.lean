import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingFiberSeparate

/-! # A linear bound on the number of compatible binary secrets -/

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

variable {I : Type} [Fintype I] (a : I → Secret k)

def cap := 2*(N+1)

noncomputable def solutions (X : System k) (b : ℕ) :=
  Finset.univ.filter (fun s : Secret k ↦ consistent k s X b)

theorem fiber_count (X : System k) (b : ℕ) (ht : cap k * cap k < D)
    (hb : 2 * (cap k * cap k * b) < D) :
    (solutions k X b).card < cap k := by
  by_contra! h
  obtain ⟨J,hJ,hc⟩ := Finset.exists_subset_card_eq h
  let r := cap k
  let A := fun t : ↥J ↦ (t.val : Secret k)
  have hg (t : ↥J) : consistent k (A t) X b := (Finset.mem_filter.mp (hJ t.property)).2
  let U := fun (u : ↥J → Fin (r+1)) (t : ↥J) ↦ (u t).val
  have hU (u) : tally (U u) ≤ r*r := by
    refine le_trans (b := ∑ _ : ↥J, r) (Finset.sum_le_sum fun t _ ↦ Nat.le_of_lt_succ (u t).isLt) ?_
    simp [hc,r]
  let F : (↥J → Fin (r+1)) → Fin (r*r+1) × (Fin N → Fin (r*r+1)) := fun u ↦
    (⟨tally (U u),Nat.lt_succ_of_le (hU u)⟩,
      fun i ↦ ⟨tally (keep k A (U u) i),Nat.lt_succ_of_le ((keep_le k A _ _).trans (hU u))⟩)
  have hin : Function.Injective F := by
    intro u v he
    have ha : balanced k A (U u) (U v) :=
      ⟨congrArg Fin.val (congrArg Prod.fst he),
        fun i ↦ congrArg Fin.val (congrFun (congrArg Prod.snd he) i)⟩
    have hu := balanced_equal k A X b hg Subtype.val_injective (U u) (U v) ha
      ((hU u).trans_lt ht) ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right b (hU u))).trans_lt hb)
    exact funext fun t ↦ Fin.ext (congrFun hu t)
  have hh := Fintype.card_le_of_injective F hin
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,hc] at hh
  have he : (r+1)^r ≤ (r*r+1)^(N+1) := by
    rw [pow_succ',show r = cap k from rfl]
    exact hh
  have hu : r*r+1 < (r+1)^2 := by
    have hr : 0 < r := by unfold r cap; omega
    nlinarith
  have hl : (r*r+1)^(N+1) < ((r+1)^2)^(N+1) :=
    Nat.pow_lt_pow_left hu (Nat.succ_ne_zero _)
  rw [← pow_mul] at hl
  exact hl.not_ge he

noncomputable def capPoly := 2*(size+1)

theorem cap_eval : capPoly.eval k = cap k := by
  simp only [capPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,size_eq,cap]

theorem fiber_eventually (Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ X : System i, (solutions i X (Q.eval i)).card < cap i := by
  filter_upwards [separated_eventually (capPoly*capPoly*(Q+1))] with i h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,cap_eval] at h
  rw [mul_add,mul_one] at h
  intro X
  exact fiber_count i X _ (by omega) (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
