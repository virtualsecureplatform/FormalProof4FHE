import FormalProof4FHE.LWE.GSWOneCircularRowTransportBound

/-! # Reports of disjoint mask pairs chosen from the full input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowTransport
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (act Ready)
open ResponseLabel (gap)
open NativeShift (shifted)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_blank)

/-! ## Counting secrets with too few unequal pairs in a reported matching -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)
local notation "pub" => publicSamples k
local notation "Fee" => (1/2:ℝ)^k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

local notation "byKey" => Bits (dimension k) → ViewObserver k

open NativeWord (ones)
open WordSwap (unequal)
local notation "Report" => StoredParity.Circuit.View k →
  (Fin l × Bool ↪ Fin (dimension k))

def short (u : ℕ) (L : Pool) (s : Ks) : Bool :=
  decide ((ones (unequal L s)).card < u)

noncomputable def failure (u : ℕ) (U : Report) : byKey :=
  fun s X ↦ pure (short k u (U X) s)

theorem sufficient (u : ℕ) (L : Pool) (s : Ks) :
    short k u L s = false ↔ u ≤ (ones (unequal L s)).card := by
  simp [short]

theorem entry_cost (u : ℕ) (L : Pool) (s : Ks) :
    Pr[= true | (pure (short k u L s) : ProbComp Bool)].toReal ≤ NativeWord.penalty u
      (unequal L s) := by
  cases ht : short k u L s
  · simp only [probOutput_pure,reduceCtorEq,ite_false,ENNReal.toReal_zero]
    unfold NativeWord.penalty
    positivity
  have hh : (ones (unequal L s)).card < u := of_decide_eq_true ht
  simpa using NativeWord.penalty_large (unequal L s) hh.le

theorem small (hl : 3*(u+k) ≤ l) (U : Report) :
    exception k (failure k u U) ≤ Fee := by
  rw [rate]
  apply Finset.expect_le Finset.univ_nonempty
  intro X _
  refine le_trans (Finset.expect_le_expect (fun s _ ↦ entry_cost k u (U (save X)) s)) ?_
  rw [WordSwap.fair (U (save X)) (NativeWord.penalty u)]
  exact NativeWord.penalty_le hl

theorem report_rank (u : ℕ) (U : Report) :
    (AdviceRank.table k (failure k u U)).rank ≤ N^(l*2) := by
  let a := fun (X : Obs) (L : Pool) ↦ if U (save X) = L then (1:ℝ) else 0
  let b := fun (L : Pool) (s : Ks) ↦ Pr[= true | (pure (short k u L s) : ProbComp Bool)].toReal
  have hs : Fintype.card (Pool) ≤ N^(l*2) := by
    let f := fun L : Pool ↦ (L : Fin l × Bool → Fin N)
    have hf : Function.Injective f := fun L R h ↦ Function.Embedding.ext (congrFun h)
    simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
      Fintype.card_le_of_injective f hf
  refine le_trans (NativeProtocol.factor_rank _ a b ?_) hs
  intro X s
  simp [a,b,failure,ite_mul]

end

/-! ## All possible reports fit the exponential rank allowance -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open NativeWord (ones)
open WordSwap (unequal)

theorem store_rows : N ≤ 2^(6*width (atRoot k)) := by
  have hu : 4*(k+1) ≤ width (atRoot k) :=
    (Mini.Remix.square_bound k).trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)
  rw [dim_formula]
  refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k+1)).le 5)).trans ?_
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem capacity (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) :
    ∀ᶠ i in atTop,
      (dimension i)^(RowSwap.pairs i d * 2) ≤ NativeHints.budget i := by
  filter_upwards [HelperEntropy.projection_space 72,HelperEntropy.space] with i hi hs
  have hu : 4*(i+1) ≤ width (atRoot i) :=
    (Mini.Remix.square_bound i).trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)
  have hw : width (atRoot i) ≤ dimension (atRoot i) := by
    rw [dim_formula]
    exact (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hl : RowSwap.pairs i d * 2 ≤ 12 * dimension (atRoot i) := by
    have := hd (atRoot i)
    unfold RowSwap.pairs
    omega
  refine (Nat.pow_le_pow_left (store_rows i) _).trans ?_
  rw [← pow_mul,NativeHints.budget]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ hl).trans ?_
  rw [show 6*width (atRoot i) * (12*dimension (atRoot i)) =
    72*(width (atRoot i) * dimension (atRoot i)) by ring]
  omega

end

/-! ## Fresh GSW with an input-dependent choice of the available rows -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "gapOf" => advantage (native k) N (publicSamples k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Fee" => (1/2:ℝ)^k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "Block" => Matrix (Fin u) (Fin (count k)) (ZMod (modulus k))
variable {r b : ℕ} {δ : ℝ}

local notation "quota" => NativeHints.budget k

open NativeWord (ones)
open WordSwap (unequal)

/-- The report can use the entire input. Its test on each fixed secret
and the two tests after transport must have the stated gate bounds. -/
def Reported (u l b : ℕ) (D : offer) :=
  ∃ U : (StoredParity.Circuit.View k → (Fin l × Bool ↪ Fin N)),
    (∀ s, Mixture S (failure k u U s) b) ∧
    ∀ s, Covers k u b s D (failure k u U s)

theorem reported_bound (P : Polynomial ℕ)
    (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    {ε : ℝ} (ha : AdviceRank.Bound k (P.eval k) ε)
    (D : offer) (h : Reported k u l (P.eval k) D)
    (hl : 3*(u+k) ≤ l) (hh : N^(l*2) ≤ quota) :
    gapOf D ≤ (δ+δ) + (δ+δ) + (ε + Fee) := by
  obtain ⟨U,hU,hc⟩ := h
  have hr := (report_rank k u U).trans hh
  exact (finite k P hp hδ ha D _ ⟨hc,hU,hr⟩).trans
    (add_le_add le_rfl (add_le_add le_rfl (small k hl U)))

end

section

open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

theorem reports (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hc : ∀ᶠ i in atTop, Reported i (d (atRoot i)) (RowSwap.pairs i d) (P.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨δ,hδ,h⟩ := RowSwap.price d hd hl (queryPoly P) 1
  obtain ⟨ε,hε,ha⟩ := AdviceRank.security (raise_dimension hd hl) P
  have hm := negligible_ofReal_add hδ hδ
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hm hm)
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [hc,h,ha,capacity d hd] with i hc' hi ht hs
  rw [Polynomial.eval_one] at hi
  exact ENNReal.ofReal_le_ofReal (reported_bound i P hi.2 hi.1 ht.2 (D i) hc' le_rfl hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.RowTransport
