import FormalProof4FHE.LWE.GSWOneCircularPricedMasksCompression

/-! # Bounding rare disagreements on a uniform stored input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PricedMasks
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
open TFHE.NoiseBounds
open Mini.Remix (atRoot)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshEntropy (reserve)
open VisibleBodies (Fits)
open InsideBudget (rows)

open BinaryAux (compressedView)
open PairBalance (test)
open NativeHints (translated record adjust)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open JointCompression (Close gap selected project)
open InternalCounts (Ordinary reader reader_bound active)
open MaskBounds (Given)

/-! ## Charging a polynomial upper bound only on the independent uniform law -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
variable {S : Type} [Fintype S]
local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T
local notation "Pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "stampAt" T:arg s:arg => NativeHints.adjust k T (NativeHints.record k T s)
local notation "adj" D:arg s:arg u:arg => NativeHints.observeBody k D s u
local notation "bodyOf" => NativeHints.body k
local notation "upper" => NativeHints.upperPart k
variable {m d b r g : ℕ} {ε ρ e : ℝ}

theorem ordinary (ho : Ordinary k (reserve k r) g ρ) {G : offer} (hG : Mixture wire G g)
    (T : Rows) (ht : reserve k r ≤ T.card) :
    (𝔼 s, score (translated k s (stampAt T s)) G) ≤ ρ + score fair G := by
  have hn := Finset.card_le_univ T
  rw [Fintype.card_fin] at hn
  have hh : Fintype.card (out T) * 2^(reserve k r) ≤ 2^N := by
    simp only [NativeHints.Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      Finset.card_compl,Fintype.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := ho _ hh (record k T) (adjust k T) (fun _ ↦ G) (fun _ ↦ hG)
  apply sub_le_iff_le_add.mp
  conv_lhs =>
    rhs
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Ks))) Finset.univ_nonempty (score fair G)]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.expect_le_expect fun _ _ ↦ le_abs_self _).trans hu

theorem compare (hk : 1 ≤ k) (h : Close k r g ε) (ho : Ordinary k (reserve k r) g ρ)
    {D G : offer} (hD : Mixture wire D g) (hG : Mixture wire G g)
    (T : Rows) (ht : reserve k r ≤ T.card) (hf : Fits k T.card m d b r)
    (hw : Given k T D m d b e G) :
    (𝔼 s, |adj D s (bodyOf T s + upper T s) - adj D s (bodyOf T s)|) ≤
      (ε+ε) + ((MaskBounds.error k + e) + (ε + (ρ + score fair G))) := by
  have hh := compress k h (fun _ : Ks ↦ 1/Keys) (fun _ ↦ by positivity) id (fun s ↦ stampAt T s)
    (fun s ↦ reader k T D s (upper T s)) (fun s ↦ reader k T D s 0) (fun _ ↦ G)
    (fun s ↦ reader_bound k T hD s _) (fun s ↦ reader_bound k T hD s _) (fun _ ↦ hG)
    (δ := MaskBounds.error k + e)
  have hold : (∑ _s : Ks, (1/Keys)) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ (by positivity)]
  rw [JointCompression.gap,PublicSplit.weight,hold,one_mul,one_mul,PublicSplit.weight] at hh
  simp only [id_eq,InternalCounts.at_key,fun s ↦ (InternalCounts.merge k T s).1,
    fun s ↦ (InternalCounts.merge k T s).2] at hh
  refine le_trans (hh ?_) (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (ordinary k ho hG T ht))))
  intro C V
  rw [JointCompression.selected,PublicSplit.weight,PublicSplit.weight]
  exact MaskBounds.internal k hk T hf hw C (fun l u ↦ save (V u + adjust k T l))

theorem finite (hk : 1 ≤ k) (h : Close k r g ε) (ho : Ordinary k (reserve k r) g ρ)
    {D G : offer} (hD : Mixture wire D g) (hG : Mixture wire G g)
    (T : Rows) (hf : Fits k T.card m d b r) (hw : Given k T D m d b e G) :
    adv D ≤ (NativeHints.penalty k + (ρ+ρ)) +
      ((ε+ε) + ((MaskBounds.error k + e) + (ε + (ρ + score fair G)))) := by
  have ht : reserve k r ≤ T.card := by
    have hx := hf.2
    unfold reserve
    unfold VisibleBodies.limit at hx
    omega
  have hx := (NativeHints.residual_bound k T D).trans
    (add_le_add le_rfl (InternalCounts.labeled k ho hD T ht))
  have hh : NativeHints.internalGap k T D ≤ _ :=
    (Finset.abs_expect_le _ _).trans (compare k hk h ho hD hG T ht hf hw)
  linarith only [(abs_le.mp hx).2,hh]

end

/-! ## Charging only the uniform probability of a polynomial test -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

open Operational (Reusable Through)

local notation "model" i:arg => GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)

open VisibleBounds (block)

def Rare (G : ∀ i, ViewObserver i) :=
  negligible (fun i ↦ ENNReal.ofReal (score (model i) (G i)))

def Marked (dims : ℕ → ℕ) (D G : ∀ i, ViewObserver i) (e : ℕ → ℝ) :=
  ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ), Fits i T.card m d b (dims (atRoot i)) ∧
    Given i T (D i) m d b (e i) (G i)

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P Q : Polynomial ℕ) (D G : ∀ i, ViewObserver i)
    (hD : Small D P) (hG : Small G Q) (hg : Rare G)
    (e : ℕ → ℝ) (he : negligible (fun i ↦ ENNReal.ofReal (e i))) (ht : Marked dims D G e) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,ρ,hε,hρ,h⟩ := InternalCounts.bounds dims hd hl (P+Q)
  have hv := negligible_ofReal_add NativeHints.penalty_small (negligible_ofReal_add hρ hρ)
  have hw := negligible_ofReal_add MaskBounds.decay he
  have hr := negligible_ofReal_add hε (negligible_ofReal_add hρ hg)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hv
    (negligible_ofReal_add (negligible_ofReal_add hε hε) (negligible_ofReal_add hw hr)))
  filter_upwards [eventually_ge_atTop 1,h,ht] with i hi hu hh
  obtain ⟨T,m,d,b,hf,hw⟩ := hh
  rw [Polynomial.eval_add] at hu
  have hfD := IntervalCover.Circuit.Gates.Decode.budget (hD i) (Nat.le_add_right _ (Q.eval i))
  have hfG := IntervalCover.Circuit.Gates.Decode.budget (hG i) (Nat.le_add_left _ (P.eval i))
  exact ENNReal.ofReal_le_ofReal (finite i hi hu.1 hu.2 hfD hfG T hf hw)

def Eligible (D G : ∀ i, ViewObserver i) (e : ℕ → ℝ) :=
  ∀ᶠ i in atTop, ∃ T : Sets i, VisibleBounds.target i ≤ T.card ∧
    Given i T (D i) (count i) (block i) (rows i) (e i) (G i)

/-- Only the two stored observers have a circuit budget.
The upper and lower bounds can be chosen separately for every exterior input. -/
theorem combined_family (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P Q : Polynomial ℕ) (D G : ∀ i, ViewObserver i), Small D P → Small G Q → Rare G →
      ∀ e : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (e i)) → Eligible D G e →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun P Q D G hD hG hg e he hh ↦
    security twoWidths twoWidths_fits hl P Q D G hD hG hg e he ?_⟩
  filter_upwards [VisibleBounds.many,hh] with i hi hs
  obtain ⟨T,hT,hw⟩ := hs
  exact ⟨T,_,_,_,⟨hi.1,(VisibleBounds.limit_eq i).le.trans hT⟩,hw⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PricedMasks
