import FormalProof4FHE.LWE.GSWOneCircularBlockSweepMixtures

/-! # A polynomial for an arbitrary sum of terms supported on few pairs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockSweep
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open ResponseBasis (Pair reference vector firstLevel)
open LocalLevels (phases)

open BlockMean (Uniform SmallMeans)

open BlockMean (Coins profile)
open PairPacking (Supported Packing)

/-! ## Degree estimates for finite sums and affine mixtures -/

section

open Polynomial

def Has (r : ℕ) (f : ℝ → ℝ) :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ ∀ x, f x = p.eval x

theorem constant (r : ℕ) (c : ℝ) : Has r (fun _ ↦ c) := ⟨C c,by simp,by simp⟩

theorem weaken {r d : ℕ} {f : ℝ → ℝ} (hf : Has r f) (h : r ≤ d) : Has d f := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.trans h,he⟩

theorem linear {r : ℕ} {f g : ℝ → ℝ} (hf : Has r f) (hg : Has r g) (w : ℝ) :
    Has (r+1) (fun x ↦ (1-w*x)*f x + w*x*g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hu⟩ := hg
  let T : Polynomial ℝ := C w * X
  have ht : T.natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp)
  have ht' : (1-T).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ht)
  refine ⟨(1-T)*p + T*q,(natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)),?_⟩
  · omega
  · omega
  intro x
  simp [T,he,hu]

variable {J : Type} [Fintype J]

theorem sum {r : ℕ} {f : J → ℝ → ℝ} (hf : ∀ i, Has r (f i)) :
    Has r (fun x ↦ ∑ i, f i x) := by
  choose p hp he using hf
  refine ⟨∑ i, p i,natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ hp i),?_⟩
  intro x
  simp only [he,eval_finsetSum]

theorem mean {r : ℕ} {f : J → ℝ → ℝ} (hf : ∀ i, Has r (f i)) :
    Has r (fun x ↦ 𝔼 i, f i x) := by
  obtain ⟨p,hp,he⟩ := sum hf
  refine ⟨p * C (Fintype.card J:ℝ)⁻¹,natDegree_mul_le.trans (by simpa using hp),?_⟩
  intro x
  simp only [Fintype.expect_eq_sum_div_card,eval_mul,eval_C,← he,div_eq_mul_inv]

end

/-! ## Only the blocks affecting a term contribute to its degree -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Pos" => Fin (dimension k)

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

local notation "Rel" => Finset (Pos × Pos)

noncomputable def active (F : Y → ℝ) (i : I) : Bool :=
  decide (BlockMean.average k (H i) a F ≠ F)

theorem degree (F : Y → ℝ) (w : ℝ) (L : List I) (v : Y) :
    Has (L.filter (active k a H F)).length (fun x ↦ sweep k a H (w*x) F L v) := by
  induction L generalizing v with
  | nil => exact constant _ (F v)
  | cons i L ih =>
    by_cases hi : BlockMean.average k (H i) a F = F
    · have he : active k a H F i = false := by simp [active,hi]
      simp only [List.filter_cons,he,Bool.false_eq_true,ite_false,skip k a H hi]
      exact ih v
    have he : active k a H F i = true := by simp [active,hi]
    simp only [List.filter_cons,he,ite_true,List.length_cons,sweep]
    exact linear (ih v) (mean (fun u : Coins k (H i) ↦
      ih (v + BlockMean.lift k (H i) a u))) w

theorem sweep_sum (x : ℝ) {J : Type} [Fintype J] (F : J → Y → ℝ) (L : List I) :
    sweep k a H x (∑ i, F i) L = ∑ i, sweep k a H x (F i) L := by
  suffices ∀ S : Finset J, sweep k a H x (∑ i ∈ S, F i) L =
      ∑ i ∈ S, sweep k a H x (F i) L from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,← sub_self (0 : Y → ℝ),sub,sub_self,sub_self]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add,ih]

variable [Fintype I]

theorem all (F : Y → ℝ) (w : ℝ) (v : Y) :
    Has (PairPacking.relevant k H a F).card
      (fun x ↦ sweep k a H (w*x) F Finset.univ.toList v) := by
  have hc : (Finset.univ.toList.filter (active k a H F)).length =
      (PairPacking.relevant k H a F).card := by
    rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _ |>.filter _),List.toFinset_filter]
    simp [PairPacking.relevant,active]
  rw [← hc]
  exact degree k a H F w _ v

theorem local_degree {m : ℕ} (hp : Packing H m)
    {V : Rel} {F : Y → ℝ} (hf : Supported k a V F) (w : ℝ) (v : Y) :
    Has V.card (fun x ↦ sweep k a H (w*x) F Finset.univ.toList v) :=
  weaken (all k a H F w v) (PairPacking.count k hp hf)

end

/-! ## Unlimited sums of functions with limited pair interactions -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

local notation "Pos" => Fin (dimension k)

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

local notation "Rel" => Finset (Pos × Pos)

/-- There is no bound on the number or size of the summands. -/
def Expansion (r : ℕ) (F : Y → ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (V : J → Rel) (g : J → Y → ℝ),
    (∀ i, (V i).card ≤ r ∧ Supported k a (V i) (g i)) ∧ F = ∑ i, g i

def Approximates (r : ℕ) (δ : ℝ) (F : Y → ℝ) :=
  ∃ G, Expansion k a r G ∧ ∀ v, |F v - G v| ≤ δ

theorem exact {r : ℕ} {F : Y → ℝ} (hf : Expansion k a r F) :
    Approximates k a r 0 F := ⟨_,hf,by simp⟩

variable [Fintype I]

theorem expansion {m : ℕ} (hp : Packing H m) {r : ℕ} {F : Y → ℝ}
    (hf : Expansion k a r F) (w : ℝ) (v : Y) :
    Has r (fun x ↦ sweep k a H (w*x) F Finset.univ.toList v) := by
  obtain ⟨J,hJ,V,g,hh,rfl⟩ := hf
  simp only [sweep_sum,Finset.sum_apply]
  exact sum (fun i ↦ weaken (local_degree k a H hp (hh i).2 w v) (hh i).1)

theorem approximate {m : ℕ} (hp : Packing H m) {r : ℕ} {δ : ℝ} {F : Y → ℝ}
    (hf : Approximates k a r δ F) (w : ℝ) (v : Y) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ r ∧ ∀ x : ℝ, 0 ≤ w*x → w*x ≤ 1 →
      |sweep k a H (w*x) F Finset.univ.toList v - P.eval x| ≤ δ := by
  obtain ⟨G,hg,hδ⟩ := hf
  obtain ⟨P,hP,he⟩ := expansion k a H hp hg w v
  refine ⟨P,hP,?_⟩
  intro x hx hu
  rw [← he x]
  exact stable k a H hx hu hδ _ v

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockSweep
