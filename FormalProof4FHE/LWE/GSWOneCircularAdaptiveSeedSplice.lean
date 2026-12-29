import FormalProof4FHE.LWE.GSWOneCircularLabeledProjectionSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeAuxSplice

/-! # A split of the interval experiment at the mutable columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveSeed
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeParity (offset)
open OuterLWE (value)
open IntervalCover (noise)
open FreeSet (aux)
open DigitSlice (Observers)
open IntervalBits (loss band)
open IntervalFifteen (price)
open PrecisionBudget (span)
open LocalInterval (Partition block expand)
open ParityGrid (Place encode free)

open LocalLevels (proxy)
open SeedBudget (Fits extra localIndex localDepth globalDepth)

open NativeAux (mix mixedMask combine combined)
open LabeledProjection (Simulates)
open IntervalCover.Circuit.Gates.Decode (unpack)
open SeedMeasurements (Covered Observes)

/-! ## Splitting the independent interval columns under a single secret -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k

local notation "w" => width (FreeSet.index k)

local notation "S" => StoredParity.Circuit.wires k

local notation "adj" => IntervalDepth.observe k (noise k)
local notation "Mask" => PlantedMasks.Mask k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "pick" => Fin (count k) → Bool
local notation "V₀" => OuterLWE.draw k (noise k) (FreeSet.index k) (aux k)
local notation "trial" => LabeledProjection.raw k
local notation "Noise" => ProbComp.sampleIID (count k) (noise k)
variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)

open FormalProof4FHE.BlockBinary

theorem noise_select (h : Fin M → Bool) (F : Y → ℝ) :
    expectation Noise (fun e ↦ expectation Noise (fun f ↦ F (mix k h f e))) =
      expectation Noise F := by
  let τ := fun z : Y × Y ↦ (mix k h z.2 z.1, mix k h z.1 z.2)
  have hi : Function.Involutive τ := by
    intro z
    apply Prod.ext <;> funext j <;> cases b : h j <;> simp [τ,NativeAux.mix,b]
  have hp (e f : Y) : probOutput Noise e * probOutput Noise f =
      probOutput Noise (mix k h f e) * probOutput Noise (mix k h e f) := by
    simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases b : h i <;> simp [NativeAux.mix,b,mul_comm]
  conv_rhs =>
    arg 2
    change fun e ↦ F e
    ext e
    rw [← expectation_const Noise (F e)]
  unfold expectation
  simp_rw [Finset.mul_sum,← mul_assoc,← ENNReal.toReal_mul]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.ofBijective _ hi.bijective) _ _ fun z ↦ ?_
  exact congrArg (fun a : ℝ≥0∞ ↦ a.toReal * F (mix k h z.2 z.1)) (hp z.1 z.2)

def stage (h : pick) (D : offer) (s : Ks) (bdy : Y) : offer :=
  fun y ↦ trial s (0,bdy) >>= combined k h D y

theorem stage_small (h : pick) (D : offer) {b : ℕ} (hd : Mixture S D b)
    (s : Ks) (bdy : Y) : Mixture S (stage k h D s bdy) b := by
  have hw (x : view) : Builds S (pull (fun y ↦ combine k h y x) S) 0 := by
    simp_rw [NativeAux.combine_flip k h]
    exact Affine.Digits.Splice.wire k _ _
  simpa only [zero_add] using! IntervalCover.Circuit.randomized
    (trial s (0,bdy)) (fun x y ↦ combine k h y x) D hw hd

theorem pair_law (h : pick) (D : offer) (s : Ks) (v w' : Y) :
    adj (stage k h D s w') s v = adj D s (mix k h w' v) := by
  simp only [IntervalDepth.observe,NativePublic.run,liftObserver,stage,Extrapolate.score,
    LabeledProjection.raw,Tangent.Twin.fixed,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,PartialSearch.event,expectation_pure,
    Prod.mk_add_mk,add_zero,NativeAux.combined,NativeAux.combine,unpack,readView_storeTranscript,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,NativeAux.select_shift]
  let F := fun (A : Mask) (e : Y) ↦
    Pr[= true | D (save (A,binaryEmbed s ᵥ* A + e + mix k h w' v))].toReal
  refine Eq.trans ?_ (NativeAux.mask_select k h (fun A ↦ expectation Noise (F A)))
  apply Finset.expect_congr rfl
  intro A _
  rw [HelperEntropy.exchange]
  apply Finset.expect_congr rfl
  intro B _
  exact noise_select k h (F (mixedMask k h B A))

def observed (h : pick) (D : offer) (z : Obs) : offer := combined k h D (save z)

theorem size (h : pick) (D : offer) {b : ℕ} (hd : Mixture S D b) (z : Obs) :
    Mixture S (observed k h D z) b := (NativeAux.combined_small k h D hd).1 _

noncomputable def partialScore (h : pick) (D : offer) (s : Ks) (z : Obs) (v : Y) :=
  expectation V₀ (fun X ↦ adj (observed k h D (X s + z)) s v)

theorem phase (D : offer) (s : Ks) (z : Obs) :
    value k µ D s z = adj D s (offset s z) := by
  rw [value,NativeParity.offset_run]
  rfl

theorem change (h : pick) (D : offer) {b : ℕ} (hd : Mixture S D b)
    {ε : ℝ} (hc : ∀ F : offer, Mixture S F b → Simulates k F ε)
    (s : Ks) (z : Obs) (v : Y) :
    |adj D s (mix k h v (offset s z)) - partialScore k h D s z v| ≤ ε := by
  have hp := hc _ (stage_small k h D hd s v) s z
  rw [phase,pair_law] at hp
  refine le_trans (le_of_eq ?_) hp
  refine congrArg (fun a ↦ |adj D s (mix k h v (offset s z)) - a|) ?_
  unfold partialScore OuterLWE.predicted
  refine congrArg (expectation _) (funext fun X ↦ ?_)
  change adj (observed k h D (X s + z)) s v =
    score (trial s (0,v)) (observed k h D (X s + z))
  rw [LabeledProjection.actual_eq]
  rfl

end

/-! ## Complete access before selecting the remaining observations -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Col" => Fin (count k)

local notation "D₀" => aux k

variable {j a : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => block k e
local notation "seed" => Bits (free j (a+2))
local notation "key" => encode (expand k e ι)
local notation "rel" => LocalLevels.delta k e ι
local notation "hcut" => cutoff k ≤ width k - band k

local notation "image" => BinaryAux.Image k (aux k)
local notation "r" => FreeSet.rounds k
local notation "L" => span k

noncomputable def watch (H : Rows) (r' : ℕ) (c : Col) :=
  decide (LocalLevels.Affected k H r' c (W-1))

local notation "which" => watch k (block k e) a

theorem absent (hk : hcut) (l s : Ks) (c : Col) (hc : which c = false) :
    rel l s c = 0 := by
  by_cases h : LocalLevels.Internal k T c
  · obtain ⟨i,u,p,hp,rfl⟩ := h
    refine LocalLevels.top k e ι hk l s hp ?_
    by_contra! h
    have he : LocalLevels.Affected k T a (levelRow k (i,u.succ) p) (W-1) :=
      ⟨i,u,p,hp,rfl,by omega⟩
    exact Bool.noConfusion ((decide_eq_true he).symm.trans hc)
  exact LocalLevels.outside k e ι l s h

theorem restored (hk : hcut) (l s : Ks) (v : Y) :
    mix k which (v + rel l s) v = v + rel l s := by
  funext c
  cases hx : which c
  · simp [NativeAux.mix,hx,absent k e ι hk l s c hx]
  simp [NativeAux.mix,hx]

def charge (b : ℕ) := (5*L+7)*D₀ + b

theorem label_budget (b : ℕ) : Fintype.card (image × Bits b) ≤ 2^charge k b := by
  rw [charge,pow_add,pow_mul 2 (5*L+7) D₀,Fintype.card_prod]
  simp only [BinaryAux.Image,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (SeedBudget.sizeBound k) _)

def Prepared (b : ℕ) (F : offer) := ∀ z : Obs, Covered k e ι (observed k which F z) b

theorem seen {F : offer} {b : ℕ} (h : Prepared k e ι b F) (l : Ks) (G : image → Obs) :
    ∃ (a' : image → seed → Bits b) (v : image → Bits b → Y),
      ∀ t x, SeedMeasurements.Similar k (observed k which F (G t))
        (rel l (key l x)) (v t (a' t x)) := by
  choose a' v he using fun t ↦ h (G t) l
  exact ⟨a',v,he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveSeed
