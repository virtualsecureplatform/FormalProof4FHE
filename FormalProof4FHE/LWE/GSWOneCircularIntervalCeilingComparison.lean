import FormalProof4FHE.LWE.GSWOneCircularIntervalCeilingDigits

/-! # A bound for every choice of low positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCeiling
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open NativeParity (offset)
open IntervalCover (noise)
open IntervalBits (bump digit unitAt)
open IntervalCover.Circuit.Gates.Decode (unpack)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Cost of a signed digit move at every secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Col" => Fin (count k)
local notation "adj" => IntervalDepth.observe k (noise k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "trial" => LabeledProjection.raw k
local notation "Bit" => Option (Fin (dimension k)) × Fin (count k) × Fin (width k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "trialAt" => OuterLWE.value k (noise k)
local notation "chars" => IntervalBits.loss k (width (FreeSet.index k))
local notation "cut" => width k - width (FreeSet.index k)

theorem scale (s : Ks) (u : Bit) (b : Bool) (hu : u ∈ lower k) (c : Col) :
    (mag (offset s (step k u b) c)).natAbs ≤ 2^cut := by
  have he := (Finset.mem_filter.mp hu).2
  have hz : (mag (0:R)).natAbs ≤ 2^cut := by
    rw [← Nat.cast_zero]
    exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)
  have hs : (mag (unitAt k u.2.1 u.2.2.val c)).natAbs ≤ 2^cut := by
    by_cases hc : c = u.2.1
    · rw [hc,unitAt,Pi.single_eq_same,show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow]
      exact (centeredRepr_natCast_natAbs_le _).trans (Nat.pow_le_pow_right (by decide) he.le)
    simpa [unitAt,hc] using hz
  have h : (mag (offset s (bump k u.1 u.2.1 u.2.2.val) c)).natAbs ≤ 2^cut := by
    cases hi : u.1 with
    | none => simpa [offset,bump] using hs
    | some i =>
      cases hx : s i
      · have hzero (v : Y) : binaryEmbed s ᵥ* NativeFixedBody.patch k i v = 0 := by
          funext j
          change binaryEmbed s ⬝ᵥ Pi.single i (v j) = 0
          rw [dotProduct_single]
          simp [binaryEmbed,hx]
        simpa [offset,bump,hzero] using hz
      simpa [offset,bump,NativeFixedBody.inserted k i s hx,LatticeCrypto.centeredRepr_natAbs_neg]
        using hs
  cases b
  · have hn (X : Obs) : offset s (-X) = - offset s X := by
      simp [offset,vecMul_neg,sub_eq_add_neg,add_comm]
    simpa only [step,Bool.false_eq_true,ite_false,hn,Pi.neg_apply,
      LatticeCrypto.centeredRepr_natAbs_neg] using h
  exact h

theorem move (F : offer) (s : Ks) (v : Y) (u : Bit) (b : Bool) (hu : u ∈ lower k) :
    |trialAt F s ((0,v) + step k u b) - adj F s v| ≤ chars := by
  rw [AdaptiveSeed.phase,SecretFilter.offset_add,
    show offset s ((0,v) : Obs) = v by simp [offset],IntervalBits.formula,IntervalBits.formula]
  apply PlantedMasks.uniform_bound
  intro A
  unfold IntervalBits.trial
  rw [← add_assoc (binaryEmbed s ᵥ* A)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ (scale k s u b hu) (fun x ↦ F (save (A,x))))

end

/-! ## Pairing the two deterministic bit restrictions -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "adj" => IntervalDepth.observe k (noise k)
local notation "Noise" => ProbComp.sampleIID (count k) (noise k)
local notation "Bit" => Option (Fin (dimension k)) × Fin (count k) × Fin (width k)
local notation "get" => IntervalBits.read k
local notation "read" => unpack (native k) (publicSamples k)
local notation "trialAt" => OuterLWE.value k (noise k)
local notation "accept" => PairBalance.test k

def side (F : offer) (u : Bit) (b : Bool) : offer :=
  fun x ↦ if get (read x) u = b then F x else pure false

theorem case_eq (F : offer) (u : Bit) (b : Bool) (X : Obs) :
    accept (side k F u b) X = if get X u = b then accept F X else 0 := by
  simp only [PairBalance.test,side,unpack,readView_storeTranscript]
  split <;> simp

theorem point (F : offer) (u : Bit) (b : Bool) (X : Obs) :
    accept (plug k F (force k u b)) X =
      accept (side k F u b) X + accept (side k F u b) (X + step k u b) := by
  rw [case_eq,case_eq,flip]
  simp only [PairBalance.test,plug_save,force]
  cases b <;> cases get X u <;> simp

theorem sum (F : offer) (s : Ks) (v : Y) (u : Bit) :
    adj (side k F u false) s v + adj (side k F u true) s v = adj F s v := by
  change trialAt _ s (0,v) + trialAt _ s (0,v) = trialAt F s (0,v)
  simp only [OuterLWE.eval,← Finset.expect_add_distrib,← expectation_add]
  refine Finset.expect_congr rfl fun A _ ↦ congrArg (expectation Noise) (funext fun e ↦ ?_)
  rw [case_eq,case_eq]
  cases get ((A,binaryEmbed s ᵥ* A + e) + (0,v)) u <;> simp

theorem split (F : offer) (s : Ks) (v : Y) (u : Bit) (b : Bool) :
    adj (plug k F (force k u b)) s v =
      adj (side k F u b) s v + trialAt (side k F u b) s ((0,v) + step k u b) := by
  change trialAt _ s (0,v) = trialAt _ s (0,v) + _
  simp only [OuterLWE.eval,← Finset.expect_add_distrib,← expectation_add]
  refine Finset.expect_congr rfl fun A _ ↦ congrArg (expectation Noise) (funext fun e ↦ ?_)
  rw [point,add_assoc]

end

/-! ## A single choice that works for the real and zero branches together -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "adj" => IntervalDepth.observe k (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "trial" => LabeledProjection.raw k
local notation "Bit" => Option (Fin (dimension k)) × Fin (count k) × Fin (width k)
local notation "chars" => IntervalBits.loss k (width (FreeSet.index k))

theorem both (F : offer) (s : Ks) (v : Y) (u : Bit) (hu : u ∈ lower k) :
    |2 * adj F s v - (adj (plug k F (force k u false)) s v +
      adj (plug k F (force k u true)) s v)| ≤ 2 * chars := by
  have h₀ := abs_le.mp (move k (side k F u false) s v u false hu)
  have h₁ := abs_le.mp (move k (side k F u true) s v u true hu)
  rw [← sum k F s v u,split,split,abs_le]
  constructor <;> linarith

noncomputable def gap (F : offer) := 𝔼 s, (adj F s (signal s) - adj F s 0)

theorem mean (F : offer) (u : Bit) (hu : u ∈ lower k) :
    |2 * gap k F - (gap k (plug k F (force k u false)) + gap k (plug k F (force k u true)))| ≤
      4 * chars := by
  unfold gap
  rw [← Finset.expect_add_distrib,Finset.mul_expect,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro s _
  have h₀ := abs_le.mp (both k F s (signal s) u hu)
  have h₁ := abs_le.mp (both k F s 0 u hu)
  rw [abs_le]
  constructor <;> linarith

theorem select (F : offer) (u : Bit) (hu : u ∈ lower k) :
    ∃ b, adv F ≤ adv (plug k F (force k u b)) + 2 * chars := by
  have h := abs_le.mp (mean k F u hu)
  simp only [IntervalGrid.advantage_eq,← show ∀ D : offer,
    gap k D = 𝔼 s, (adj D s (signal s) - adj D s 0) from fun _ ↦ rfl]
  by_contra! hn
  have hl := hn false
  have hr := hn true
  generalize gap k F = x at *
  generalize gap k (plug k F (force k u false)) = y at *
  generalize gap k (plug k F (force k u true)) = z at *
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hl hr
    linarith [le_abs_self y,le_abs_self z]
  rw [abs_of_nonpos hx] at hl hr
  linarith [neg_le_abs y,neg_le_abs z]

theorem many (F : offer) (U : Finset (Bit)) (hu : U ⊆ lower k) :
    ∃ p, Sets k U p ∧ adv F ≤ adv (plug k F p) + (U.card:ℝ) * (2 * chars) := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨id,⟨fun _ ↦ false,by simp⟩,?_⟩
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,add_zero,IntervalGrid.advantage_eq]
    simp only [IntervalGrid.formula,IntervalGrid.trial,plug_save,id_eq,le_refl]
  | @insert u U hn ih =>
    obtain ⟨p,hp,ht⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hu)
    obtain ⟨b,hb⟩ := select k (plug k F p) u (hu (Finset.mem_insert_self _ _))
    refine ⟨_,compose k U u b p hp hn,?_⟩
    have he : plug k (plug k F p) (force k u b) = plug k F (p ∘ force k u b) := by
      funext x
      exact plug_save k F p _
    rw [he] at hb
    rw [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCeiling
