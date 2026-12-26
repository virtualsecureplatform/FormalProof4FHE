import FormalProof4FHE.LWE.GSWOneCircularNativeResizePartial

/-! # Hiding a middle bit in a square root number of side responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeResize
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

/-! ## Choosing the same fresh query for equal response functions -/

section

open NativeBlock (Price Few pad pad_gate pad_real pad_fair Apart Consistent)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeNoisy (length base hint test rate)
open NativeHints (translated)
open NativeShift (shifted shift_blank)
variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Cells" => Finset (Fin (dimension k))
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
open NativeBlock (Reads Limited mask ask available addBits failure row Line)
open NativeHold (displacement moveHint advantageAt word)
open NativeNoisy (errors slice shift)
local notation "lwe" => Tangent.Twin.fixed (narrow k) (count k)
local notation "RawTest" => NativeNoisy.Test k

/-- Each hint may be processed using the matrix and the complete hint.
The resulting word is then passed to the given stored test. -/
def Via (d : offer) (F : RawTest) :=
  ∀ C h, ∃ u, slice k F C h = slice k (test k d) C u

theorem shift_score (d : offer) (s : Ks) (t : Kp) (C : Cmat) (η : V) :
    score (lwe s) (shift k (test k d) t C (hint k C t (blank k) η)) =
      NativeNoisy.given k d s (blank k) t C η := by
  simp only [score,Tangent.Twin.fixed,shift,NativeNoisy.given,NativeNoisy.input,NativePad.encode,
    bind_assoc,PartialSearch.event,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem moved (hk : 6 ≤ k) (d : offer) (s : Ks) (t : Kp) (C : Cmat)
    (η : V) (hη : η ∈ support (errors k)) (u : V) :
    |score (lwe s) (shift k (test k d) t C u) -
      score (translated k s (displacement k (u - hint k C t (blank k) η))) d| ≤ rate k := by
  let h := hint k C t (blank k) η
  let z := displacement k (u - h)
  have hg := NativeNoisy.given_bound k hk (shifted k d z) s (blank k) t C η hη
  rw [shift_blank,← shift_score,← NativeHold.public_test k hk d (u - h)] at hg
  have he : shift k (moveHint k (test k d) (u - h)) t C h = shift k (test k d) t C u := by
    funext X
    simp only [shift,moveHint,add_sub_cancel]
  rw [he] at hg
  exact hg

/-- Fix a single representative per response function. This is only used to
count distinct tests in a cell. The circuit can hardwire the resulting shift. -/
noncomputable def matchRow (d : offer) (t : Kp) (C : Cmat) (η : V) (r : Line k) : Obs :=
  let f := fun u ↦ row k (shift k (test k d) t C u)
  displacement k (Function.invFun f r - hint k C t (blank k) η)

theorem match_bound (hk : 6 ≤ k) (d : offer) (F : RawTest) (hf : Via k d F)
    (s : Ks) (t : Kp) (C : Cmat) (η : V) (hη : η ∈ support (errors k)) (x : V) :
    |score (lwe s) (shift k F t C x) -
      score (translated k s (matchRow k d t C η (row k (shift k F t C x)))) d| ≤ rate k := by
  let f := fun u ↦ row k (shift k (test k d) t C u)
  let r := row k (shift k F t C x)
  obtain ⟨u,hu⟩ := hf C x
  have hr : f u = r := by
    have he : shift k F t C x = shift k (test k d) t C u :=
      funext fun X ↦ congrFun hu (X + NativePad.markBatch k (NativeNoisy.masked k t))
    exact congrArg (row k) he.symm
  have hg : f (Function.invFun f r) = r := Function.invFun_eq ⟨u,hr⟩
  have he : score (lwe s) (shift k F t C x) =
      score (lwe s) (shift k (test k d) t C (Function.invFun f r)) := by
    simp only [score,PartialSearch.event]
    exact congrArg (expectation _) hg.symm
  rw [he]
  exact moved k hk d s t C η hη _

theorem few_match {A : Ks → (Check)} {s : Ks} {T : Cells} {m : ℕ}
    (ha : Few k A T s m) (d : offer) (t : Kp) (C : Cmat) (η : V) :
    Few k (query k d ∘ (matchRow k d t C η ∘ row k ∘ A)) T s m := by
  obtain ⟨L,hl,hh⟩ := ha
  let f := row k ∘ query k d ∘ matchRow k d t C η
  exact ⟨L.image f,Finset.card_image_le.trans hl,fun v hv ↦
    Finset.mem_image.mpr ⟨_,hh v hv,rfl⟩⟩

end

/-! ## Applying the fresh block bound to the marked sample -/

section

open NativeBlock (Price Few pad pad_gate pad_real pad_fair Apart Consistent)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeNoisy (length base hint test rate)
open NativeHints (translated)
open NativeShift (shifted shift_blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => dimension (atRoot k)
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Half" => (1/2:ℝ)^k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
open NativeBlock (Reads Limited mask ask available addBits failure row Line)
open NativeHold (displacement moveHint advantageAt word)
open NativeNoisy (errors slice shift)
local notation "lwe" => Tangent.Twin.fixed (narrow k) (count k)
local notation "Pos" => Fin (dimension k)
local notation "coeff" => ZMod (base k)
local notation "Plan" => (Fin (length k) → Fin (dimension k) → ZMod (base k)) →
  (Fin (dimension k) → ZMod (base k)) → Finset (Fin (dimension k))

variable {m : ℕ} {I : Finset (Fin (dimension k))} {F : NativeNoisy.Test k}

theorem cell_bound (hk : 6 ≤ k) (d : offer) (P : Polynomial ℕ) (hd : Mixture S d (P.eval k))
    (hf : Via k d F) {U : Plan} (hr : Limited k D m I F U)
    {δ : ℝ} (hp : Price k (fresh k) D ((queryPoly P).eval k) m δ) (hδ : 0 ≤ δ)
    (t : Kp) (C : Cmat) (y η : V) (hη : η ∈ support (errors k)) :
    (𝔼 s, |score (lwe s) (ask k I F t C y s) - score uniformView d|) ≤
      (rate k + δ) + failure k D I (U C) y := by
  let Z := matchRow k d t C η ∘ row k ∘ ask k I F t C y
  have ha := priced k P hp hδ d hd Z (available k I (U C) y)
    (NativeBlock.stable k hr C y)
    (fun s ↦ few_match k (NativeBlock.enough_rows k hr t C y s) d t C η)
  rw [add_assoc]
  refine le_trans ?_ (add_le_add le_rfl ha)
  conv_rhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (rate k),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  exact (abs_sub_le _ _ _).trans (add_le_add
    (match_bound k hk d F hf s t C η hη (addBits k I y s)) le_rfl)

theorem fixed_bound (hk : 6 ≤ k) (d : offer) (P : Polynomial ℕ) (hd : Mixture S d (P.eval k))
    (hf : Via k d F) (hr : Reads k D m I F)
    {δ : ℝ} (hp : Price k (fresh k) D ((queryPoly P).eval k) m δ) (hδ : 0 ≤ δ)
    (η z : V) (hη : η ∈ support (errors k)) :
    |score (NativeNoisy.fixed k (η + z) (mask k I)) F - score uniformView d| ≤
      (rate k + δ) + (Half + Half) := by
  obtain ⟨U,h⟩ := hr
  have ht := NativeBlock.failure_hash k hk D I U h.subset h.enough (η + z)
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [NativeNoisy.shift_real]
  conv_lhs => rw [← Finset.expect_const (ι := Kp) Finset.univ_nonempty (score uniformView d),
    ← Finset.expect_sub_distrib]
  conv_rhs => rw [← Finset.expect_const (ι := Kp) Finset.univ_nonempty (rate k + δ),
    ← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  conv_lhs => rw [← Finset.expect_const (ι := (Cmat)) Finset.univ_nonempty (score uniformView d),
    ← Finset.expect_sub_distrib]
  conv_rhs => rw [← Finset.expect_const (ι := (Cmat)) Finset.univ_nonempty (rate k + δ),
    ← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun C _ ↦ ?_)
  conv_lhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score uniformView d),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp only [NativeBlock.as_hint]
  exact cell_bound k hk d P hd hf h hp hδ t C (binarySubsetSum C t + (η + z)) η hη

theorem sample_bound (hk : 6 ≤ k) (d : offer) (P : Polynomial ℕ) (hd : Mixture S d (P.eval k))
    (hf : Via k d F) (hr : Reads k D m I F)
    {δ : ℝ} (hp : Price k (fresh k) D ((queryPoly P).eval k) m δ) (hδ : 0 ≤ δ) (z : V) :
    |score (NativeNoisy.sample k (mask k I)) (moveHint k F z) - score uniformView d| ≤
      (rate k + δ) + (Half + Half) := by
  rw [NativeBlock.score_shift,← expectation_const (errors k) (score uniformView d)]
  exact iid_average _ _ _ fun η hη ↦ fixed_bound k hk d P hd hf hr hp hδ η z hη

theorem challenge_bound (i : Pos) (hk : 6 ≤ k) (d : offer) (P : Polynomial ℕ)
    (hd : Mixture S d (P.eval k)) (hf : Via k d F)
    (hr : Reads k D m (Finset.univ.erase i) F)
    {δ : ℝ} (hp : Price k (fresh k) D ((queryPoly P).eval k) m δ) (hδ : 0 ≤ δ) :
    advantageAt k i F ≤ ((rate k + δ) + (Half + Half)) + ((rate k + δ) + (Half + Half)) := by
  have h₀ : moveHint k F 0 = F := by funext p; simp [moveHint]
  have he (z : V) := sample_bound k hk d P hd hf hr hp hδ z
  simp only [NativeBlock.exceptAt] at he
  rw [advantageAt,NativeHold.genuine_score,NativeHold.independent_score,NativeHold.random_mean]
  refine (abs_sub_le _ (score uniformView d) _).trans (add_le_add ?_ ?_)
  · simpa only [h₀,NativeHold.ordinary] using he 0
  rw [abs_sub_comm]
  conv_lhs => rw [← Finset.expect_const (ι := coeff) Finset.univ_nonempty (score uniformView d)]
  exact uniform_average _ _ fun u ↦ he (word k i u)

end

/-! ## The stored fresh challenge at the native parameters -/

section

open NativeBlock (Price Few pad pad_gate pad_real pad_fair Apart Consistent)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeNoisy (length base hint test rate)
open NativeHints (translated)
open NativeShift (shifted shift_blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => dimension (atRoot k)
local notation "offer" => ViewObserver k
local notation "Cells" => Finset (Fin (dimension k))
open NativeBlock (Reads Limited mask ask available addBits failure row Line)
open NativeHold (displacement moveHint advantageAt word)
open NativeNoisy (errors slice shift)
local notation "Pos" => Fin (dimension k)

open NativeBlock (Stored cut Enough)
open NativeHold (Index)

theorem challenge_secure (hl : Hard dimension) (P J : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (j : Index) (F : ∀ i, NativeNoisy.Test i)
    (h : ∀ᶠ k in atTop, Via k (d k) (F k) ∧
      Reads k (dimension (atRoot k)) (J.eval k) (Finset.univ.erase (j k)) (F k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantageAt k (j k) (F k))) := by
  obtain ⟨δ,he,hp⟩ := pricing hl (queryPoly P) J
  have h₀ := DiscreteGaussianTail.half_pow_negligible
  have hm := negligible_ofReal_add (negligible_ofReal_add NativeNoisy.rate_small he)
    (negligible_ofReal_add h₀ h₀)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hm hm)
  filter_upwards [hp,h,eventually_ge_atTop 6] with i hi hi' hg
  exact ENNReal.ofReal_le_ofReal
    (challenge_bound i (j i) hg _ P (hd i) hi'.1 hi'.2 hi.2 hi.1)

theorem via_cut (d : offer) (T : Cells) : Via k d (cut k T (test k d)) := by
  intro C h
  refine ⟨NativeBlock.clean k T h,?_⟩
  unfold slice cut
  rfl

theorem stored_secure (hl : Hard dimension)
    (T : ∀ i, Fin (dimension i) → Finset (Fin (dimension i)))
    (h : ∀ᶠ i in atTop, ∀ j, T i j ⊆ Finset.univ.erase j ∧
      Enough i (dimension (atRoot i)) (T i j).card) :
    Stored T := by
  intro P d hd j
  refine challenge_secure hl P 1 d hd j (fun i ↦ cut i (T i (j i)) (test i (d i))) ?_
  filter_upwards [h] with i hi
  rw [Polynomial.eval_one]
  exact ⟨via_cut i (d i) (T i (j i)),
    NativeBlock.cut_reads i _ _ (hi (j i)).1 (test i (d i)) (hi (j i)).2⟩

/-- The number of nonchallenge hints with bit 2(k+1) cleared. -/
def need := 2 * D + 3 * (k+1)^2

theorem need_bound : need k ≤ 16000 * (k+1)^2 * (Nat.sqrt k + 1) := by
  unfold need
  have hd := Mini.Remix.small_dimension k
  nlinarith [Nat.zero_le ((k+1)^2 * Nat.sqrt k)]

theorem square_need : (need k)^2 ≤ 512000000 * N := by
  have hs : (Nat.sqrt k+1)^2 ≤ 4*(k+1) := by
    have := Nat.le_sqrt.mp (le_refl (Nat.sqrt k))
    nlinarith
  rw [dim_formula]
  calc
    _ ≤ (16000 * (k+1)^2 * (Nat.sqrt k + 1))^2 := Nat.pow_le_pow_left (need_bound k) _
    _ ≤ (16000 * (k+1)^2)^2 * (4*(k+1)) := by rw [mul_pow]; gcongr
    _ = _ := by ring

theorem fits : ∀ᶠ i in atTop, need i < dimension i ∧
    Enough i (dimension (atRoot i)) (need i) := by
  filter_upwards [eventually_ge_atTop 512000001] with i hi
  have hx : 512000000 < dimension i := by
    rw [dim_formula]
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    omega
  have hd := square_need i
  constructor
  · by_contra! h
    nlinarith
  unfold Enough need
  rw [Nat.add_sub_cancel_left]
  have hr : dimension (atRoot i) ≤ (i+1)^3 := by
    rw [dim_formula,need] at hd
    by_contra! h
    have hh := Nat.pow_le_pow_left h.le 2
    have := Nat.mul_le_mul_right ((i+1)^5) hi
    have hp := Nat.zero_le (dimension (atRoot i) * (i+1)^2)
    nlinarith only [hd,hh,this,hp,Nat.zero_le ((i+1)^4),Nat.zero_le ((i+1)^5),
      show 0 < (i+1)^5 by positivity]
  refine ⟨Nat.le_add_right _ _,?_⟩
  nlinarith [Nat.mul_le_mul_right i hr,Nat.zero_le (i^4),Nat.zero_le (i^3),Nat.zero_le (i^2)]

def first (i : Pos) : Cells :=
  Interaction.inside (S := Finset.univ.erase i) (Nat.min_le_right (need k) _)

theorem first_size (i : Pos) (h : need k < N) : (first k i).card = need k := by
  rw [first,Interaction.inside_card,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,min_eq_left (by omega)]

theorem first_secure (hl : Hard dimension) : Stored first := by
  apply stored_secure hl
  filter_upwards [fits] with i hi
  intro j
  exact ⟨Interaction.inside_sub _,by rw [first_size i j hi.1]; exact hi.2⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeResize
