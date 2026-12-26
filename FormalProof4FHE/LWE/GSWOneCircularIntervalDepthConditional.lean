import FormalProof4FHE.LWE.GSWOneCircularIntervalDepthLifting

/-! # The stored comparison with arbitrary fresh noise -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open NativeBlock (Price)
open IntervalCover (noise)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-! ## Mask responses under arbitrary fresh noise -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Pos" => Fin (dimension k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
variable (χ : ProbComp (ZMod (modulus k)))
local notation "Noise" => ProbComp.sampleIID (count k) χ
local notation "trial" => Tangent.Twin.fixed χ (count k)
open NativeParity (offset offset_run)
open NativePublic (run)
open NativeHints (response record)
open NativeFixedBody (test uniform patch)
open NativeSketch (centered)
open NativeTag (OnMasks Local)
open Tangent.Clique.Direct.Complement (real_score zero_score)

noncomputable def law (Z : Move) (s : Ks) (f : ViewObserver k) :=
  run χ s (Z s) (liftObserver g N pub f)

noncomputable def observe (f : ViewObserver k) (s : Ks) (v : Body) :=
  run χ s (0,v) (liftObserver g N pub f)

theorem real_law (f : ViewObserver k) :
    score (GSWOneCircular.real g N pub χ) f = 𝔼 s, law k χ mark s f := real_score χ g pub f

theorem zero_law (f : ViewObserver k) :
    score (GSWOneCircular.zero g N pub χ) f = 𝔼 s, law k χ 0 s f := by
  rw [zero_score]
  simp only [law,NativePublic.run,Pi.zero_apply,add_zero]

theorem real_signal (f : ViewObserver k) (s : Ks) :
    law k χ mark s f = observe k χ f s (Q s) := by
  rw [law,offset_run,NativePatch.stamp_offset]
  rfl

theorem translate (f : ViewObserver k) (s : Ks) (A : Mask) (v : Body) :
    score (trial s) (NativeResize.query k f (-A,v)) =
      observe k χ f s (binaryEmbed s ᵥ* A + v) := by
  change run χ s ((-A,v) : Obs) (liftObserver g N pub f) = _
  rw [offset_run]
  simp only [NativeParity.offset,vecMul_neg,sub_neg_eq_add,add_comm v]
  rfl

theorem response_eq (f : ViewObserver k) (s : Ks) (v : Body) :
    observe k χ f s v =
      expectation Noise (fun e ↦ 𝔼 A, response k f A (binaryEmbed s ᵥ* A + v + e)) := by
  rw [HelperEntropy.exchange]
  simp only [observe,NativePublic.run,Extrapolate.score,Tangent.Twin.fixed,liftObserver,
    bind_assoc,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,response,
    expectation_pure,Prod.mk_add_mk,add_zero,add_right_comm _ v]

noncomputable def residue (p : Pos) (f : ViewObserver k) (s : Ks) (v b x : Body) :=
  observe k χ (test k p b x f) s v - uniform k f x

theorem residue_eq (p : Pos) (f : ViewObserver k) (s : Ks) (v b x : Body) :
    residue k χ p f s v b x = expectation Noise (fun e ↦ 𝔼 A,
      centered k f x (A + patch k p (b-(binaryEmbed s ᵥ* A + v + e)))) := by
  simp only [residue,response_eq,centered,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,SquaredBias.expectation_sub,expectation_const,
    response,NativeFixedBody.test_save]

theorem change_test (p : Pos) (f f' : ViewObserver k) (s : Ks) (v b x y : Body)
    (h : centered k f x = centered k f' y) :
    residue k χ p f s v b x = residue k χ p f' s v b y := by
  simp only [residue_eq,h]

end

/-! ## Averaging over responses and nonzero secrets -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Correction.Affine.Body k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "pub" => publicSamples k
local notation "g" => native k
variable (χ : ProbComp (ZMod (modulus k)))
local notation "Noise" => ProbComp.sampleIID (count k) χ
open NativeParity (offset offset_run)
open NativePublic (run)
open NativeHints (response record)
open NativeFixedBody (test uniform patch)
open NativeSketch (centered)
open NativeTag (OnMasks Local)
open Tangent.Clique.Direct.Complement (real_score zero_score)

noncomputable def difference (f : ViewObserver k) (s : Ks) (v : Body) :=
  observe k χ f s v - 𝔼 b, uniform k f b

theorem conditional (p : Pos) (f : ViewObserver k) (s : Ks) (hp : s p = true)
    (v : Body) (B : Equiv.Perm Body) :
    difference k χ f s v = 𝔼 b, residue k χ p f s (v+b-B b) b (B b) := by
  have hr : difference k χ f s v = expectation Noise (fun e ↦
      𝔼 A, centered k f (binaryEmbed s ᵥ* A + (v+e)) A) := by
    simp only [difference,response_eq,centered,Finset.expect_sub_distrib,
      SquaredBias.expectation_sub,add_assoc]
    have he (e : Body) :
        (𝔼 A : Mask, uniform k f (binaryEmbed s ᵥ* A + (v+e))) = 𝔼 b, uniform k f b := by
      simpa only [Finset.expect_const Finset.univ_nonempty] using
        NativeFixedBody.relocate k p s hp (v+e) (fun _ b ↦ uniform k f b)
    simp only [he,expectation_const]
  rw [hr]
  simp only [residue_eq]
  rw [← HelperEntropy.exchange]
  apply congrArg (expectation Noise)
  funext e
  rw [NativeFixedBody.relocate k p s hp (v+e) (fun A b ↦ centered k f b A)]
  symm
  refine Fintype.expect_equiv B _ _ fun b ↦ ?_
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [show b-(binaryEmbed s ᵥ* A + (v+b-B b) + e) =
      B b-(binaryEmbed s ᵥ* A + (v+e)) by abel]

noncomputable def costAt (p : Pos) (f : ViewObserver k) (C : Phase) (B : Flow)
    (b : Body) (s : Ks) :=
  |residue k χ p f s (C s + b - B s b) b (B s b)|

noncomputable def total (f : ViewObserver k) (C : Phase) :=
  𝔼 s : Ks, if ∃ p, s p = true then |difference k χ f s (C s)| else 0

theorem collect (f : ViewObserver k) (C : Phase) (B : Flow) :
    total k χ f C ≤ ∑ p, 𝔼 b, 𝔼 s, costAt k χ p f C B b s := by
  have he (p : Fin N) : (𝔼 b, 𝔼 s, costAt k χ p f C B b s) =
      𝔼 s, 𝔼 b, costAt k χ p f C B b s := Finset.expect_comm _ _ _
  simp_rw [he]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have h (p : Fin N) (_ : p ∈ Finset.univ) : 0 ≤ 𝔼 b, costAt k χ p f C B b s :=
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  split
  · rename_i hs
    obtain ⟨p,hp⟩ := hs
    rw [conditional k χ p f s hp _ (B s)]
    exact (Finset.abs_expect_le _ _).trans (Finset.single_le_sum h (Finset.mem_univ p))
  exact Finset.sum_nonneg h

theorem comparison (f : ViewObserver k) :
    advantage g N pub χ f ≤ total k χ f Q + total k χ f (fun _ ↦ 0) := by
  change |score (GSWOneCircular.real g N pub χ) f - score (GSWOneCircular.zero g N pub χ) f| ≤ _
  rw [real_law,zero_law,← Finset.expect_sub_distrib,total,total,← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  split
  · rw [real_signal]
    change |observe k χ f s (Q s) - observe k χ f s 0| ≤ _
    unfold difference
    rw [abs_sub_comm (observe k χ f s 0) (𝔼 b, uniform k f b)]
    exact abs_sub_le _ _ _
  rename_i hs
  have he : s = (fun _ ↦ false) := by
    funext p
    exact Bool.eq_false_iff.mpr (fun h ↦ hs ⟨p,h⟩)
  have hz : Q s = 0 := by
    rw [he]
    funext c
    unfold StoredParity.signal GSWBinaryRandomization.signal
    cases shape g N pub c <;> simp [GSWBinaryRandomization.monomialValue,binaryEmbed]
  rw [real_signal,hz]
  change |observe k χ f s 0 - observe k χ f s 0| ≤ _
  simp

end

/-! ## A local bound allowing arbitrary computations on the projected response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Correction.Affine.Body k)
local notation "Cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
variable (χ : ProbComp (ZMod (modulus k)))
open NativeParity (offset offset_run)
open NativePublic (run)
open NativeHints (response record)
open NativeFixedBody (test uniform patch)
open NativeSketch (centered)
open NativeTag (OnMasks Local)
open Tangent.Clique.Direct.Complement (real_score zero_score)

theorem per_body (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) m δ) (hδ : 0 ≤ δ)
    (p : Pos) (f : ViewObserver k) (hf : OnMasks k f (P.eval k)) (C : Phase) (B : Flow)
    (b : Body) (h : Local k d m f C B b) :
    (𝔼 s, costAt k χ p f C B b s) ≤ δ := by
  obtain ⟨J,hJ,L,_,hm,a,A,v,x,h⟩ := h
  choose g u hgates hu using hf
  let F := fun (l : NativeHints.Label k J) (y : L) ↦
    NativeResize.query k (test k p b (u (x l y)) (g (x l y))) (-A l y,v l y)
  let G := fun s : Ks ↦ F (record k J s) (a s)
  have hg (s : Ks) : Mixture (HelperEntropy.signals k) (G s) (Cost P) :=
    NativeResize.query_gate k _ _ (NativeFixedBody.gates k P _ (hgates _) p b _) _
  have hh (s : Ks) : NativeBlock.Few k G J s m := by
    refine ⟨Finset.univ.image (fun y ↦ NativeBlock.row k (F (record k J s) y)),?_,?_⟩
    · exact Finset.card_image_le.trans (by simpa using hm)
    intro t ht
    have he : record k J t = record k J s := by
      funext i
      exact ht i.val (Finset.mem_compl.mp i.property)
    exact Finset.mem_image.mpr ⟨a t,Finset.mem_univ _,by simp only [G,he]⟩
  have hb := NativeBlock.priced k χ hp hδ G hg (fun _ ↦ J) (fun _ _ _ ↦ rfl) hh
  have hz : NativeBlock.shortfall k d J = 0 := ite_eq_right (not_lt.mpr hJ)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hb
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hb
  intro s _
  unfold costAt
  rw [(h s).1,change_test k χ p f _ s _ _ _ _ ((h s).2.trans (hu _))]
  simp only [NativeBlock.loss,G,F,NativeResize.query_fair,translate,NativeFixedBody.ideal_eq,residue]

theorem mean (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) m δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : OnMasks k f (P.eval k)) (C : Phase) (B : Flow)
    (h : ∀ b, Local k d m f C B b) :
    total k χ f C ≤ (N:ℝ)*δ := by
  refine (collect k χ f C B).trans ?_
  have hx (p : Pos) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, costAt k χ p f C B b s) ≤ δ := by
    refine (Finset.expect_le_expect (s := Finset.univ) (fun b _ ↦
      per_body k χ P hp hδ p f hf C B b (h b))).trans ?_
    rw [Finset.expect_const Finset.univ_nonempty]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hx

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalDepth
