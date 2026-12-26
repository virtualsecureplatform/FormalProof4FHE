import FormalProof4FHE.LWE.GSWOneCircularMaskCoinsMarkers

/-! # Changing the order of sampling while keeping the full public data -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open ControlSlots (Single slopes affine)

/-! ## Compiling an observer with a short summary of all missing bits -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Test" => HelperEntropy.Observation k → ProbComp Bool
local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

open NativePublic (rowMask row_phase)
local notation "Marks" => Fin l ↪ Fin (count k)

/-- A short code is sufficient if no distinction between coin
patterns with the same code affects acceptance on a fixed release. -/
def Codes (L : Pool) (p : Entry) (J : Marks) (b : ℕ) (D : offer) :=
  ∃ z : Coins → Fin b, ∃ w : Fin b → Coins, ∀ r X,
    accept (rawTest D) (restore k L p J (release k L p J X) (w (z r))) =
      accept (rawTest D) (restore k L p J (release k L p J X) r)

theorem codes_of_release (L : Pool) (p : Entry) (hp : p ∉ Set.range L)
    (J : Marks) (D : offer)
    (h : ∀ X Y, release k L p J X = release k L p J Y →
      accept (rawTest D) X = accept (rawTest D) Y) : Codes k L p J 1 D := by
  refine ⟨fun _ ↦ 0,fun _ _ ↦ false,fun r X ↦ h _ _ ?_⟩
  exact (recover k L p hp J X _).1.trans (recover k L p hp J X r).1.symm

noncomputable def correction (p : Entry) (J : Marks) (s : Ks) (r : Coins) : Body :=
  if s p then bits k J r else 0

theorem correction_eq (p : Entry) (J : Marks) (s : Ks) (r : Coins) :
    binaryEmbed s ᵥ* tag k p J r = correction k p J s r :=
  row_phase s p (bits k J r)

noncomputable def reader (L : Pool) (p : Entry) (J : Marks) (D : offer) (s : Ks) (r : Coins) :
    Test := fun X ↦
  (rawTest D) (draw k L p J X.1 r,X.2 - correction k p J s (read k p J X.1))

noncomputable def offset (L : Pool) (p : Entry) (J : Marks) (s : Ks) (r d : Coins) : Obs :=
  (-tag k p J d + tag k p J r - stamp k L r,-correction k p J s d)

theorem reader_eq (L : Pool) (p : Entry) (J : Marks) (D : offer) (s : Ks) (r : Coins)
    (X : Obs) :
    reader k L p J D s r X = (rawTest D) (X + offset k L p J s r (read k p J X.1)) := by
  unfold reader
  apply congrArg (rawTest D)
  simp only [draw,replace,offset]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)

theorem compile (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k))
    (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks) (s : Ks) (r : Coins) :
    Cost k L u ((queryPoly (queryPoly P)).eval k) (reader k L p J D s r) := by
  intro C hc A
  let d := read k p J A
  let a := offset k L p J s r d
  have h : SecretCube.test C A (reader k L p J D s r) =
      SecretCube.test C A (rawTest (NativeShift.shifted k D a)) := by
    funext Y
    have ha : read k p J (SecretCube.build C A Y).1 = d := by
      funext i
      have he (t) : p ≠ C.slots t := fun h ↦ hp (hc ⟨t,h.symm⟩)
      simp only [read,d,SecretCube.build,SecretCube.fill,Matrix.add_apply,
        SecretCube.outside C.slots _ p he,add_zero]
    simp only [SecretCube.test,Function.comp_apply,reader_eq,ha]
    exact (NativeMirror.shift_save k D a (SecretCube.build C A Y)).symm
  rw [h]
  exact SecretCube.compile k _ _ (NativeShift.shifted_gates k P D hd a) C A

theorem short (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k))
    (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (z : Coins → Fin b) (w : Fin b → Coins) :
    Eligible k L u b ((queryPoly (queryPoly P)).eval k) (correction k p J)
      (fun s r ↦ reader k L p J D s (w (z r))) := by
  intro y s a _
  let t := assign (a.trans L) s
  have ho : p ∉ Set.range (a.trans L) := by
    rintro ⟨i,rfl⟩
    exact hp ⟨a i,rfl⟩
  refine ⟨fun j ↦ ?_,fun i ↦ reader k L p J D s (w i),
    fun x ↦ z (coins L y (t x)),fun i ↦ compile k P D hd L p hp J s (w i),?_⟩
  · by_cases hj : j ∈ Set.range J
    · obtain ⟨i,rfl⟩ := hj
      refine single_of (bit (a.trans L) s (L i)) (fun x r h ↦ ?_)
      simp only [correction,bits,assign_out _ _ _ _ ho,ite_apply,binaryEmbed,
        assign_at,coins_at,h]
    left
    intro x r
    simp only [correction,bits,assign_out _ _ _ _ ho,ite_apply,binaryEmbed,
      assign_out _ _ _ _ hj]
  intro x
  funext X
  simp only [reader,correction,t,assign_out _ _ _ _ ho]

end

/-! ## The real and uniform trials under a common label -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "pub" => publicSamples k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
local notation "Body" => Affine.Body k
local notation "Q" => StoredParity.signal (native k) pub
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Mask" => PlantedMasks.Mask k
local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

open NativePublic (rowMask row_phase)
local notation "Marks" => Fin l ↪ Fin (count k)

def Reduced (L : Pool) (p : Entry) (J : Marks) (D : offer) (c : Coins → Coins) :=
  ∀ r A z, accept (rawTest D) (draw k L p J A (c r),z) =
    accept (rawTest D) (draw k L p J A r,z)

theorem reduce (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (D : offer) (h : Codes k L p J b D) :
    ∃ z : Coins → Fin b, ∃ w : Fin b → Coins, Reduced k L p J D (w ∘ z) := by
  obtain ⟨z,w,hw⟩ := h
  refine ⟨z,w,fun r A v ↦ ?_⟩
  have he (a : Coins) :
      restore k L p J (release k L p J (draw k L p J A r,v)) a =
        (draw k L p J A a,v) := by
    rw [release_draw k L p hp]
    refine Prod.ext ?_ rfl
    simp only [restore,draw,replace]
    abel
  have ha := hw r (draw k L p J A r,v)
  rw [he,he] at ha
  exact ha

theorem value (L : Pool) (p : Entry) (J : Marks) (D : offer) (c : Coins → Coins)
    (h : Reduced k L p J D c) (s : Ks) (A : Mask) (v : Body) (r : Coins) :
    Pr[= true | reader k L p J D s (c r) (A,v)].toReal =
      Pr[= true | (rawTest D) (draw k L p J A r,v - correction k p J s (read k p J A))].toReal :=
  h r A _

theorem ideal (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks) (D : offer)
    (c : Coins → Coins) (h : Reduced k L p J D c) (s : Ks) :
    (𝔼 r, score fair (reader k L p J D s (c r))) = score idealView D := by
  rw [ControlRequests.ideal_score]
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  conv_lhs => enter [2,r]; rw [WordSwap.mean_prod]
  conv_rhs => rw [WordSwap.mean_prod]
  refine Eq.trans ?_ (expectation_draw k L p hp J (fun A ↦ 𝔼 v, accept (rawTest D) (A,v)))
  refine Finset.expect_congr rfl fun r _ ↦ Finset.expect_congr rfl fun A _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.subRight (correction k p J s (read k p J A)))
    _ _ (fun v ↦ value k L p J D c h s A v r)

theorem change (L : Pool) (p : Entry) (J : Marks) (s : Ks)
    (A : Mask) (e : Body) (r : Coins) :
    binaryEmbed s ᵥ* A + e + (phase k L s r + correction k p J s r) -
      correction k p J s (read k p J A) =
        binaryEmbed s ᵥ* draw k L p J A r + e + Q s := by
  simp only [phase,draw,replace,vecMul_sub,vecMul_add,correction_eq]
  abel

theorem real (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks) (D : offer)
    (c : Coins → Coins) (h : Reduced k L p J D c) (s : Ks) :
    (𝔼 r, run (fresh k) s (0,phase k L s r + correction k p J s r)
       (reader k L p J D s (c r))) = observe k D s s := by
  rw [← ControlSlots.real]
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Prod.mk_add_mk,add_zero,value k L p J D c h,change k L p J]
  exact expectation_draw k L p hp J (fun A ↦ expectation (ProbComp.sampleIID M (fresh k))
    (fun e ↦ accept (rawTest D) (A,binaryEmbed s ᵥ* A + e + Q s)))

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
