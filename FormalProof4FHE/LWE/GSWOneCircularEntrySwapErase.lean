import FormalProof4FHE.LWE.GSWOneCircularNativeMirrorSingle
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLift

/-! # Keeping one entry while averaging over a mask row -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open NativeBias (uniform_average)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativePublic (run rowMask)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeHints (observeBody)
open NativeMirror (MapPos MapCol top single shift_save)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeXor (Fits)
open GSWBinaryRandomization (Monomial monomialValue)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Col" => Fin (count k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Fee" => (1/2:ℝ)^k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "Pos" => Fin (dimension k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

def addRow (j : Pos) (v : Body) : Obs := (rowMask j v,0)

def outside (c : Col) (v : Body) : Body := Function.update v c 0

noncomputable def retained (j : Pos) (D : offer) :=
  𝔼 s : Ks, if s j then 0 else observeBody k D s (Q s)

noncomputable def mass (j : Pos) := 𝔼 s : Ks, if s j then (1:ℝ) else 0

theorem hit (s : Ks) (j : Pos) (v : Body) (D : offer) (b : Body) :
    observeBody k (shifted k D (addRow k j v)) s b =
      observeBody k D s (b - (if s j then v else 0)) := by
  simp only [NativeRedact.score_eq,NativeHints.response,shift_save,addRow,
    Prod.mk_add_mk,add_zero]
  apply congrArg (expectation Noise)
  funext z
  refine Fintype.expect_equiv (Equiv.addRight (rowMask j v)) _ _ fun A ↦ ?_
  simp only [Equiv.coe_addRight,vecMul_add,NativePublic.row_phase]
  rw [show binaryEmbed s ᵥ* A + (if s j then v else 0) +
        (b - if s j then v else 0) + z = binaryEmbed s ᵥ* A + b + z by abel]

def omitAt (j : Pos) (c : Col) (v : Body) (D : offer) :=
  shifted k D (addRow k j (outside k c v))

def blur (c : Col) (D : offer) : offer := fun X ↦ do
  let v ← $ᵗ Body
  D (save ((readRaw X).1,Function.update v c ((readRaw X).2 c)))

theorem blurred (c : Col) (s : Ks) (b : Body) (D : offer) :
    observeBody k (blur k c D) s b =
      𝔼 v, observeBody k D s (b - outside k c v) := by
  simp only [NativeRedact.score_eq,NativeHints.response,blur,unpack,readView_storeTranscript,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]
  rw [← HelperEntropy.exchange]
  apply congrArg (expectation Noise)
  funext z
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  symm
  refine Fintype.expect_equiv (Equiv.subLeft (binaryEmbed s ᵥ* A + b + z)) _ _ fun v ↦ ?_
  have he : Function.update (binaryEmbed s ᵥ* A + b + z - v) c
      ((binaryEmbed s ᵥ* A + b + z) c) =
        binaryEmbed s ᵥ* A + (b - outside k c v) + z := by
    funext j
    by_cases hj : j = c
    · simp [outside,hj]
    simp only [outside,Function.update_of_ne hj,Pi.add_apply,Pi.sub_apply]
    abel
  rw [Equiv.subLeft_apply,he]

theorem full (s : Ks) (j : Pos) (hs : s j = true) (D : offer) (b : Body) :
    (𝔼 v, observeBody k (shifted k D (addRow k j v)) s b) = score idealView D := by
  simp only [hit,hs,ite_true]
  rw [NativePublic.ideal_eq,← NativePublic.all_random (fresh k) s (0 : Obs)]
  refine Fintype.expect_equiv (Equiv.subLeft b) _ _ fun v ↦ ?_
  simp only [observeBody,NativeHints.translated,score,run,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind,liftObserver,add_zero,Equiv.subLeft_apply]

theorem ideal_blur (c : Col) (D : offer) :
    score idealView (blur k c D) = score idealView D := by
  rw [NativePublic.ideal_eq,NativePublic.ideal_eq]
  simp only [score,PartialSearch.event,liftObserver,blur,unpack,readView_storeTranscript,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [NativePad.avg_prod,NativePad.avg_prod]
  apply Finset.expect_congr rfl
  intro A _
  let τ := fun p : (Body) × (Body) ↦
    (Function.update p.2 c (p.1 c),Function.update p.1 c (p.2 c))
  have ht : Function.Involutive τ := by
    intro p
    simp [τ]
  let F := fun b ↦ Pr[= true | D (save (A,b))].toReal
  have he := Fintype.expect_equiv (Equiv.ofBijective τ ht.bijective) (fun p ↦ F (τ p).1)
    (fun p ↦ F p.1) (fun _ ↦ rfl)
  rw [NativePad.avg_prod,NativePad.avg_prod] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using! he

noncomputable def estimate (j : Pos) (c : Col) (v : Body) (D : offer) :=
  score realView (omitAt k j c v D) - score realView (blur k c D) +
    score realView (shifted k (blur k c D) (addRow k j v))

theorem retained_eq (c : Col) (j : Pos) (D : offer) :
    (𝔼 v, estimate k j c v D) =
      retained k j D + mass k j * score idealView D := by
  simp only [estimate,NativeClique.real_eq,NativeClique.outcome,add_zero,omitAt]
  rw [Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,Finset.expect_comm,Finset.expect_comm (ι := Body)]
  rw [retained,mass,Finset.expect_mul,← Finset.expect_add_distrib,
    ← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  cases hs : s j
  · simp [hit,hs]
  rw [full k s j hs,ideal_blur,blurred]
  simp only [hit,hs,ite_true,sub_self,one_mul,zero_add]

theorem bound : Real.sqrt ((q:ℝ) / (2:ℝ)^N) / 2 ≤ Fee := by
  have hn : W+2*k ≤ N := by
    change (k+1)^2 + 2*k ≤ _
    rw [dim_formula]
    nlinarith [Nat.pow_le_pow_right (show 0 < k+1 by omega) (by decide : 2 ≤ 5)]
  have hq : q = 2^W := by unfold modulus; rfl
  have h : Real.sqrt ((q:ℝ) / (2:ℝ)^N) ≤ Fee := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity),hq,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,
      div_pow,one_pow,← pow_mul,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by rwa [mul_comm k])
  exact (half_le_self (by positivity)).trans h

theorem sketch (j : Pos) (c : Col) (v : Body) (D : offer) :
    |score realView (shifted k (blur k c D) (addRow k j v)) - score idealView D| ≤ Fee := by
  let L : (Body) →+ R :=
    { toFun := fun b ↦ b c
      map_add' := fun _ _ ↦ rfl
      map_zero' := rfl }
  let K := fun (A : Mask) (y : R) ↦ do
    let z ← $ᵗ Body
    D (save (A + rowMask j v,Function.update z c y))
  have h := Affine.Rigidity.Public.Rows.Projection.Lift.sketch g pub (fresh k) L K
  rw [ZMod.card] at h
  rw [← ideal_blur k c D,← shift_ideal k (blur k c D) (addRow k j v),
    NativePublic.ideal_eq]
  refine le_trans (le_of_eq ?_) (h.trans (bound k))
  have hr : shifted k (blur k c D) (addRow k j v) = fun Y ↦ K (readRaw Y).1 (L (readRaw Y).2) := by
    funext Y
    simp only [NativeShift.shifted,blur,addRow,unpack,readView_storeTranscript,
      Prod.fst_add,Prod.snd_add,add_zero]
    rfl
  have hu : rawTest (shifted k (blur k c D) (addRow k j v)) = fun X ↦ K X.1 (L X.2) := by
    rw [hr]
    funext X
    simp only [liftObserver,unpack,readView_storeTranscript]
  rw [hu,hr]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
