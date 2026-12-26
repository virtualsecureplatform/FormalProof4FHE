import FormalProof4FHE.LWE.GSWOneCircularOrderRankObservation

/-! # Using the rank after randomly reordering control rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrderRank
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

open NativeFixedBody (patch setBody)
open ResponseLabel (gap fixAt)
open RowSwap (active two_stages mix_same mix_zero)

/-! ## Taking a random order before measuring rank -/

section

open Tangent.Clique.Direct.Reorder.Block.Fixed (expand total)

variable {I X : Type} [Fintype I] (μ : ProbComp I)

def chooseTest (F : I → X → ProbComp Bool) : X → ProbComp Bool :=
  fun x ↦ μ >>= fun i ↦ F i x

theorem choose_size {S : Signals X} {b : ℕ} (F : I → X → ProbComp Bool)
    (h : ∀ i, Mixture S (F i) b) :
    Mixture S (chooseTest μ F) b := by
  unfold Mixture at h
  choose J inst p f hp ht hg he using h
  let _ : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i,inferInstance,fun a ↦ Pr[= a.1 | μ].toReal * p a.1 a.2,
    fun a ↦ f a.1 a.2,fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hp _ _),
    ?_,fun a ↦ hg _ _,fun x ↦ ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,ht,mul_one,total]
  change score μ (fun i ↦ F i x) = _
  rw [Tangent.Clique.Direct.Reorder.Block.Fixed.expand,Fintype.sum_sigma]
  simp only [he,Finset.mul_sum,mul_assoc]

theorem choose_value (F : I → X → ProbComp Bool) (x : X) :
    Pr[= true | chooseTest μ F x].toReal = expectation μ (fun i ↦ Pr[= true | F i x].toReal) :=
  expand μ (fun i ↦ F i x)

theorem choose_score (p : ProbComp X) (F : I → X → ProbComp Bool)
    (c : ℝ) (h : ∀ i, score p (F i) = c) :
    score p (chooseTest μ F) = c := by
  unfold score chooseTest
  rw [probOutput_bind_bind_swap p μ]
  change score μ (fun i ↦ p >>= F i) = c
  rw [Tangent.Clique.Direct.Reorder.Block.Fixed.expand]
  change (∑ i, Pr[= i | μ].toReal * score p (F i)) = c
  simp only [h,← Finset.sum_mul,total,one_mul]

end

/-! ## The rank of the averaged responses -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

local notation "Pos" => Fin (dimension k)
local notation "quota" => NativeHints.budget k
local notation "frozen" p:arg v:arg D:arg => NativeFixedBody.test k p v v D
local notation "blockTest" D:arg y:arg => combined k (active k) D y
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
open NativeShift (shifted shift_blank shift_ideal shifted_gates)

local notation "Plan" => Bits (dimension k) → Fin (count k) → Equiv.Perm (Fin (dimension k))
local notation "focus" p:arg v:arg D:arg Y:arg => blockTest (frozen p v D) Y
local notation "adjust" p:arg v:arg X:arg => ((X).1 + patch k p (v-(X).2))

variable {I : Type} [Fintype I] (μ : ProbComp I)

noncomputable def average (D : offer) (v : Body) (B : Mask) (π : I → Plan) :
    Matrix Mask Ks ℝ :=
  Matrix.of fun A x ↦ expectation μ (fun i ↦ table k D v B (π i) A x)

/-- The choice of a distribution on orders can depend on the public
mask, the responses and the target secret. -/
def Admits (D : offer) (v : Body) (s : Ks) :=
  ∀ B : Mask, ∃ (J : Type) (_ : Fintype J) (ν : ProbComp J) (π : J → Plan),
    (∀ a x j, π a x j (anchor k s) = anchor k s) ∧
    (∀ a x, label k s = label k x → ∀ j i, x (π a x j i) = s i) ∧
    (average k ν D v B π).rank ≤ quota

theorem of_fixed (D : offer) (v : Body) (hf : Fits k D v) (s : Ks) :
    Admits k D v s := by
  intro B
  obtain ⟨π,hp,ha,hr⟩ := hf B s
  refine ⟨Unit,inferInstance,pure (),fun _ ↦ π,fun _ ↦ hp,fun _ ↦ ha,?_⟩
  simpa only [average,expectation_const,table,Matrix.of_apply] using hr

noncomputable def random (D : offer) (z : Body) (π : I → Plan) (x : Ks) : offer :=
  chooseTest μ (fun i ↦ test k D z (π i x))

theorem averaged_rank (D : offer) (p : Pos) (v : Body) (Y : O)
    (z : Body) (π : I → Plan) (hp : ∀ a x j, π a x j p = p) :
    (AdviceRank.table k (random k μ (focus p v D Y) z π)).rank ≤
      (average k μ D v (adjust p v (readRaw Y)) π).rank := by
  let A := average k μ D v (adjust p v (readRaw Y)) π
  let f := fun X : Obs ↦ adjust p v (X+(0,z))
  have he : AdviceRank.table k (random k μ (focus p v D Y) z π) =
      A.submatrix f id := by
    refine Matrix.ext fun X x ↦ ?_
    simp only [AdviceRank.table,Matrix.of_apply,random,choose_value]
    change expectation μ _ = expectation μ _
    refine congrArg (expectation μ) (funext fun i ↦ ?_)
    rw [value k D p v Y z _ (hp i x)]
    rfl
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

theorem reported (D : offer) (z : Body) (π : I → Plan) (s x : Ks)
    (h : ∀ a j i, x (π a x j i) = s i) :
    observe k (random k μ D z π x) x (blank k) =
      run (fresh k) s (0,z) (rawTest D) := by
  have he (a : I) := material k D z (π a x) s x (h a)
  simp only [StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.observe_blank] at he ⊢
  exact choose_score μ _ (fun a ↦ rawTest (test k D z (π a x))) _ he

theorem unlinked (D : offer) (z : Body) (π : I → Plan) (x : Ks) :
    score idealView (random k μ D z π x) = score fair (rawTest D) := by
  exact choose_score μ _ (fun a ↦ test k D z (π a x)) _
    (fun a ↦ blank_score k D z (π a x))

end

/-! ## One ordinary comparison on the matching Hamming level -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

local notation "quota" => NativeHints.budget k
local notation "frozen" p:arg v:arg D:arg => NativeFixedBody.test k p v v D
local notation "blockTest" D:arg y:arg => combined k (active k) D y
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
open NativeShift (shifted shift_blank shift_ideal shifted_gates)

local notation "focus" p:arg v:arg D:arg Y:arg => blockTest (frozen p v D) Y
local notation "adjust" p:arg v:arg X:arg => ((X).1 + patch k p (v-(X).2))

theorem single (P : Polynomial ℕ) (hp : AdviceRank.Bound k (cost P) δ)
    (D : offer) (hd : Mixture S D (P.eval k)) (v : Body)
    (s : Ks) (hc : Admits k D v s) (Y : O) (z : Body) :
    let F := rawTest (focus (anchor k s) v D Y)
    (𝔼 x : Ks, if label k s = label k x then
      |run (fresh k) s (0,z) F - score fair F| else 0) ≤ δ := by
  let p := anchor k s
  let E := focus p v D Y
  obtain ⟨I,hI,μ,π,ha,hm,hr⟩ := hc (adjust p v (readRaw Y))
  let T := random k μ E z π
  have ht (x : Ks) : Mixture S (T x) (cost P) := by
    have hd' := NativeFixedBody.gates k P D hd p v v
    have he := (NativeAux.combined_small k (active k) _ hd').1 Y
    exact choose_size μ _ (fun i ↦ shifted_gates k _ _ (ordered_size k E he (π i x)) _)
  have hh : (AdviceRank.table k T).rank ≤ quota :=
    (averaged_rank k μ D p v Y z π ha).trans hr
  refine le_trans ?_ (hp T ht hh)
  refine Finset.expect_le_expect fun x _ ↦ ?_
  split
  · next h =>
      exact le_of_eq (congrArg₂ (fun a b : ℝ ↦ |a-b|)
        (reported k μ E z π s x (fun i ↦ hm i x h)).symm (unlinked k μ E z π x).symm)
  exact abs_nonneg _

theorem by_public (P : Polynomial ℕ) (hp : AdviceRank.Bound k (cost P) δ)
    (D : offer) (hd : Mixture S D (P.eval k)) (v : Body)
    (s : Ks) (hc : Admits k D v s) (Y : O) (z : Body) :
    let F := rawTest (focus (anchor k s) v D Y)
    (𝔼 x : Ks, if label k s = label k x then
      |run (fresh k) s (0,z) F - run (fresh k) s (0,0) F| else 0) ≤ δ + δ := by
  let F := rawTest (focus (anchor k s) v D Y)
  have h := add_le_add (single k P hp D hd v s hc Y z) (single k P hp D hd v s hc Y 0)
  rw [← Finset.expect_add_distrib] at h
  refine le_trans (Finset.expect_le_expect ?_) h
  intro x _
  split
  · rw [abs_sub_comm (run (fresh k) s (0,0) F)]
    exact abs_sub_le _ _ _
  simp

theorem by_secret (P : Polynomial ℕ) (hp : AdviceRank.Bound k (cost P) δ)
    (D : offer) (hd : Mixture S D (P.eval k)) (v : Body)
    (s : Ks) (hc : Admits k D v s) : (𝔼 x : Ks, if label k s = label k x then
      (gap k s (fixAt k s v D)) else 0) ≤ δ + δ := by
  let p := anchor k s
  let z := offset s (mark s)
  let F := fun Y ↦ rawTest (focus p v D Y)
  let a := fun Y ↦ run (fresh k) s (0,z) (F Y)
  let b := fun Y ↦ run (fresh k) s (0,0) (F Y)
  obtain ⟨Y,_,hY⟩ := Finset.exists_max_image Finset.univ (fun Y ↦ |a Y - b Y|)
    Finset.univ_nonempty
  have h : gap k s (fixAt k s v D) ≤ |a Y - b Y| := by
    rw [frozen_gap,gap,NativeParity.offset_run (fresh k) s (mark s),← mix_same k s,two_stages]
    have hz : (0 : Obs) = (0,mix k (active k) 0 0) := by rw [mix_zero]; rfl
    rw [hz,two_stages]
    exact iid_average _ _ _ (fun y _ ↦ hY y (Finset.mem_univ _))
  refine le_trans (Finset.expect_le_expect ?_) (by_public k P hp D hd v s hc Y z)
  intro x _
  split
  · exact h
  exact le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.OrderRank
