import FormalProof4FHE.LWE.GSWOneCircularIntervalBitsCarry

/-! # Comparison for the unmodified high product digits -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalBits
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open NativePatch (patch)
open NativeHints (address response)
open NativeInterior (outside outside_offset)
open NativeBlock (Price)
open IntervalCover (radiusAt noise)
open IntervalDepth (law observe)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Splitting a product correction into high and low levels -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg

variable (T : Finset (Fin (dimension k))) (h : ℕ)
local notation "start" => width k - h
open NativeHints (address_pair address_body address_public)
open NativePatch (patch_offset mask_slot public_slot body_slot)

/-- Only off-diagonal products whose endpoints are in T, with both bits set. -/
def Live (s : Ks) (i j : Pos) := i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ s i = true ∧ s j = true

noncomputable def high (s : Ks) (c : Col) : R :=
  match address k c with
  | none => 0
  | some (i,j,d) => if Live k T s i j ∧ start ≤ d.val then -((2:R)^d.val) else 0

noncomputable def low (s : Ks) :=
  offset s (patch k T (binaryEmbed s)) - high k T h s

theorem at_product (s : Ks) (i j : Pos) (d : Level) :
    offset s (patch k T (binaryEmbed s)) (levelRow k (i,j.succ) d) =
      if Live k T s i j then -((2:R)^d.val) else 0 := by
  erw [patch_offset,mask_slot]
  by_cases he : i ∈ T ∧ j ∈ T ∧ i ≠ j
  · cases hi : s i <;> cases hj : s j <;>
      simp [Live,he,hi,hj,dotProduct_single,binaryEmbed]
  have hn : ¬ Live k T s i j := fun ha ↦ he ⟨ha.1,ha.2.1,ha.2.2.1⟩
  simp [he,hn]

theorem low_bound (s : Ks) (c : Col) :
    (LatticeCrypto.centeredRepr (low k T h s c)).natAbs ≤ 2^start := by
  have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ 2^start := by
    rw [← Nat.cast_zero]
    exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)
  apply NativePad.columns k (P := fun c ↦
    (LatticeCrypto.centeredRepr (low k T h s c)).natAbs ≤ 2^start) _ _ c
  · intro i
    simp [low,high,address_public,patch_offset,public_slot,hz]
  intro i u d
  cases u using Fin.cases with
  | zero =>
    erw [low,Pi.sub_apply,patch_offset,body_slot,high,address_body]
    simpa using hz
  | succ j =>
    erw [low,Pi.sub_apply,at_product,high,address_pair]
    by_cases he : Live k T s i j
    · simp only [he,ite_true,true_and]
      split
      · simpa using hz
      rename_i hd
      rw [sub_zero,LatticeCrypto.centeredRepr_natAbs_neg,
        show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow]
      exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    simpa [he] using hz

theorem phases (s : Ks) :
    offset s (mark s) =
      offset s (outside k (fun _ ↦ T) s) + high k T h s + low k T h s := by
  rw [outside_offset k (fun _ ↦ T) s,low]
  abel

end

/-! ## Cancellation across all the internal product words -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Slot" => Option (Fin (dimension k))

variable (T : Finset (Fin (dimension k))) (h : ℕ)
local notation "start" => width k - h
local notation "H" => Finset (Fin (count k))
open NativeHints (address_pair address_body address_public)
open NativePatch (patch_offset mask_slot public_slot body_slot)

def Eligible (i j : Pos) (r : Slot) := r = none ∨ r = some i ∨ r = some j

/-- At each affected position, at least one of the three bits is unused.
There is no consistency condition on this choice across digits. -/
def Sparse (F : Fun) :=
  ∀ c i j d, address k c = some (i,j,d) → i ∈ T → j ∈ T → i ≠ j → start ≤ d.val →
    ∀ l, d.val ≤ l → l < W → ∃ r, Eligible k i j r ∧ Idle k F r c l

theorem one (F : Fun) (hf : Sparse k T h F) (s : Ks) (v : Body) (c : Col) :
    mass k F s (v + Pi.single c (high k T h s c)) = mass k F s v := by
  rw [high]
  cases he : address k c with
  | none => simp
  | some a =>
    obtain ⟨i,j,d⟩ := a
    by_cases hh : Live k T s i j ∧ start ≤ d.val
    · simp only [ite_eq_left hh,Pi.single_neg,← sub_eq_add_neg]
      have hd : d.val ≤ W := d.isLt.le
      apply negative k s c hd F _ v
      obtain ⟨⟨hi,hj,hij,hs,ht⟩,hl⟩ := hh
      intro l hu hw
      obtain ⟨r,hr,hr'⟩ := hf c i j d he hi hj hij hl l hu hw
      refine ⟨r,?_,hr'⟩
      rcases hr with h|h|h <;> subst r
      · trivial
      · exact hs
      exact ht
    simp only [ite_eq_right hh]
    simp

theorem sum_eq (F : Fun) (hf : Sparse k T h F) (s : Ks) (v : Body) (C : H) :
    mass k F s (v + ∑ c ∈ C, Pi.single c (high k T h s c)) = mass k F s v := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a C ha ih =>
    rw [Finset.sum_insert ha,add_comm (Pi.single _ _),← add_assoc,one k T h F hf,ih]

theorem high_eq (F : Fun) (hf : Sparse k T h F) (s : Ks) (v : Body) :
    mass k F s (v + high k T h s) = mass k F s v := by
  have he : (∑ c, Pi.single c (high k T h s c)) = high k T h s := by
    funext c
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he,sum_eq k T h F hf]

/-- Different pieces can leave different bits unused. In particular, these
can be the leaf contributions to the acceptance probability of an adaptive test. -/
def Pieces (F : Fun) :=
  ∃ (I : Type) (_ : Fintype I) (f : I → (Fun)), (∀ i, Sparse k T h (f i)) ∧
    ∀ X, F X = ∑ i, f i X

theorem lift_sparse (F : Fun) (hf : Sparse k T h F) : Pieces k T h F :=
  ⟨Unit,inferInstance,fun _ ↦ F,fun _ ↦ hf,fun _ ↦ by simp⟩

theorem cancel_all (F : Fun) (hf : Pieces k T h F) (s : Ks) (v : Body) :
    mass k F s (v + high k T h s) = mass k F s v := by
  obtain ⟨I,_,f,hf,he⟩ := hf
  unfold mass
  simp only [he,Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ high_eq k T h _ (hf i) s v

end

/-! ## Security of the unmodified bits at the reusable interval radius -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Raw" => HelperEntropy.Observation k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k))) (h : ℕ)
local notation "start" => width k - h
open NativeHints (address_pair address_body address_public)
open NativePatch (patch_offset mask_slot public_slot body_slot)

local notation "S" => StoredParity.Circuit.wires k
local notation "Noise" => ProbComp.sampleIID (count k) (noise k)
open NativePublic (run)
open IntervalDepth (compare_key)
open Correction.Affine.Lossy (flood)

noncomputable def out (f : ViewObserver k) (X : Raw) := Pr[= true | f (save X)].toReal

noncomputable def loss :=
  Reduction.loss (count k) (radiusAt k) (retries k) (2^start)

noncomputable def trial (f : ViewObserver k) (s : Ks) (v : Body) (A : Mask) :=
  Pr[= true | Noise >>= fun e ↦ f (save (A,binaryEmbed s ᵥ* A + v + e))].toReal

theorem formula (f : ViewObserver k) (s : Ks) (v : Body) :
    observe k (noise k) f s v = 𝔼 A, trial k f s v A := by
  rw [IntervalDepth.response_eq,HelperEntropy.exchange]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [trial,PartialSearch.event]
  rfl

theorem erase (f : ViewObserver k) (s : Ks) (v : Body) :
    |observe k (noise k) f s (v + low k T h s) - observe k (noise k) f s v| ≤ loss k h := by
  rw [formula,formula]
  apply PlantedMasks.uniform_bound
  intro A
  unfold trial
  rw [← add_assoc (binaryEmbed s ᵥ* A)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (flood _ _ _ _ _ (low_bound k T h s) (fun b ↦ f (save (A,b))))

theorem exact_high (f : ViewObserver k) (hf : Pieces k T h (out k f)) (s : Ks) (v : Body) :
    observe k (noise k) f s (v + high k T h s) = observe k (noise k) f s v := by
  rw [IntervalDepth.response_eq,IntervalDepth.response_eq]
  apply congrArg (expectation Noise)
  funext e
  simp only [add_assoc,add_comm (high k T h s) e]
  simp only [← add_assoc v e (high k T h s)]
  exact cancel_all k T h _ hf s (v+e)

theorem estimate (f : ViewObserver k) (hf : Pieces k T h (out k f)) (s : Ks) :
    |law k (noise k) mark s f - law k (noise k) (outside k (fun _ ↦ T)) s f| ≤ loss k h := by
  rw [law,law,offset_run,offset_run (noise k) s (outside k (fun _ ↦ T) s),phases k T h]
  let v := offset s (outside k (fun _ ↦ T) s)
  change |observe k (noise k) f s (v + high k T h s + low k T h s) -
    observe k (noise k) f s v| ≤ _
  have he := erase k T h f s (v+high k T h s)
  rw [exact_high k T h f hf s v] at he
  exact he

theorem finite (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k (noise k) d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (ht : d ≤ T.card)
    (hr : Pieces k T h (out k f)) :
    advantage g N pub (noise k) f ≤ loss k h + δ + δ := by
  have hu := compare_key k (noise k) P hp hδ f hf (fun _ ↦ T) (fun _ _ _ ↦ rfl)
  have hz : NativeBlock.shortfall k d T = 0 := ite_eq_right (not_lt.mpr ht)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hu
  exact hu.trans (add_le_add (add_le_add
    (Finset.expect_le Finset.univ_nonempty (fun s _ ↦ estimate k T h f hr s)) le_rfl) le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalBits
