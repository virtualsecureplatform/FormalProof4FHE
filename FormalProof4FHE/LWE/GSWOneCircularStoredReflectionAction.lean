import FormalProof4FHE.LWE.GSWOneCircularStoredStarSecurity

/-! # Public reflections on the original stored columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredReflection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeTriangle (budget)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open FreshSphere (flip)
open NativeParity (offset)

open StoredStar (orient product)
open SignedError (act signs turn)
open NativeFlip (retryCost)
open IntervalCover.Circuit.Gates.Decode (unpack)
open NativePublic (run)

/-! ## Exact independent sign symmetry of interval errors -/

section
variable {k n : ℕ} (ρ : ℕ)
local notation "R" => ZMod (modulus k)
local notation "U" => UniformInterval.draw (modulus k) ρ
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "errs" => ProbComp.sampleIID n (UniformInterval.draw (modulus k) ρ)

theorem reverse (i : Fin (2*ρ+1)) :
    UniformInterval.value (modulus k) ρ i.rev = -UniformInterval.value (modulus k) ρ i := by
  have h : i.rev.val + i.val = ρ + ρ := by rw [Fin.val_rev]; omega
  have he := congrArg (fun x : ℕ ↦ (x : R)) h
  push_cast at he
  unfold UniformInterval.value
  rw [eq_sub_of_add_eq he]
  abel

theorem point (b : Bool) (x : R) : Pr[= act b x | U].toReal = Pr[= x | U].toReal := by
  cases b
  · rfl
  simp only [← SignedError.point,UniformInterval.draw,expectation_map,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp [Fin.revPerm,reverse,act,neg_eq_iff_eq_neg]

theorem exact_signs (a : Bits n) (F : Ys → ℝ) :
    expectation errs (fun f ↦ F (signs a f)) = expectation errs F := by
  simp only [expectation,ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod]
  refine Fintype.sum_equiv (SignedError.perm a) _ _ fun f ↦ ?_
  change _ = (∏ i, Pr[= act (a i) (f i) | U].toReal) * F (signs a f)
  simp only [point]

end

/-! ## Reflected signal at a fixed secret with the finite retry budget -/

section
variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "µ" => noise k
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "M" => count k
local notation "Layout" => Bits (count k)
local notation "ref" => UniformInterval.draw (modulus k) (radiusAt k)
local notation "test" => HelperEntropy.Observation k → ProbComp Bool

theorem add_signs (a : Layout) (v w' : Y) :
    signs a (v + w') = signs a v + signs a w' := by
  funext c
  cases h : a c <;> simp [signs,act,h,add_comm]

theorem masks (s : Ks) (v : Y) (F : test) :
    run ref s (0,v) F =
      expectation (ProbComp.sampleIID M ref) fun f ↦ TapePrivacy.maskMean s (f + v) F := by
  have h := HintBatches.fixed ref s ((0,v) : Obs) (fun X ↦ Sketch.accept (F X))
  simp only [show ProjectedTags.phase s ((0,v) : Obs) = v by simp [ProjectedTags.phase]] at h
  unfold NativePublic.run score
  rw [PartialSearch.event]
  exact h

theorem symmetric (s : Ks) (v : Y) (a : Layout) (U : Obs) (F : test) :
    run ref s (0,v) (F ∘ turn a U) = run ref s (0,signs a v + offset s U) F := by
  rw [masks,masks]
  simp only [SignedError.shift,add_signs,add_assoc]
  exact exact_signs (radiusAt k) a
    (fun f ↦ TapePrivacy.maskMean s (f + (signs a v + offset s U)) F)

theorem finite (s : Ks) (v : Y) (a : Layout) (U : Obs) (F : test) :
    |run µ s (0,v) (F ∘ turn a U) - run µ s (0,signs a v + offset s U) F| ≤
      retryCost k := by
  have h (w' : Y) (D : test) :
      |run µ s (0,w') D - run ref s (0,w') D| ≤ (M:ℝ)*(1/2:ℝ)^retries k :=
    Tangent.Clique.Direct.Flip.score_distance (radiusAt k) (retries k) s (fun X ↦ D (X+(0,w')))
  rw [NativeFlip.retryCost,two_mul]
  refine (abs_sub_le _ (run ref s (0,v) (F ∘ turn a U)) _).trans (add_le_add (h _ _) ?_)
  rw [symmetric,abs_sub_comm]
  exact h _ _

end

/-! ## A public reflection implementing the one-endpoint experiment -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "gwt" => GSWMixedStoredView.weight (native k) (dimension k) (publicSamples k)
local notation "gshape" => shape (native k) (dimension k) (publicSamples k)
local notation "Layout" => Bits (count k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "readRaw" => unpack (native k) (publicSamples k) (n := dimension k)

def pick (a : Layout) (A : Rows) (c : Col) : Option I :=
  match orient (a c) (gshape c) with
  | none => none
  | some (i,j) => if i ∈ A then some j else none

def flag (a : Layout) (A : Rows) : Layout := fun c ↦ (pick k a A c).isSome

def column (a : Layout) (A : Rows) (c : Col) : V :=
  match pick k a A c with
  | none => 0
  | some j => Pi.single j (-gwt c)

def push (a : Layout) (A : Rows) : Obs :=
  (Matrix.of fun i c ↦ column k a A c i,0)

def reflect (a : Layout) (A : Rows) : Equiv.Perm Obs :=
  turn (flag k a A) (push k a A)

def alter (a : Layout) (A : Rows) (D : offer) : offer :=
  fun X ↦ D (save (reflect k a A (readRaw X)))

theorem saved (a : Layout) (A : Rows) (D : offer) (X : Obs) :
    alter k a A D (save X) = D (save (reflect k a A X)) := by
  simp only [alter,unpack,readView_storeTranscript]

theorem response (a : Layout) (A : Rows) (s : Ks) :
    signs (flag k a A) (sig s) + offset s (push k a A) =
      product k a (flip s A) s := by
  funext c
  change act (flag k a A c) (sig s c) + (0 - binaryEmbed s ⬝ᵥ column k a A c) = _
  cases h : orient (a c) (gshape c) with
  | none =>
    rw [StoredStar.no_product k a _ _ h]
    simp [column,flag,pick,h,act]
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [← StoredStar.genuine k a s,StoredStar.selected k a s s h,StoredStar.selected k a _ s h]
    by_cases hi : i ∈ A
    · cases he : s i <;> simp [flag,column,pick,h,hi,dotProduct_single,act,binaryEmbed,FreshSphere.flip,he]
    simp [flag,column,pick,h,hi,act,binaryEmbed,FreshSphere.flip]

def Same (X Z : Obs) (c : Col) : Prop :=
  (∀ i, X.1 i c = Z.1 i c) ∧ X.2 c = Z.2 c

theorem keep (a : Layout) (A : Rows) (X : Obs) {c : Col}
    (h : orient (a c) (gshape c) = none) : Same k (reflect k a A X) X c := by
  change (∀ i, act (flag k a A c) (X.1 i c) + column k a A c i = X.1 i c) ∧
    act (flag k a A c) (X.2 c) + 0 = X.2 c
  simp [flag,column,pick,h,act]

theorem publicRow (a : Layout) (A : Rows) (X : Obs) (i : Fin pub) :
    Same k (reflect k a A X) X (publicColumn g (n := N) (p := pub) i) :=
  keep k a A X (StoredStar.public_none k a i)

theorem linear (a : Layout) (A : Rows) (X : Obs) (i : I) (l : Level) :
    Same k (reflect k a A X) X (levelRow k (i,0) l) :=
  keep k a A X (StoredStar.linear_none k a i l)

theorem diagonal (a : Layout) (A : Rows) (X : Obs) (i : I) (l : Level) :
    Same k (reflect k a A X) X (levelRow k (i,i.succ) l) :=
  keep k a A X (StoredStar.diagonal_none k a i l)

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredReflection
