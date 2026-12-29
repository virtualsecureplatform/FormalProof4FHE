import FormalProof4FHE.LWE.GSWOneCircularExactFamilySecurity

/-! # Disclosing the actual errors on a fixed set -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ErrorHints
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open FirstSample (restore)

open Sketch (accept)

open FirstMask (draw)

open TaggedExact (Good)

open TaggedExact (erase table)

/-! ## Independent errors at the disclosed positions -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)

def splice (f g : Ys) : Ys := fun j ↦ if j ∈ T then g j else f j

def exchange (p : (Ys) × (Ys)) := (splice T p.1 p.2,splice T p.2 p.1)

theorem involution : Function.Involutive (exchange (k := k) T) := by
  intro p
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    by_cases h : i ∈ T <;> simp [exchange,splice,h]

theorem mass (f g : Ys) :
    Pr[= f | errs] * Pr[= g | errs] =
      Pr[= splice T f g | errs] * Pr[= splice T g f | errs] := by
  simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ T <;> simp [splice,h,mul_comm]

theorem independent (F : Ys → ℝ) :
    (expectation errs fun f ↦ expectation errs fun g ↦ F (splice T f g)) = expectation errs F := by
  let w := fun p : (Ys) × (Ys) ↦ Pr[= p.1 | errs] * Pr[= p.2 | errs]
  have he : (∑ p, (w p).toReal * F (exchange T p).1) = ∑ p, (w p).toReal * F p.1 := by
    refine Fintype.sum_equiv (show _ ≃ _ from
      ⟨exchange T,exchange T,involution T,involution T⟩) _ _ fun p ↦ ?_
    exact congrArg (fun u : ℝ≥0∞ ↦ u.toReal * F (exchange T p).1) (mass χ T p.1 p.2)
  have hr (f : Ys) : expectation errs (fun _ ↦ F f) = F f := expectation_const errs _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [w,exchange,ENNReal.toReal_mul,mul_assoc,← Finset.mul_sum] at he
  unfold expectation at hr
  simpa only [expectation,hr] using he

end

/-! ## Replaying the disclosed errors on an exact table -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "price" => FirstMask.price d n (width k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Observer" => (Fin n → ZMod (modulus k)) →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

def Reads (F : Observer) := ∀ f g : Ys, (∀ j ∈ T, f j = g j) → F f = F g

def saved (g : Ys) : Ys := fun j ↦ if j ∈ T then g j else 0

def replay (F : Observer) (g : Ys) : Test := fun X ↦ F g (X + (0,saved T g))

noncomputable def actual (F : Observer) (s : Ks) :=
  𝔼 A : As, expectation errs (fun f ↦ accept (F f (draw s (f+Z s) A)))

noncomputable def random (F : Observer) :=
  expectation errs (fun f ↦ score ideal (F f))

noncomputable def mean (F : Observer) :=
  𝔼 s, |actual χ Z F s - random χ F|

theorem restore (F : Observer) (hr : Reads T F) (s : Ks) (A : As) (f g : Ys) :
    F (splice T f g) (draw s (splice T f g+Z s) A) =
      replay T F g (draw s (erase T f + Z s) A) := by
  rw [hr _ g (fun i hi ↦ by simp [splice,hi]),replay]
  apply congrArg (F g)
  have he : splice T f g = erase T f + saved T g := by
    funext i
    by_cases h : i ∈ T <;> simp [erase,saved,splice,h]
  refine Prod.ext (by simp [draw]) ?_
  simp only [he,draw,Prod.snd_add]
  abel

theorem real_law (F : Observer) (hr : Reads T F) (s : Ks) :
    actual χ Z F s = expectation errs (fun g ↦ score (table χ Z T s) (replay T F g)) := by
  simp only [actual,TaggedExact.formula,HelperEntropy.exchange errs]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [Affine.Rigidity.Public.swap,← independent χ T
    (fun f ↦ accept (F f (draw s (f+Z s) A)))]
  simp only [restore Z T F hr]

theorem ideal_law (F : Observer) :
    random χ F = expectation errs (fun g ↦ score ideal (replay T F g)) := by
  exact congrArg (expectation _) (funext fun g ↦ (TableParity.translated (F g) (0,saved T g)).symm)

theorem bound {a : ℕ} {δ : ℝ} (ht : Good χ Z T (price+a) δ) (F : Observer)
    (hr : Reads T F) (hf : ∀ f, Mixture S (F f) a) :
    mean χ Z F ≤ δ := by
  simp only [mean,real_law χ Z T F hr,ideal_law χ T F]
  refine (Finset.expect_le_expect fun s _ ↦ NativeAux.abs_average _ _ _).trans ?_
  rw [← HelperEntropy.exchange errs]
  refine le_trans ?_ (expectation_const errs δ).le
  unfold expectation
  exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
    (ht _ (ResponsePad.insert_cost (0,saved T g) (hf g))) ENNReal.toReal_nonneg

end

end FormalProof4FHE.LWE.GSWOneCircular.ErrorHints
