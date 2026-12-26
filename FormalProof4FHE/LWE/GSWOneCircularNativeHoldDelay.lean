import FormalProof4FHE.LWE.GSWOneCircularNativeHoldSingle

/-! # Sampling a fresh LWE challenge after preparing all other hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHold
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

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full

/-! ## Refreshing a helper mask and its independent error -/

section
variable {X : Type} [Fintype X] {n : ℕ}

def exchangeAt (i : Fin n) (p : (Fin n → X) × X) :=
  (Function.update p.1 i p.2,p.1 i)

omit [Fintype X] in
theorem exchange_twice (i : Fin n) : Function.Involutive (exchangeAt (X := X) i) := by
  intro p
  simp only [exchangeAt,Function.update_self,Function.update_idem,Function.update_eq_self,
    Prod.mk.eta]

theorem exchange_mass (μ : ProbComp X) (i : Fin n) (x : Fin n → X) (z : X) :
    Pr[= x | ProbComp.sampleIID n μ] * Pr[= z | μ] =
      Pr[= Function.update x i z | ProbComp.sampleIID n μ] * Pr[= x i | μ] := by
  simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn]
  have he : (∏ j ∈ Finset.univ.erase i, Pr[= Function.update x i z j | μ]) =
      ∏ j ∈ Finset.univ.erase i, Pr[= x j | μ] :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.prod_erase_mul _ (fun j ↦ Pr[= x j | μ]) (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j ↦ Pr[= Function.update x i z j | μ]) (Finset.mem_univ i),
    he,Function.update_self,mul_right_comm]

theorem refresh_error (μ : ProbComp X) (i : Fin n) (f : (Fin n → X) → ℝ) :
    (expectation (ProbComp.sampleIID n μ) fun x ↦
      expectation μ fun z ↦ f (Function.update x i z)) =
      expectation (ProbComp.sampleIID n μ) f := by
  let w (p : (Fin n → X) × X) := Pr[= p.1 | ProbComp.sampleIID n μ] * Pr[= p.2 | μ]
  have he : (∑ p, (w p).toReal * f (exchangeAt i p).1) = ∑ p, (w p).toReal * f p.1 := by
    refine Fintype.sum_equiv (show _ ≃ _ from
      ⟨exchangeAt i,exchangeAt i,exchange_twice i,exchange_twice i⟩) _ _ (fun p ↦ ?_)
    exact congrArg (fun u : ℝ≥0∞ ↦ u.toReal * f (exchangeAt i p).1) (exchange_mass μ i p.1 p.2)
  have hr (x : Fin n → X) : expectation μ (fun _ ↦ f x) = f x := expectation_const μ _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [w,exchangeAt,ENNReal.toReal_mul,mul_assoc,← Finset.mul_sum] at he
  unfold expectation at hr
  simpa only [expectation,hr] using he
end

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "L" => Fin (length k) → ZMod (base k)
open NativeNoisy (input errors noise)

def column (i : Fin N) (C : Cmat) (a : L) : Cmat :=
  fun r ↦ Function.update (C r) i (a r)

def exchangeCol (i : Fin N) (p : (Cmat) × (L)) : (Cmat) × (L) :=
  (column k i p.1 p.2,fun r ↦ p.1 r i)

theorem column_twice (i : Fin N) : Function.Involutive (exchangeCol k i) := by
  intro p
  refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  · simp only [exchangeCol,column,Function.update_idem,Function.update_eq_self]
  simp only [exchangeCol,column,Function.update_self]

theorem refresh_mask (i : Fin N) (f : (Cmat) → ℝ) :
    (𝔼 C, 𝔼 a, f (column k i C a)) = 𝔼 C, f C := by
  have he : (𝔼 p, f (exchangeCol k i p).1) = 𝔼 p : (Cmat) × (L), f p.1 :=
    Fintype.expect_equiv
      ⟨exchangeCol k i,exchangeCol k i,column_twice k i,column_twice k i⟩ _ _ fun _ ↦ rfl
  simpa only [NativePad.avg_prod,Finset.expect_const Finset.univ_nonempty,exchangeCol] using he

end

/-! ## Independent sampling after committing to the side information -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "thin" => ProbComp.sampleIID (count k) (narrow k)
local notation "R" => ZMod (base k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "L" => Fin (length k) → ZMod (base k)
open NativeNoisy (input errors noise)

theorem delay (i : Fin N) (f : V → Ks → Kp → (Cmat) → Mask → (Body) → ℝ) :
    (expectation (errors k) fun η ↦ 𝔼 s, 𝔼 t, 𝔼 C, 𝔼 A, expectation thin fun e ↦
      expectation (noise k) fun z ↦ 𝔼 a, f (Function.update η i z) s t (column k i C a) A e) =
    expectation (errors k) fun η ↦ 𝔼 s, 𝔼 t, 𝔼 C, 𝔼 A, expectation thin fun e ↦ f η s t C A e := by
  have he (η : V) (s : Ks) (t : Kp) (C : Cmat) :
      (𝔼 A, expectation thin fun e ↦ 𝔼 a, f η s t (column k i C a) A e) =
      𝔼 a, 𝔼 A, expectation thin fun e ↦ f η s t (column k i C a) A e := by
    simp only [HelperEntropy.exchange thin]
    rw [Finset.expect_comm]
  simp only [Amplify.swapE thin (noise k),← HelperEntropy.exchange (noise k),he]
  have hc (η : V) (s : Ks) (t : Kp) :=
    refresh_mask k i (fun C ↦ 𝔼 A, expectation thin fun e ↦ f η s t C A e)
  simp only [hc]
  exact refresh_error (noise k) i (fun η ↦
    𝔼 s, 𝔼 t, 𝔼 C, 𝔼 A, expectation thin fun e ↦ f η s t C A e)

def place (i : Fin N) (p : NativeNoisy.Sample k) (a : L) (z : R) : NativeNoisy.Sample k :=
  (p.1,column k i p.2.1 a,Function.update p.2.2 i z)

def response (t : Kp) (a : L) (z : R) : R := binaryEmbed t ⬝ᵥ a + z

theorem inject (i : Fin N) (s : Ks) (t : Kp) (C : Cmat) (η : V) (a : L) (z : R) (B : Obs) :
    place k i (place k i (B,C,hint k C t s η) 0 0) a (response k t a z) =
      (B,column k i C a,hint k (column k i C a) t (omitAt k i s) (Function.update η i z)) := by
  refine Prod.ext rfl (Prod.ext (funext fun r ↦ ?_) (funext fun j ↦ ?_))
  · simp only [place,column,Function.update_idem]
  by_cases hj : j = i
  · subst j
    simp [place,NativeNoisy.affine,column,binaryEmbed,omitAt,response]
  simp [place,NativeNoisy.affine,column,omitAt,binaryEmbed,hj]

/-- Internal state. Only the second component is released after the
challenge is installed. The designated column and response are first erased. -/
def prepare (i : Fin N) : ProbComp (Kp × NativeNoisy.Sample k) := do
  let η ← errors k
  let s ← $ᵗ Ks
  let t ← $ᵗ Kp
  let C ← $ᵗ (Cmat)
  let A ← $ᵗ Mask
  let e ← thin
  return (t,place k i (input k s t A e,C,hint k C t s η) 0 0)

def genuine (i : Fin N) : ProbComp (NativeNoisy.Sample k) := do
  let p ← prepare k i
  let z ← noise k
  let a ← $ᵗ (L)
  return place k i p.2 a (response k p.1 a z)

def independent (i : Fin N) : ProbComp (NativeNoisy.Sample k) := do
  let p ← prepare k i
  let a ← $ᵗ (L)
  let u ← $ᵗ R
  return place k i p.2 a u

theorem genuine_score (i : Fin N) (F : NativeNoisy.Test k) :
    score (genuine k i) F = score (ordinary k i) F := by
  simp only [score,genuine,prepare,ordinary,sample,NativeNoisy.fixed,bind_assoc,
    LawfulMonad.pure_bind,inject,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact delay k i (fun η s t C A e ↦
    Pr[= true | F (input k s t A e,C,hint k C t (omitAt k i s) η)].toReal)

def erase (i : Fin N) (F : NativeNoisy.Test k) : NativeNoisy.Test k := fun p ↦ do
  let u ← $ᵗ R
  F (p.1,p.2.1,Function.update p.2.2 i u)

theorem independent_score (i : Fin N) (F : NativeNoisy.Test k) :
    score (independent k i) F = score (random k i) F := by
  have he : score (random k i) F = score (ordinary k i) (erase k i F) := by
    simp only [score,random,bind_assoc,LawfulMonad.pure_bind]
    rfl
  rw [he,← genuine_score]
  simp only [score,independent,genuine,erase,place,bind_assoc,LawfulMonad.pure_bind,
    Function.update_idem,PartialSearch.event,expectation_const]

noncomputable def advantageAt (i : Fin N) (F : NativeNoisy.Test k) :=
  |score (genuine k i) F - score (independent k i) F|

theorem circular_iff_fresh (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ k, ViewObserver k), Small d P → ∀ j : Index,
      negligible (fun k ↦ ENNReal.ofReal (advantageAt k (j k) (test k (d k)))) := by
  rw [circular_iff_single hl,Secure]
  simp only [advantageAt,genuine_score,independent_score,gap]

/-- A sufficient generalization allowing any efficient observation of
the marked batch, with arbitrary preprocessing of the helper matrix and words. -/
theorem circular_of_all (hl : Hard dimension)
    (h : ∀ (P : Polynomial ℕ) (F : ∀ k, NativeNoisy.Test k), NativeNoisy.Efficient F P →
      ∀ j : Index, negligible (fun k ↦ ENNReal.ofReal (advantageAt k (j k) (F k)))) :
    Circular := (circular_iff_fresh hl).mpr fun P d hd ↦ h _ _ (NativeNoisy.test_efficient P d hd)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHold
