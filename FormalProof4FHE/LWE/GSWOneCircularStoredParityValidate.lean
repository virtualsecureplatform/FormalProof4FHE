import FormalProof4FHE.LWE.GSWOneCircularStoredParityFamily

/-! # Validating a proposed secret on the same key used by the solver -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
  (g : GSWGadget.Parameters q) (p : ℕ) (E : ℕ) (S : StoredView g n p → ProbComp (Bits n))
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "Mat" => Matrix (Fin n) (Fin (errorCount g n p)) (ZMod q)
local notation "Vec" => Fin (errorCount g n p) → ZMod q
local notation "Key" => keygen (n := n) (p := p) g χ

def center (A : Mat) (s : Bits n) := vecMul (binaryEmbed s) A + signal g p s

def check (X : Raw) (s : Bits n) := decide (∀ i,
  (LatticeCrypto.centeredRepr (X.2 i - center g p X.1 s i)).natAbs ≤ E)

def validate (X : StoredView g n p) :=
  check g p E (readView g (maskingView g X)) <$> S X

noncomputable def success :=
  expectation Key (fun x ↦ (Pr[= x.2 | S x.1]).toReal)

theorem accept (A : Mat) (s : Bits n) (e : Vec)
    (he : ∀ i, (LatticeCrypto.centeredRepr (e i)).natAbs ≤ E) :
    (Pr[= s | S (storeTranscript g (A, center g p A s + e))]).toReal ≤
      (Pr[= true | validate g p E S (storeTranscript g (A, center g p A s + e))]).toReal := by
  rw [← RandomCheck.indicator, ← RandomCheck.indicator, validate, expectation_map,
    readView_storeTranscript]
  apply Span.mono_E
  intro t
  by_cases ht : t = s
  · subst t
    simp [check, he]
  · simp only [ite_eq_right ht]; split <;> norm_num

theorem real_le (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    success χ g p S ≤ (Pr[= true | real g n p χ >>= validate g p E S]).toReal := by
  rw [success, expectation_congr_evalDist (keygen_realView_evalDist g χ),
    probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
      (real_normalized g n p χ) (validate g p E S))]
  simp only [fixedRealView, GSWBinaryRandomization.realView, bind_assoc, pure_bind,
    Span.bind_E, expectation_pure]
  rw [PartialSearch.event]
  apply Span.mono_E
  intro s
  rw [PartialSearch.event]
  apply Span.mono_E
  intro A
  rw [PartialSearch.event]
  unfold expectation
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ support (ProbComp.sampleIID M χ)
  · exact mul_le_mul_of_nonneg_left (accept g p E S A s e fun i ↦ hχ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)) ENNReal.toReal_nonneg
  · simp [probOutput_eq_zero_of_not_mem_support he]

theorem volume (A : Mat) (s : Bits n) :
    Fintype.card {b : Vec // check g p E (A,b) s = true} ≤ (2*E+1)^M := by
  let Window := fun i ↦ {x : ZMod q //
    (LatticeCrypto.centeredRepr (x - center g p A s i)).natAbs ≤ E}
  let F : {b : Vec // check g p E (A,b) s = true} → (∀ i, Window i) :=
    fun b i ↦ ⟨b.val i, (of_decide_eq_true b.property) i⟩
  have hi : Function.Injective F := by
    intro b c h
    exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  refine (Fintype.card_le_of_injective F hi).trans ?_
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (fun i _ ↦
    GSWQuadraticPreimageRowSupport.card_verification_window_le E (center g p A s i))).trans ?_
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
