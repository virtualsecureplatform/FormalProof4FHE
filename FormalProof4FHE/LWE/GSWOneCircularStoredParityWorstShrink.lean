import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstHardFace

/-! # Recovering the hidden secret on the internal quadratic batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical


open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Correction.Affine (Body)
open Correction.Affine.Rigidity.Public (verify)
open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval deterministic)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (point_mix)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)


local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

variable {r : ℕ → ℕ} (e : LayoutAt r k) (b : Bits (dimension k - r k))
local notation "Ext" => Masks (modulus k) (dimension k - r k) M
local notation "L" => HalfAt r k

abbrev Decoder (d : ℕ → ℕ) (j : ℕ) := HalfAt d j → Bits (d j)

def innerKey (s : Bits (r k)) : ProbComp L :=
  (fun x ↦ x + internal k e s) <$> Twin.fixed (fresh k) M s

def innerFits (D : Decoder r k) (a : ℕ) : Prop :=
  ∀ i, Builds (batch (modulus k) (r k) M (width k)) {fun x ↦ D x i} a

noncomputable def innerScore (D : Decoder r k) (s : Bits (r k)) :=
  Pr[= s | D <$> innerKey k e s].toReal

def shrinkKey (B : Ext) : Decoder r k := fun x i ↦
  f (prepare g PP e id (exterior g PP e b B) x) (e (.inl i))

theorem shrink_size (B : Ext) (P : Polynomial ℕ) (hf : Fits k f (P.eval k)) :
    innerFits k (shrinkKey k f e b B) ((budget P).eval k) := by
  intro i
  rw [budget_eval]
  exact (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.compose g PP e
    (show modulus k = 2^width k by unfold modulus; rfl) id (exterior g PP e b B)
    (hf (e (.inl i)))).budget (by unfold Security.count; omega)

def correctOn (t : Secret k) : ViewObserver k :=
  fun v ↦ pure (decide (f v = t))

theorem score_correct (t : Secret k) :
    score k f t = Extrapolate.score (fixedKey (fresh k) t)
      (liftObserver g N PP (correctOn k f t)) := by
  rw [score,chance,← RandomCheck.indicator,expectation_map,Extrapolate.score,
    PartialSearch.event]
  apply congrArg (expectation _)
  funext x
  by_cases h : f (save x) = t <;> simp [liftObserver,correctOn,h,probOutput_pure]

theorem shrink_success (s : Bits (r k)) :
    score k f (Restriction.join e Bool (s,b)) ≤
      𝔼 B, innerScore k e (shrinkKey k f e b B) s := by
  rw [score_correct,face_law]
  apply Finset.expect_le_expect
  intro B _
  rw [Extrapolate.score,PartialSearch.event,innerScore,← RandomCheck.indicator,
    expectation_map,innerKey,expectation_map]
  apply Span.mono_E
  intro x
  let V := prepare g PP e id (exterior g PP e b B) (x + internal k e s)
  have hw : onHalf g PP (correctOn k f (Restriction.join e Bool (s,b))) e
      (pad e (internal k e s) + exterior g PP e b B) x =
      correctOn k f (Restriction.join e Bool (s,b)) V := by
    unfold onHalf Tangent.Clique.Direct.Reorder.Block.Fixed.shifted
    rw [← add_assoc,← pad_sum]
    unfold liftObserver V prepare
    apply congrArg (fun y ↦ correctOn k f (Restriction.join e Bool (s,b)) (save y))
    refine Prod.ext ?_ rfl
    ext i j
    let y := x + internal k e s
    let z := exterior g PP e b B
    change Sum.elim y.1 (0 : Ext) (e.symm i) j + z.1 i j =
      Sum.elim (fun a ↦ y.1 a j) (fun _ ↦ 0) (e.symm i) + z.1 i j
    cases e.symm i <;> rfl
  rw [hw]
  by_cases h : f V = Restriction.join e Bool (s,b)
  · have hc : shrinkKey k f e b B (x + internal k e s) = s := by
      funext i
      change f V (e (.inl i)) = s i
      simp [h,Restriction.join]
    simp [correctOn,h,hc,probOutput_pure]
  simp [correctOn,h,probOutput_pure]
  split <;> norm_num

noncomputable def innerWins (D : Decoder r k) := 𝔼 s, innerScore k e D s

theorem shrink_average (P : Polynomial ℕ) (hf : Fits k f (P.eval k)) :
    ∃ D : Decoder r k, innerFits k D ((budget P).eval k) ∧
      wins k f ≤ innerWins k e D := by
  let V := fun t : Bits (dimension k - r k) × Ext ↦ innerWins k e (shrinkKey k f e t.1 t.2)
  obtain ⟨⟨b₀,B₀⟩,_,hv⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
  refine ⟨shrinkKey k f e b₀ B₀,shrink_size k f e b₀ B₀ P hf,?_⟩
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← Fintype.expect_equiv (Restriction.join e Bool)
      (fun x ↦ score k f (Restriction.join e Bool x)) (score k f) (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro t _
  refine (Finset.expect_le_expect (fun s _ ↦ shrink_success k f e t s)).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun B _ ↦ hv (t,B) (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
