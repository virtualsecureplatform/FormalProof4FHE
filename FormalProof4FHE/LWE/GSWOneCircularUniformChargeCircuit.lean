import FormalProof4FHE.LWE.GSWOneCircularReverseCubeSecurity

/-! # One test of a stored key selected after the shift -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformCharge
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
open PrecisionBudget (span)
open FreeSet (amount)
open NativeOrbit (jointly jointly_size)
open ReverseCube (Extend Indexed)

/-! ## Gate budgets for the products at one endpoint -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

noncomputable def eval (F : offer) (X : Obs) :=
  Pr[= true | F (save X)].toReal

noncomputable def widthAt (P : Polynomial ℕ) (n : ℕ) :=
  P.eval k + n*((queryPoly P).eval k + 1)

def Tests (P : Polynomial ℕ) (n : ℕ) (f : Obs → ℝ) :=
  ∃ F : offer, Mixture wire F (widthAt k P n) ∧ f = eval k F

theorem start (P : Polynomial ℕ) {F : offer} (hf : Mixture wire F (P.eval k)) :
    Tests k P 0 (eval k F) :=
  ⟨F,by simpa only [widthAt,zero_mul,add_zero] using hf,rfl⟩

theorem true_test (P : Polynomial ℕ) : Tests k P 0 (fun _ ↦ 1) := by
  refine ⟨_,ShiftBounds.constant k true _,?_⟩
  funext X
  simp [ShiftBounds.below,eval]

theorem unit {P : Polynomial ℕ} {n : ℕ} {f : Obs → ℝ} (hf : Tests k P n f) (X : Obs) :
    0 ≤ f X ∧ f X ≤ 1 := by
  obtain ⟨F,_,rfl⟩ := hf
  exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem shifted {b : ℕ} (F : offer) (hf : Mixture wire F b) (z : Obs) :
    Mixture wire (NativeShift.shifted k F z) ((queryPoly (Polynomial.C b)).eval k) :=
  NativeShift.shifted_gates k _ _ (by simpa only [Polynomial.eval_C] using hf) _

theorem extend {J : Type} (P : Polynomial ℕ) (V' : J → offer)
    (hv : ∀ i, Mixture wire (V' i) (P.eval k)) :
    Extend (Tests k P) (fun i ↦ eval k (V' i)) := by
  refine ⟨true_test k P,fun _ _ hf ↦ unit k hf,?_⟩
  intro n f hf j z
  obtain ⟨F,hg,rfl⟩ := hf
  let H := jointly F (V' j)
  refine ⟨NativeShift.shifted k H z,TableMoment.grow (shifted k H
    (jointly_size hg (hv j)) z) ?_,?_⟩
  · simp only [widthAt,queryPoly,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_C,Nat.succ_mul]
    omega
  funext X
  simp only [eval,NativeShift.shifted,unpack,readView_storeTranscript,H]
  exact (NativeOrbit.agree F (V' j) _).symm

end

noncomputable def budget (P : Polynomial ℕ) :=
  queryPoly (P + (Polynomial.X + 1) * (queryPoly P + 1))

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k

theorem room {P : Polynomial ℕ} {n : ℕ} (hn : n ≤ K) {F : offer}
    (hf : Mixture wire F (widthAt k P n)) (z : Obs) :
    Mixture wire (NativeShift.shifted k F z) ((budget P).eval k) := by
  apply TableMoment.grow (shifted k _ hf z)
  have hm := Nat.mul_le_mul_right ((queryPoly P).eval k+1) hn
  simp only [budget,queryPoly,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_C,
    Polynomial.eval_mul,Polynomial.eval_X,widthAt] at hm ⊢
  omega

end

/-! ## The clique shift with one test label at the last step -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "ideal" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Obs" => HelperEntropy.Observation k
local notation "m" => amount k
local notation "sets" => PositiveSet.sets k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "takeView" => unpack (native k) (publicSamples k) (n := dimension k)
local notation "L" => span k

def raw : ProbComp Obs := takeView <$> realView

noncomputable def shift (A : ↥sets) : Obs := (0,-ActiveProducts.correction k A.val)

theorem original (F : offer) :
    expectation (raw k) (eval k F) = score realView F := by
  let _ : Fintype (StoredParity.Circuit.View k) :=
    Fintype.ofEquiv _ (encoding g N pub).symm
  rw [raw,expectation_map,score,PartialSearch.event]
  apply congrArg (expectation realView)
  funext x
  have he : save (takeView x) = x := (encoding g N pub).symm_apply_apply x
  simp only [eval,he]

theorem independent (F : offer) : (𝔼 x, eval k F x) = score fair F := by
  simp only [eval,score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind,
    FormalProof4FHE.BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]

theorem translation (F : offer) (z : Obs) (a : ↥sets) :
    expectation (raw k) (fun x ↦ eval k F (x+z+shift k a)) =
      SecretFilter.translated k (NativeShift.shifted k F z)
        (0,IntervalOrder.change k a.val (fun _ ↦ true) + 0) := by
  rw [SecretFilter.translated,← original,SparseSigns.positive,add_zero]
  apply congrArg (expectation (raw k))
  funext x
  simp only [eval,NativeShift.shifted,unpack,readView_storeTranscript,shift,add_right_comm x z]

theorem indexed [Nonempty sets] {D : ℕ} (hd : D ≤ K) (P : Polynomial ℕ)
    {J : Type} [Fintype J] [Nonempty J] (hk : FreeSet.Ready k) (hs : 4*m ≤ L)
    (hj : Fintype.card J ≤ K^m) {δ : ℝ}
    (hu : SparseSigns.Bound k ((budget P).eval k) δ) :
    Indexed (shift k) (raw k) (Tests k P) J D δ := by
  intro n hn H hh a z
  choose F hf he using hh
  let name : Rows → J := fun A ↦ if h : A ∈ sets then a ⟨A,h⟩ else Classical.arbitrary _
  have ha (A : ↥sets) : name A.val = a A := by simp [name,A.property]
  have hc := SparseSigns.public_gap k hu (SparseSigns.budget k hk hs hj)
    (fun _ _ ↦ true) name (fun _ ↦ 0) (fun j ↦ NativeShift.shifted k (F j) z)
    (fun j ↦ room k (P := P) (hn.trans hd) (hf j) z)
  rw [ActiveSet.subtype_mean] at hc
  simp only [ha,NativeShift.shift_ideal] at hc
  simp only [he,translation,independent]
  exact hc

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformCharge
