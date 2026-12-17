import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothCircuit

/-! # Hiding one selected bit of a public subset sum under binary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
variable (n : ℕ)
local notation "S" => Prediction.Bits n
local notation "W" => width k
local notation "AType" => Matrix (Fin (D)) (Fin (n+1)) R
local notation "V" => Fin (n+1) → R
local notation "X" => (AType) × (V)
local notation "Coins" => Fin n → Fin (M) × Fin (M)
local notation "Raw" => Fin n → Y
local notation "Out" => (Y) × R
local notation "lwe" => binary (D) (n+1) (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective (avg_close)
local notation "realX" => LearningWithErrors.distr lwe
local notation "randX" => LearningWithErrors.uniformDistr lwe
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "err" => ProbComp.sampleIID (n+1) chi
local notation "src" => batch (modulus k) (D) (n+1) W
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

noncomputable def sumAdv (b : (X) → Bool) :=
  |(expectation realX fun x ↦ if b x then (1:ℝ) else 0) -
    (expectation randX fun x ↦ if b x then (1:ℝ) else 0)|

theorem sum_compile (hu : n+1 ≤ N) (b : (X) → Bool) {a : ℕ} (hb : Builds src {b} a) :
    ∃ f : Input shorter k → Bool, Builds (inputs shorter k) {f} a ∧
      sumAdv k n b = Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k f := by
  obtain ⟨f,hf,he⟩ := extendSamples chi (hu.trans (DigitResponse.n_le k)) b hb
  refine ⟨f,hf,Eq.trans ?_ he⟩
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    LearningWithErrors.realExperiment,LearningWithErrors.randomExperiment,
    PartialSearch.event,PartialSearch.event]
  have h (x : (X)) : Pr[= true | (pure (b x) : ProbComp Bool)].toReal =
      if b x then (1:ℝ) else 0 := by cases h : b x <;> simp [probOutput_pure]
  simp_rw [h]
  rfl

theorem sum_max (hu : n+1 ≤ N) (a : ℕ) :
    ∃ f : Input shorter k → Bool, Builds (inputs shorter k) {f} a ∧
      ∀ b : (X) → Bool, Builds src {b} a → sumAdv k n b ≤
        Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k f := by
  let Tests := {b : (X) → Bool // Builds src {b} a}
  let _ : Nonempty Tests := ⟨⟨fun _ ↦ false,(Builds.constant _ _).budget (Nat.zero_le _)⟩⟩
  obtain ⟨b,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun b : Tests ↦ sumAdv k n b.val) Finset.univ_nonempty
  obtain ⟨f,hf,he⟩ := sum_compile k n hu b.val b.property
  exact ⟨f,hf,fun c hc ↦ (h ⟨c,hc⟩ (Finset.mem_univ _)).trans_eq he⟩

theorem transfer (hu : n+1 ≤ N) (P : Polynomial ℕ) :
    ∃ g : Input shorter k → Bool, Builds (inputs shorter k) {g} ((testCost P).eval k) ∧
      ∀ (f : Observer k n), readsSum k n f (P.eval k) → ∀ b,
      |expectation realX (pay k n f b) - value k n f b| ≤ costL g := by
  obtain ⟨g,hg,h⟩ := sum_max k n hu ((testCost P).eval k)
  refine ⟨g,hg,fun f hf b ↦ ?_⟩
  rw [← blind_value]
  unfold pay
  apply col_average
  intro a
  apply col_average
  intro s
  exact h _ (answer_build k n ((Nat.le_succ n).trans hu) f P hf b a s)

theorem bit_secure (hl : Hard shorter) (r : ℕ → ℕ) (hn : ∀ i, reserve i ≤ r i)
    (hu : ∀ i, r i + 1 ≤ dimension i) (P : Polynomial ℕ) (F : ∀ i, Observer i (r i))
    (hf : ∀ i, readsSum i (r i) (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      |value i (r i) (F i) false - value i (r i) (F i) true|) := by
  choose g hg he using fun i ↦ transfer i (r i) (hu i) P
  have hh := hl (testCost P) g hg
  refine negligible_of_le ?_ (negligible_ofReal_add hh (negligible_ofReal_add slack_negligible hh))
  intro i
  apply ENNReal.ofReal_le_ofReal
  have h0 := he i _ (hf i) false
  rw [abs_sub_comm] at h0
  have hr := real_close i _ (hn i) ((Nat.le_succ _).trans (hu i)) (F i)
  exact (abs_sub_le _ _ _).trans (add_le_add h0
    ((abs_sub_le _ _ _).trans (add_le_add hr (he i _ (hf i) true))))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
