import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleFixedTime

/-! # Fix the decoder coins once for the whole distribution of paths -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

theorem predict_shift (z : Piv) (v : View k) :
    predict (cutoff k) (native k) (publicSamples k) (alter k z D) v =
      predict (cutoff k) (native k) (publicSamples k) D (update k z v) := by
  funext y
  simp only [predict,StoredParity.predictor,StoredParity.oracle,StoredParity.attempt,
    StoredParity.probe,StoredParity.high,StoredParity.smear,liftObserver,alter,moved,
    update,raw,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,add_zero,
    sub_add_eq_add_sub,add_right_comm _ _ (expand k z)]

noncomputable def chanceAt (p t : ℕ) := expectation (path T t) fun z ↦
  StoredParity.chance (cutoff k) (fresh k) (native k) (publicSamples k)
    (alter k z D) (Query.depth p k)

theorem chance_law (p t : ℕ) :
    chanceAt k D p t = expectation (path T t) fun z ↦
      StoredParity.success (fresh k) (native k) (publicSamples k) (fun v ↦
        StoredParity.solver (cutoff k) (native k) (publicSamples k) D (Query.depth p k)
          (update k z v)) := by
  simp only [chanceAt,StoredParity.chance,StoredParity.success,StoredParity.solver,predict_shift]

theorem fix_path (b t : ℕ) (S : Candidate k) (h : Decodes (wires k) S b) :
    ∃ f : Guess k, (∀ j, Builds (wires k) {fun x ↦ f x j} b) ∧
      (expectation (path T t) fun z ↦ StoredParity.success (fresh k) (native k)
        (publicSamples k) (fun v ↦ S (update k z v))) ≤ recoveryAt k f t := by
  obtain ⟨J',inst,p,f,hp,ht,hf,he⟩ := h
  have hn : (Finset.univ : Finset J').Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ recoveryAt k (f j) t) hn
  refine ⟨f i,hf i,?_⟩
  have hs (x : View k) (s : Fin N → Bool) :
      Pr[= s | S x].toReal = ∑ j, p j *
        Pr[= s | (pure (f j x) : ProbComp (Fin N → Bool))].toReal := by
    rw [← StoredParity.Circuit.hit, he]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← StoredParity.Circuit.hit, map_pure]
  have hw (z : Piv) : StoredParity.success (fresh k) (native k) (publicSamples k)
      (fun v ↦ S (update k z v)) = ∑ j, p j * wins k (shiftedGuess k (f j) z) := by
    unfold wins StoredParity.success expectation
    simp_rw [hs,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
  calc
    _ = ∑ j, p j * recoveryAt k (f j) t := by
      simp_rw [hw,recoveryAt,expectation,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
    _ ≤ ∑ j, p j * recoveryAt k (f i) t := Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hi j hj) (hp j)
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

variable (O : ∀ j, ViewObserver j) (m : ℕ → ℕ)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)
    (hm : ∀ j, threshold j ≤ m j)

include hl ho hm in
theorem chance_decay (p : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (chanceAt j (O j) p (m j))) := by
  let A := votePoly p (queryPoly B)
  have h (j : ℕ) : Decodes (wires j) (WeakCompiler.candidate O p j) (A.eval j) := by
    have hc := vote_bound p j (queryPoly B)
    rw [query_eval] at hc
    exact recover_size (predict (cutoff j) (native j) (publicSamples j) (O j))
      Query.basis (reply (native j) (publicSamples j)
        (show modulus j = 2^width j by unfold modulus; rfl) (ho j) (cutoff j)) hc
  choose f hf hu using fun j ↦ fix_path j _ (m j) _ (h j)
  refine negligible_of_le ?_ (recovery_decay hl A f hf m hm)
  intro j
  rw [chance_law]
  exact ENNReal.ofReal_le_ofReal (hu j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
