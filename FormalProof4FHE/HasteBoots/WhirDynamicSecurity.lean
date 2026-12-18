module
public import FormalProof4FHE.HasteBoots.WhirDynamicDomains
public import FormalProof4FHE.HasteBoots.WhirDynamicTrace

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicSecurity
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section
open WhirDynamicLocal (publish outage decoder)
open WhirDynamicScript
open WhirMultiInteraction (Budget)
open WhirMultiFeedback (check)
open WhirHonestStreamEightyPublic (correct)
open WhirDynamicGame
open WhirDynamicBinding (matchesPair delivered)
open WhirDynamicCharge (price fault alarm immediate propagate)
open WhirDynamicFiber (iid)
open WhirDynamicJoint (reserve event joint)

open WhirDynamicDomains (splitWorld splitLaw each zipLaw)
open WhirDynamicTrace (bad Failure unified)

variable {n k : ℕ} (slot : Fin n ↪ (Fin k → Byte)) (salt : Salt ↪ (Fin 32 → Byte))

def experiment (n : ℕ) := (iid coins n).prod law

/-- Fixed width slot || 32-byte salt || setup/online byte || original input.
Only the server's salt coins are outside the public oracle. -/
def realize (x : (Fin n → Salt) × World) : Realization n :=
  fun i => (x.1 i,fun r => WhirMultiDomains.tapes
    (splitWorld salt (splitWorld slot x.2 i) r))

theorem shared : MeasurePreserving (realize slot salt) (experiment n)
    (iid WhirDynamicScript.dist n) := by
  have bank : MeasurePreserving (fun w r => WhirMultiDomains.tapes (splitWorld salt w r))
      law banks := (each WhirMultiDomains.shared (2^256)).comp (splitLaw salt)
  have all := (each bank n).comp (splitLaw slot)
  let f := fun w i r => WhirMultiDomains.tapes (splitWorld salt (splitWorld slot w i) r)
  have pair : MeasurePreserving (Prod.map id f) (experiment n) ((iid coins n).prod (iid banks n)) := by
    refine ⟨measurable_id.prodMap all.measurable,?_⟩
    have eq : law.map f = iid banks n := all.map_eq
    rw [experiment,← Measure.map_prod_map _ _ measurable_id (show Measurable f from all.measurable),
      Measure.map_id,eq]
  exact (zipLaw (μ := coins) (ν := banks) n).comp pair

variable (t : Trusted) (c : Context) (g : Game n)

theorem adaptive (limit : Fin n → ℕ) (W : ℕ) (budget : reserve limit ≤ W) :
    experiment n (realize slot salt ⁻¹' bad t c g limit) ≤ (W : ENNReal) / 2^128 := by
  by_cases hi : W ≤ 2^128
  · have bound (i : Fin n) : limit i ≤ 2^128 :=
      (Nat.le_add_right _ 3).trans ((Finset.single_le_sum
        (f := fun l => limit l + 3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (budget.trans hi))
    exact ((shared slot salt).measure_preimage_le _).trans ((unified t c g limit bound).trans
      (ENNReal.div_le_div_right (by exact_mod_cast budget) _))
  · have prob : IsProbabilityMeasure (experiment n) := by
      unfold experiment iid
      infer_instance
    refine (prob_le_one).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),one_mul]
    exact_mod_cast (le_of_not_ge hi)

/-- A pooled work limit also allows all the work to be spent on any
one decoder, at the cost of a factor n in this bound. -/
theorem pooled (W : ℕ) :
    experiment n {x | ∃ bill, Failure t c (realize slot salt x) g (fun _ => none) bill ∧
      ∑ i, bill i ≤ W} ≤ ((n * (W+3) : ℕ) : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (adaptive slot salt t c g (fun _ => W) _ (by simp [reserve]))
  rintro x ⟨bill,h,le⟩
  exact ⟨bill,h,fun i => (Finset.single_le_sum (f := bill) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans le⟩

theorem lifetime (limit : Fin n → ℕ) (budget : reserve limit ≤ 2^48) :
    experiment n (realize slot salt ⁻¹' bad t c g limit) ≤ 1 / 2^80 := by
  refine (adaptive slot salt t c g limit _ budget).trans (le_of_eq ?_)
  rw [Nat.cast_pow,Nat.cast_ofNat,ENNReal.div_eq_div_iff
    (by positivity) (by finiteness) (by positivity) (by finiteness),mul_one,← pow_add]

end
end FormalProof4FHE.HasteBoots.WhirDynamicSecurity
