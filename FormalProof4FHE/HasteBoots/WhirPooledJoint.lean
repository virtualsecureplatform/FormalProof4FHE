module
public import FormalProof4FHE.HasteBoots.WhirPooledSlot
public import FormalProof4FHE.HasteBoots.WhirDynamicSecurity

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledJoint
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicScript (Salt Bank Slot Op Reply issued bytes invalid bit)
open WhirDynamicGame (Entry Registry Realization Game advance decideReply)
open WhirDynamicLocal (packet decoder outage)
open WhirDynamicBinding (matchesPair)
open WhirDynamicCharge (price fault)
open WhirDynamicTrace (debit Failure)
open WhirHonestAdaptivePlan (value cost)
open WhirMultiFeedback (check)
open WhirMultiInteraction (view)
open WhirMultiObserve (Seen branch)
open WhirMultiComplete (Job)
open WhirMultiRegistration (Public)
open WhirHonestStreamEightyPublic (correct)
open OracleProgram (Program)
open WhirPooledLedger (bill alert fee problem admission)
open WhirPooledAverage (mean unitCost unitRate)
open WhirMultiRead (Tape)
open WhirDynamicScript (Plan)
open scoped Classical
noncomputable section

open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment realize shared)
open WhirDynamicScript (dist)
variable (t : Trusted) (c : Context) {n : ℕ} (g : Game n)

def risk (W : ℕ) := (W : ENNReal) * (unitRate + unitCost)

def event (W : ℕ) : Set (Realization n) :=
  {z | ∃ i, alert t c z i g (fun _ => none) W}

theorem joint (W : ℕ) (hi : W ≤ 2^48) :
    iid dist n (event t c g W) ≤ risk W := by
  let d : Registry n := fun _ => none
  let D := fun i z => bill t c z g d W i
  have md (i) : Measurable (D i) := WhirPooledVisible.measurable t c i g d W
  have each (i) : iid dist n {z | alert t c z i g d W} ≤
      mean (iid dist n) (D i) * (unitRate + unitCost) :=
    WhirPooledFiber.fiber dist i _ _ (WhirPooledVisible.visible t c i g d W).2 (md i)
      _ fun z => WhirPooledSlot.slot t c z i g d W rfl hi
  rw [show event t c g W = ⋃ i, {z | alert t c z i g d W} by ext; simp [event,d]]
  refine (measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => each i)).trans ?_)
  rw [← Finset.sum_mul]
  unfold risk
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  unfold mean
  rw [← lintegral_finsetSum (f := fun i z => (D i z : ENNReal)) Finset.univ (fun i _ => (measurable_of_countable (fun k : ℕ => (k : ENNReal))).comp (md i))]
  refine (lintegral_mono (g := fun _ => (W : ENNReal)) ?_).trans (by simp)
  intro z
  change (∑ i, (D i z : ENNReal)) ≤ (W : ENNReal)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (WhirPooledLedger.conserved t c z g d W)

theorem fit (B W : ℕ) (h : 3 * B ≤ 4 * W) :
    risk B ≤ (W : ENNReal) / 2^128 := by
  unfold risk unitRate unitCost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  have hh : (3:ℝ)*B ≤ 4*W := by exact_mod_cast h
  norm_num
  linarith

variable {k : ℕ} (code : Fin n ↪ (Fin k → Byte)) (salt : Salt ↪ (Fin 32 → Byte))

theorem pooled (W : ℕ) (hi : W ≤ 2^48) :
    experiment n (realize code salt ⁻¹' event t c g W) ≤ risk W :=
  ((shared code salt).measure_preimage_le _).trans (joint t c g W hi)

theorem legacy (W : ℕ) (hi : W + n ≤ 2^48) :
    experiment n {x | ∃ b, Failure t c (realize code salt x) g (fun _ => none) b ∧
      ∑ i, b i ≤ W} ≤ risk (W+n) := by
  refine (measure_mono ?_).trans (pooled t c g code salt _ hi)
  rintro x ⟨b,h,le⟩
  exact WhirPooledLedger.original t c _ h _ (by simpa [WhirPooledLedger.vacant] using le)

theorem original (W : ℕ) (hi : W + n ≤ 2^48) (lo : 3*n ≤ W) :
    experiment n {x | ∃ b, Failure t c (realize code salt x) g (fun _ => none) b ∧
      ∑ i, b i ≤ W} ≤ (W : ENNReal) / 2^128 :=
  (legacy t c g code salt W hi).trans (fit _ _ (by omega))

end
end FormalProof4FHE.HasteBoots.WhirPooledJoint
