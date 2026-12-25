module
public import FormalProof4FHE.HasteBoots.WhirPooledFull
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Security
public import FormalProof4FHE.HasteBoots.WhirPooledLegacy

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13Pooled
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirDynamicScript (Salt Plan Slot Op Reply bit)
open WhirDynamicGame (Game Entry Registry Realization advance decideReply)
open WhirHonestStreamDesign (Request)
open WhirDynamicLifetime (valid protectedRun)
open WhirConcreteV13Profile (config)
open WhirMultiComplete (Job)
open WhirHonestAdaptivePlan (cost value)
open WhirDynamicLocal (packet roots publish)
open WhirConcreteV13Protocol (Command Pads Client prove verify sound complete encode compile result)
open WhirConcreteV13Key (Coins)
open WhirConcreteV13Setup (setup)
open WhirConcreteV13Encoding (slot salt)
open WhirDynamicSecurity (experiment realize)
open WhirDynamicJoint (reserve)
open WhirConcreteV13Security (obligation correctStep)
open WhirPooledLedger (alert fee)
open WhirPooledJoint (risk event)
open scoped Classical
noncomputable section

variable (t : Trusted) {n : ℕ} (coins : Fin n → Pads) (z : Realization n)

def safe : Client n → Registry n → ℕ → Prop
  | .stop, _, _ => True
  | .step i cmd f, d, limit =>
    let op := encode (coins i) cmd
    let r := decideReply t config (z i) (d i) op
    let k := fee t config (z i) (d i) op
    k ≤ limit → obligation t (coins i) (z i) (d i) cmd ∧
      safe (f r) (Function.update d i (advance (d i) op r))
        (limit - k)

theorem refineRun (g : Client n) (d : Registry n) (W : ℕ)
    (h : ∀ i, ¬ alert t config z i (compile coins g) d W) :
    safe t coins z g d W := by
  induction g generalizing d W with
  | stop => trivial
  | step i cmd f ih =>
    intro paid
    simp only [compile,alert] at h
    refine ⟨correctStep _ _ _ _ _ (WhirDynamicLifetime.step _ _ _ _ _ ?_),ih _ _ _ ?_⟩
    · intro bad
      exact h i ⟨paid,.inl ⟨rfl,WhirPooledLedger.includeFault _ _ _ _ _ bad⟩⟩
    · intro l hit
      exact h l ⟨paid,.inr hit⟩

variable (a : Coins) (fit : n ≤ 2^64) (attack : Trusted → Client n)

def failure (limit : ℕ) : Set ((Fin n → Salt) × World) :=
  {x | let w := WhirConcreteV13Setup.split x
       let pk := setup a w.1
       ¬ safe pk coins (realize (slot fit) salt w.2) (attack pk) (fun _ => none) limit}

theorem transfer (W : ℕ) (b : ENNReal)
    (h : ∀ pk, experiment n (realize (slot fit) salt ⁻¹'
      event pk config (compile coins (attack pk)) W) ≤ b) :
    experiment n (failure coins a fit attack W) ≤ b := by
  let E := fun pk : Trusted => realize (slot fit) salt ⁻¹'
    event pk config (compile coins (attack pk)) W
  refine (measure_mono ?_).trans (WhirConcreteV13Setup.integrate a
    (WhirDynamicFiber.iid WhirDynamicScript.coins n) E _ ?_)
  · intro x bad
    by_contra no
    exact bad (refineRun _ _ _ _ _ _ fun i h => no ⟨i,h⟩)
  · exact fun p => h _

theorem sharp (W : ℕ) (hi : W ≤ 2^48) :
    experiment n (failure coins a fit attack W) ≤ risk W :=
  transfer coins a fit attack W _ fun _ => WhirPooledJoint.pooled _ _ _ _ _ W hi

/-- Full nontrivial range. No per-slot work limit is supplied by the client. -/
theorem full (W : ℕ) (hi : W ≤ 2^128) :
    experiment n (failure coins a fit attack W) ≤ (W : ENNReal) / 2^128 :=
  transfer coins a fit attack W _ fun _ => WhirPooledFull.pooled _ _ _ _ _ fit W hi

theorem work (W : ℕ) :
    experiment n (failure coins a fit attack W) ≤ (W : ENNReal) / 2^128 := by
  by_cases hi : W ≤ 2^128
  · exact full coins a fit attack W hi
  · have prob : IsProbabilityMeasure (experiment n) := by
      unfold experiment WhirDynamicFiber.iid
      infer_instance
    refine prob_le_one.trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),one_mul]
    exact_mod_cast (le_of_not_ge hi)

theorem security (W : ℕ) (hi : W ≤ 2^48) :
    experiment n (failure coins a fit attack W) ≤ (W : ENNReal) / 2^128 :=
  (sharp coins a fit attack W hi).trans (WhirPooledJoint.fit _ _ (by omega))

theorem lifetime :
    experiment n (failure coins a fit attack (2^48)) ≤ 1 / 2^80 := by
  refine (security coins a fit attack _ le_rfl).trans (le_of_eq ?_)
  rw [Nat.cast_pow,Nat.cast_ofNat,ENNReal.div_eq_div_iff
    (by positivity) (by finiteness) (by positivity) (by finiteness),mul_one,← pow_add]

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13Pooled
