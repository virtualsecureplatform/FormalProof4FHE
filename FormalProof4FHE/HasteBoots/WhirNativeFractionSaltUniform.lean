module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSaltVisible

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSaltUniform
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Slot Reply coins)
open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment)
open WhirConcreteV13ClassicalDomain (Raw session)
open WhirMultiObserve (Seen)
open WhirNativeFractionActivationGame (Schedule)
open scoped Classical
noncomputable section

variable {n : ℕ} (fit : n ≤ 2^64) (x : Raw n)
    (free : Fin n → Prop) (g : Schedule n)

/-- Uniform independent slots. Repeated values keep their original mass. -/
theorem uniform (p q : Fin n → Salt) :
    iid coins n {p} = iid coins n {q} := by
  simp only [iid,Measure.pi_singleton,WhirDynamicScript.guess]

theorem invariant (e : Equiv.Perm (Fin n → Salt)) :
    MeasurePreserving e (iid coins n) (iid coins n) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun a => ?_⟩
  have rev : e ⁻¹' {a} = {e.symm a} := by ext x; exact e.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),rev,uniform _ a]

theorem measurableSeen {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] [Countable A]
    {f : Ω → A} (h : Seen f) : Measurable f := by
  intro s _
  exact WhirMultiObserve.branch h (fun a _ => a ∈ s) fun a => by
    by_cases ha : a ∈ s <;> simp [ha]

variable (e : World → Equiv.Perm (Fin n → Salt)) (ok : ∀ a, Seen (fun w => e w a))

include ok in
theorem visible : Measurable (fun x : Raw n => e x.2 x.1) :=
  measurable_from_prod_countable_right fun a => measurableSeen (ok a)

include ok in
theorem backwards : ∀ a, Seen (fun w => (e w).symm a) := by
  intro a b
  have eq : {w | (e w).symm a = b} = {w | e w b = a} := by
    ext w
    exact (e w).symm_apply_eq.trans eq_comm
  rw [eq]
  exact ok b a

def shuffle (witness : ∀ a, Seen (fun w => e w a)) : Raw n ≃ᵐ Raw n where
  toFun x := (e x.2 x.1,x.2)
  invFun x := ((e x.2).symm x.1,x.2)
  left_inv x := Prod.ext ((e x.2).symm_apply_apply x.1) rfl
  right_inv x := Prod.ext ((e x.2).apply_symm_apply x.1) rfl
  measurable_toFun := (visible e witness).prodMk measurable_snd
  measurable_invFun := (visible _ (backwards e witness)).prodMk measurable_snd

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSaltUniform
