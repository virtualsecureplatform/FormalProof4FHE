module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteBudget

@[expose] public section
/-! Check the sampling range and full verifier cap on finite recipe tables. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteSize
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestCompleteCollect (base price)
open WhirHonestCompleteBudget (total lookup fits)
open WhirHonestCompleteJoint (calls candidates Range)
open WhirHonestCompleteDirect (bits difficulty)
open WhirHonestDecoderPublic (Plan)
open WhirHonestLayout (standalone)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamPrice (cap)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestProducerCost (budget)
open WhirHonestStreamEightyGame (rows)
open WhirHonestGateCover (capacity upper bound)
open WhirHonestPackageRun (InputPlan)
noncomputable section

variable (r : Request) (ok : r.table.ready = true)

abbrev config := (base r ok).c

structure Limits : Prop where
  mode : r.layout = standalone
  tries : 0 < (config r ok).attempts
  fuel : (config r ok).fuel ≤ 32
  dim : (config r ok).k ≤ 2^32
  groups : (config r ok).gl + (config r ok).gr ≤ 2^32
  size : rows r.table
  work : lookup (config r ok) ≤ 2^43

theorem initial (h : Limits r ok) :
    price r ok ≤ 262140 + (lookup (config r ok) +
      ((config r ok).rl+(config r ok).rr+8)*((config r ok).fuel+3)) + 262140 := by
  let c := config r ok
  have le (s : WhirLookupRegistration.Setup) :
      WhirHonestProducerCost.cap c.fuel 1 s ≤ WhirHonestProducerCost.cap c.fuel c.attempts s := by
    unfold WhirHonestProducerCost.cap
    gcongr
    exact h.tries
  unfold price WhirHonestFixedSampling.commands WhirHonestJointHistory.limit
  rw [h.mode,WhirHonestFourRoots.standalone]
  exact Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.add_le_add (Nat.add_le_add (le c.br) (le c.ks)) le_rfl)) le_rfl

theorem enough (h : Limits r ok) : total (config r ok) (price r ok) ≤ cap := by
  have row : (config r ok).rl + (config r ok).rr ≤ 2^40 :=
    (Nat.add_le_add h.size.1 h.size.2).trans (by decide)
  refine le_trans ?_ (fits (config r ok) _ 262140 rfl h.fuel h.dim h.groups row h.work (by decide))
  unfold total
  exact Nat.add_le_add (Nat.add_le_add (initial r ok h) le_rfl) le_rfl

theorem count (h : Limits r ok) : calls r ok ≤ 2^47 := by
  have le := enough r ok h
  unfold total price cap at le
  unfold calls
  omega

variable {ι : Type} [Fintype ι] (items : ι → InputPlan (fixed (base r ok))) (route : Digest → ι)

theorem calibrated (p : Plan) (h : Limits r ok)
    (fuel : (config r ok).fuel = p.base.fuel) (min : 9 ≤ p.base.fuel)
    (dim : p.base.k ≤ 2^32) (same : plans (base r ok) = items ∘ route)
    (small : calls r ok * capacity (fixed (base r ok)) items ≤ 2^127) :
    Range p r ok standalone := by
  refine ⟨by rw [h.mode]; exact WhirHonestRecipeSelection.single,WhirHonestParent.early,
    min,fuel,?_,count r ok h,?_⟩
  · unfold candidates
    rw [same]
    exact (Nat.mul_le_mul_left _ ((Finset.card_le_card (upper _ items route)).trans
      (bound _ items))).trans small
  · have le := h.fuel
    rw [fuel] at le
    exact (WhirHonestCompleteLimit.range p.base (bits p) (difficulty p)
      (le.trans (by decide)) dim).trans (by decide)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteSize
