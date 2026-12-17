module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGates
public import FormalProof4FHE.HasteBoots.WhirHonestWideLookup
import all FormalProof4FHE.HasteBoots.WhirHonestSelectedCells

@[expose] public section
/-! Bound the lookup work and all padded reciprocal candidates before choosing a seed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeBounds
open WhirLookupRegistration (Setup)
open WhirHonestProducerCost (cap)
open WhirHonestPaddingCandidates (Cell positions)
open WhirHonestPointers (Plan)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestPackageSampler (left right)
open WhirHonestGateCover (capacity padding)
open WhirHonestCompleteSize (config Limits)
open WhirHonestCompleteCollect (base)
open WhirHonestCompleteJoint (calls)
open WhirHonestQueryInputs (fixed)
open WhirHonestStreamDesign (Request)
noncomputable section

theorem work (s : Setup) : cap 9 1 s ≤ 96823 := by
  have le := WhirHonestWideLookup.setup s
  unfold WhirHonestShortRelease.draws at le
  unfold cap
  omega

theorem length (s : Setup) : WhirLookupLayout.length s.keys ≤ 32264 := by
  have le := s.fits
  unfold WhirLookupTop.first at le
  rw [show WhirStageWeights.usable = 32264 by decide] at le
  omega

def small (s : Setup) := s.keys.length ≤ 2^16 ∧ s.layers ≤ 39

theorem cells {s : Setup} {r : ℕ} (x : Plan s r) (h : small s) :
    (positions x).card ≤ 2^56 := by
  refine (Finset.card_le_univ _).trans ?_
  unfold Cell WhirLookupLayout.Req
  rw [Fintype.card_prod,Fintype.card_fin,WhirHonestSelectedCells.cube]
  change _ ≤ 2^16 * 2^40
  exact Nat.mul_le_mul h.1 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ h.2))

variable {ι : Type} [Fintype ι]

theorem seeds (u : Fixed) (items : ι → InputPlan u)
    (n : Fintype.card ι ≤ 2^22) (l : small u.base.br) (r : small u.base.ks) :
    capacity u items ≤ 2^80 := by
  have h (j : ι) : padding u (items j) ≤ 2^57 :=
    Nat.add_le_add (cells (left (items j)) l) (cells (right (items j)) r)
  have sum : ∑ j, padding u (items j) ≤ Fintype.card ι * 2^57 :=
    (Finset.sum_le_sum (fun j _ => h j)).trans (by simp)
  exact (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (length u.base.br) (length u.base.ks)) 1)
    (sum.trans (Nat.mul_le_mul_right _ n))).trans (by decide)

variable (r : Request) (ok : r.table.ready = true)

structure Shape : Prop where
  mode : r.layout = WhirHonestLayout.standalone
  tries : (config r ok).attempts = 1
  fuel : (config r ok).fuel = 9
  dim : (config r ok).k ≤ 12
  groups : (config r ok).gl + (config r ok).gr ≤ 2^32
  rl : (config r ok).rl ≤ 2^39
  rr : (config r ok).rr ≤ 2^39
  br : small (config r ok).br
  ks : small (config r ok).ks

theorem limits (h : Shape r ok) : Limits r ok := by
  refine ⟨h.mode,by rw [h.tries]; decide, by rw [h.fuel]; decide,
    h.dim.trans (by decide),h.groups,⟨h.rl,h.rr⟩,?_⟩
  unfold WhirHonestCompleteBudget.lookup WhirHonestProducerCost.budget
  rw [h.fuel,h.tries]
  exact (Nat.add_le_add (work _) (work _)).trans (by decide)

theorem fits (items : ι → InputPlan (fixed (base r ok))) (n : Fintype.card ι ≤ 2^22)
    (h : Shape r ok) : calls r ok * capacity (fixed (base r ok)) items ≤ 2^127 := by
  change _ ≤ 2^47 * 2^80
  exact Nat.mul_le_mul (WhirHonestCompleteSize.count _ _ (limits r ok h))
    (seeds _ items n h.br h.ks)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeBounds
