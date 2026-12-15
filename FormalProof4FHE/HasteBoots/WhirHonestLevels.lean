module
public import FormalProof4FHE.HasteBoots.WhirHonestLayerMessages

@[expose] public section
/-! Compute masked child messages from the tree. Honest normalized
polynomials meet both endpoint equations without a soundness event. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLevels
open WhirGoldFour (K)
open WhirOtp (Memory pad)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Row)
open WhirGkrLayout (Chain Index child point eqValue)
open WhirGkrRewind (Exact Level tree parent halves mix mix_eval reduce oracle actual)
open WhirGkrLayer (folded cross Endpoints)
open WhirHonestLayerMessages (polys state partialSum finish)
open WhirAuxBuilder (unmask)
open WhirClaimWords (encode decoded)
noncomputable section

variable {s : Setup} {n m : ℕ} (c : Chain s n m) (j : Index s) (a : Memory)
    (t : Level s (j.val+1+1))

def children (flags : Row s → Fin 4 → Fin 4 → Bool) (i : Row s) (u : Fin 4) :=
  encode (halves t i (c.layers j).rho u + pad a (WhirGkrLayout.base j i + 4*u.val))
    (flags i u)

theorem childValues (flags : Row s → Fin 4 → Fin 4 → Bool)
    (written : (c.layers j).children = children c j a t flags) :
    Exact c a (j.val+1) j.isLt t := by
  intro i
  funext u
  change unmask a (child c j i u) = halves t i (c.layers j).rho u
  simp only [unmask,child,written,children,decoded,add_sub_cancel_right]

theorem previous (h : Exact c a j.val j.isLt.le (parent t)) (i : Row s) :
    folded c j i a = reduce c j (parent t) i := by
  have eq := h i
  rw [WhirGkrTerminal.layer_inputs,WhirGkrTerminal.layer_point] at eq
  have read (l : Fin 2) := mix_eval (point c j) (parent t) i l
  simp only [← eq] at read
  rw [reduce,← read 0,← read 1]
  rfl

theorem endpoints (left : Exact c a j.val j.isLt.le (parent t))
    (right : Exact c a (j.val+1) j.isLt t) (poly : (c.layers j).poly = polys c j a t) :
    Endpoints c j a := by
  constructor
  · rw [state c j a t poly _ (Nat.zero_le _),partialSum]
    simp only [WhirGateSteps.total,WhirGateSteps.empty_point,pow_zero,inv_one,one_mul,
      previous c j a t left,WhirGkrRewind.total]
  · have e : eqValue c j = WhirGateCubic.equality (point c j) (c.layers j).rho := by
      apply Finset.prod_congr rfl
      intro i _
      exact add_comm _ _
    have eq (i : Row s) : cross c j i a = actual c j t (c.layers j).rho i := by
      have h : (fun l => unmask a (child c j i l)) = halves t i (c.layers j).rho := right i
      unfold cross actual
      rw [h]
      rfl
    rw [state c j a t poly _ le_rfl,finish,e]
    simp only [oracle,eq]

variable (v : Level s (s.layers+1))

structure Written : Prop where
  children : ∀ i : Index s, ∃ flags, (c.layers i).children =
    WhirHonestLevels.children c i a (tree v (i.val+1) i.isLt) flags
  polys : ∀ i : Index s, (c.layers i).poly =
    WhirHonestLayerMessages.polys c i a (tree v (i.val+1) i.isLt)

theorem levels (root : Exact c a 0 (Nat.zero_le _) (tree v 0 (Nat.zero_le _)))
    (h : Written c a v) (k : ℕ) (le : k ≤ s.layers) : Exact c a k le (tree v k le) := by
  cases k with
  | zero => exact root
  | succ k =>
    let i : Index s := ⟨k,le⟩
    obtain ⟨flags,eq⟩ := h.children i
    exact childValues c i a _ flags eq

theorem trace (root : Exact c a 0 (Nat.zero_le _) (tree v 0 (Nat.zero_le _)))
    (h : Written c a v) :
    (∀ i, Endpoints c i a) ∧ Exact c a s.layers le_rfl v ∧ ∀ i, WhirGkrLayout.Checks c i := by
  have all := levels c a v root h
  refine ⟨fun i => endpoints c i a _ ?_ (all _ i.isLt) (h.polys i),?_,
    fun i => WhirHonestLayerMessages.checks c i a _ (h.polys i)⟩
  · have first := all i.val i.isLt.le
    rw [WhirGkrRewind.branch i v] at first
    exact first
  · simpa only [WhirGkrRewind.root_leaf] using all _ le_rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestLevels
