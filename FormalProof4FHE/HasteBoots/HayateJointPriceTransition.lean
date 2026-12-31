module
public import FormalProof4FHE.HasteBoots.HayateJointPriceTrees

@[expose] public section
/-! Account for the row mixture draw, the first grouped fold,
and every subsequent recursive sumcheck and column opening. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes}

namespace Verifier.Packet
variable (pf : Packet i tail) (src : Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks) (api : Backend) (f : Feed)
open Usage (sample_step scalar_steps)

theorem inspect_cost {mix : Scales (pf.width.val+1) Ext} {ids : (P a i).Draws}
    {next : (Col i → Ext) → Cursor → Outcome}
    (more : ∀ y t, Usage t (next y t) m n) :
    Usage s (pf.inspect api mix ids s next)
      (pf.layout.groups * treeCost (P a i)+m) n := by
  intro t ok
  unfold inspect at ok
  split at ok
  · contradiction
  rename_i keys opened
  have limit := Layout.charged (a := a) (i := i) opened
  obtain ⟨bound,draws⟩ := more _ _ _ ok
  simp only [Cursor.record,List.length_append] at bound draws
  exact ⟨by omega,draws⟩

def groupedCost (a : Setup) (pf : Packet i tail) :=
  6 + pf.layout.groups * treeCost (P a i) + 2*q.d + bodyCost tail

theorem transition_cost (z : Samples i Ext) (mix : Scales (pf.width.val+1) Ext) :
    Usage s (pf.transition src enc api f z mix s)
      (groupedCost a pf) (3+q.d+tail.cost) := by
  let price := 2*q.d+bodyCost tail
  let base := pf.layout.groups * treeCost (P a i)
  let coins := q.d+tail.cost
  rw [transition,show groupedCost a pf = 1+(1+(1+(1+(base+(2+price))))) by
    unfold groupedCost base price; omega,
    show 3+q.d+tail.cost = 1+(1+(1+coins)) by unfold coins; omega]
  apply Usage.feed (xs := [⟨8,List.ofFn ((pf.style api.hash).roots 1)⟩])
    (m := 1+(1+(1+(base+(2+price)))))
  refine sample_step (m := 1+(1+(base+(2+price)))) (n := 1+(1+coins)) fun _ _ => ?_
  apply Usage.feed (xs := [fieldFrame 6 (flatten pf.replies)]) (m := 1+(base+(2+price)))
  refine sample_step (m := base+(2+price)) (n := 1+coins) fun _ _ => ?_
  refine pf.inspect_cost api (m := 2+price) fun _ _ => ?_
  refine sample_step (m := price) (n := coins) fun _ _ => ?_
  exact scalar_steps _ _ _ fun _ _ _ => Usage.body _ _ _ _ _ _ _

theorem run_cost :
    Usage s (pf.run src enc api f s) (3+groupedCost a pf) (2+(3+q.d+tail.cost)) := by
  rw [run,show 3+groupedCost a pf = 1+(1+(1+groupedCost a pf)) by omega,
    show 2+(3+q.d+tail.cost) = 1+(1+(3+q.d+tail.cost)) by omega]
  refine sample_step (m := 1+(1+groupedCost a pf)) (n := 1+(3+q.d+tail.cost)) fun _ _ => ?_
  apply Usage.feed (xs := [fieldFrame 6 (flat pf.answers)]) (m := 1+groupedCost a pf)
  exact sample_step fun _ _ => pf.transition_cost src enc api f _ _

end Verifier.Packet

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
