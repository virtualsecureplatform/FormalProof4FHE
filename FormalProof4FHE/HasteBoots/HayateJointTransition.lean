module
public import FormalProof4FHE.HasteBoots.HayateJointPacket

@[expose] public section
/-! A successful first transition certifies the recursive script.
The verifier sees only the sampled entries. Equality on those entries
suffices for the claims, challenge frames and all residual updates. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace Verifier

namespace Packet
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {b : Registry} {names : Names} {s : Cursor}
    (pf : Packet i tail) (src : Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks) (api : Backend) (f : Feed)

theorem columns {mix : Scales (pf.width.val+1) Ext} {ids : (P a i).Draws}
    {z : Samples i Ext} {k : (Col i → Ext) → Cursor → Outcome}
    {script : Script Response} {c : Codec Metadata script}
    (pass : Report b api.hash names (pf.inspect api mix ids s k))
    (keeps : ∀ y t, Keeps b api.hash names t (k y t))
    (rest : ∀ y t, (firstView a i pf.point pf.targets z pf.answers mix).Matches y ids
        (firstWord a i (pf.layout.source i b.cache) mix) →
      Report b api.hash names (k y t) →
      Certified b api.hash f names (pf.style api.hash) t c) :
    Certified b api.hash f names (pf.style api.hash) s c := by
  unfold inspect at pass
  split at pass
  · exact False.elim pass
  · rename_i keys auth
    obtain ⟨start,seen⟩ := Backed.record (keeps _ _ pass)
    exact ⟨start,(rest _ _ (first_observed auth seen _ _ _ _ _) pass).2⟩

theorem transition_ok (z : Samples i Ext) (mix : Scales (pf.width.val+1) Ext)
    (h : Report b api.hash names (pf.transition src enc api f z mix s)) :
    Certified b api.hash f names (pf.style api.hash) s
      (routeCode b src.coin (.step l tail) src.steps
        (state liveRoots a i (pf.layout.source i b.cache,pf.point,pf.targets) z pf.answers mix) 0) := by
  rw [← first_dense,routeCode]
  rw [transition] at h
  let v := firstView a i pf.point pf.targets z pf.answers mix
  let style := pf.style api.hash
  refine Certified.send (word b q (style.roots 1)) rfl ?_
  refine Certified.draw h ?_
  intro u _ next
  refine Certified.send pf.replies trivial ?_
  refine Certified.draw next ?_
  intro ids _ pass
  refine pf.columns (a := a) (z := z) api f pass
    (fun _ _ => Keeps.sample_step fun _ _ => Keeps.scalar_steps _ _ _ fun _ _ _ =>
      Keeps.body _ _ _ _ _ _ _) ?_
  intro y t same ok
  rw [same.frames] at ok
  refine Certified.draw ok ?_
  intro β _ batched
  rw [same.batch_eq β] at batched
  refine scalars_ok _ _ _ _ batched ?_
  intro γ value w reduced
  have child := Certified.body (api := api) (f := f) (style := style) (coin := src.coin)
    tail enc.2 src.steps.2 pf.suffix (sexticFmt q) 1
    (v.advanceView enc.1.val enc.1.property y ids β u pf.replies γ value) reduced
  rw [same.to_child] at child
  exact child

end Packet
end Verifier

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
