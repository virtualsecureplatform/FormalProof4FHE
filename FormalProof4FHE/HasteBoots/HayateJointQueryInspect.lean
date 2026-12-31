module
public import FormalProof4FHE.HasteBoots.HayateJointQueryGroups

@[expose] public section
/-! Execute all first-stage openings at one shared list of sampled positions. Charge them by the length of the appended authentication log. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
open HayateWide (Reads)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api alt : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes} {A Y : Type} {w : A → Y} {I : Access A Y}

namespace Verifier.Packet
variable (pf : Packet i tail) (src : Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks)

theorem read_inspect {mix : Scales (pf.width.val+1) Ext} {ids : Fin (stage i).draws → Col i}
    {k : (A → Y) → (Col i → Ext) → Cursor → Outcome}
    (after : ∀ y, Access.Runnable (fun w => k w y)) :
    Access.Runnable (fun w s => pf.inspect (I.api w) mix ids s (k w)) := by
  let y := pf.layout.observe (i := i) pf.base ids mix
  choose code spec using after y
  intro s
  refine ⟨(pf.layout.grouped I pf.base ids).bind (fun v =>
    match v with
    | none => .done .reject
    | some ks => code (s.record ks)),?_⟩
  intro w
  rw [Reads.result_bind,Reads.cost_bind,Layout.grouped_eq]
  simp only [inspect]
  cases pass : pf.layout.authenticate (I.api w) pf.base ids with
  | none => exact ⟨rfl,fun _ h => by contradiction⟩
  | some ks =>
    refine ⟨(spec _ w).1,?_⟩
    intro t done
    have prev := (spec _ w).2 t done
    dsimp only
    have cost := Layout.grouped_cost pass
    have inc : (s.record ks).total = s.total+ks.length := by
      simp only [Cursor.record,Cursor.total,List.length_append]; omega
    omega

theorem inspect_again {mix : Scales (pf.width.val+1) Ext} {ids : Fin (stage i).draws → Col i}
    {k u : (Col i → Ext) → Cursor → Outcome}
    (next : ∀ y, Stable api.hash alt.hash (k y) (u y)) :
    Stable api.hash alt.hash (fun s => pf.inspect api mix ids s k)
      (fun s => pf.inspect alt mix ids s u) := by
  intro s t ht same
  unfold inspect at ht ⊢
  split at ht
  · contradiction
  rename_i ks ok
  obtain ⟨part,done⟩ := next _ _ _ ht same
  rw [Layout.grouped_again ok part.right]
  exact ⟨part.left,done⟩

end Verifier.Packet

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
