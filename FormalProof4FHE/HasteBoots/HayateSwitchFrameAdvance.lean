module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLast

@[expose] public section
/-! A nonterminal round binds the submitted child root before
drawing child points, feeds exactly the child answers, and only then
inspects the parent. Keep a continuation equation for the point draw. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable {c : Config a} {b : Args (Atom a)} {i : ℕ} {h t : Cursor}
variable {root : Digest} {x : Rust.Round} {v : View (P a j)}
    {child pts : Slot a} {ids : (P a j).Draws} {y : (P a j).Col → K}
variable {next : Digest} {u : Rust.Round}

def boundRoot (c : Config a) (h : Cursor) (r : Digest) :=
  h.feed c.api.hash [⟨8,List.ofFn r⟩]

def answered (c : Config a) (h : Cursor) (x : Rust.Round) :=
  h.feed c.api.hash [fieldFrame 6 (x.answers.val.map value)]

theorem enter_child (valid : Valid b) (step : i < b.links) (key : b.roots.get i = digest next)
    (ok : Active (engine c) b 99 ((carry root v).live b i) h t) :
    Active (engine c) b 114 ((130,(b.stage (i+1)).cell)::(carry root v).nonfinal b i)
      (boundRoot c h next) t := by
  have enter := child_more ok (by rw [valid.limit]; omega)
    (by have := valid.narrow; omega) step
  have here : Active (engine c) b 108 ((carry root v).nonfinal b i) h t := enter
  have got := next_root here (by rw [valid.roots]; exact step) key
  obtain ⟨r,s,call,more⟩ := digest_view got
  change some (digest next,h) = some (r,s) at call
  cases call
  obtain ⟨w,u,s,call,more⟩ := bind_root more
  change some (Cell.empty,tape,boundRoot c h next) = some (w,u,s) at call
  cases call
  exact more

theorem bind_child (valid : Valid b) (step : i < b.links) (key : b.roots.get i = digest next)
    (layer : b.stage (i+1) = stageAt a k) (here : b.round (i+1) = round u)
    (ok : Active (engine c) b 99 ((carry root v).live b i) h t) :
    ∃ z s,
      (∀ w, sample c.api.hash c.feed (boundRoot c h next)
        [request 3 ((P a k).m * (P a k).t)] (channel liveRoots a k).points.read w = w z s) ∧
      Active (engine c) b 117 ((carry root v).bound b i
        (.present (b.stage (i+1)).cell) (points (a := a) (j := k) z).cell) (answered c s u) t := by
  obtain ⟨z,tp,s,call,more⟩ := child_points (enter_child valid step key ok)
  rw [layer] at call
  change pointDraw c k (boundRoot c h next) = some (z,tp,s) at call
  unfold pointDraw at call
  obtain ⟨z,rfl,rfl,draw⟩ := offer_eq c call
  have size := valid.checked.2.2.1
  have fit := valid.narrow
  obtain ⟨ans,tp,w,call,more⟩ := child_answers more (by omega) (by omega)
  rw [here] at call
  obtain ⟨rfl,rfl,hw⟩ := absorb_fields call
  change w = s.feed c.api.hash [fieldFrame 6 (elements (fields (a := a) u.answers.val).cell)] at hw
  rw [elements_fields] at hw
  subst w
  exact ⟨z,s,draw,more⟩

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
