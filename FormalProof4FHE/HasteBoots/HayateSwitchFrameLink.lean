module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameRoute

@[expose] public section
/-! A nonterminal accepting iteration entails the corresponding
recursive vector call. All continuations share the same cursor at their
join. The induction premise concerns precisely the next iterator slot. -/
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
variable {rs : List Digest} {root next : Digest} {x u : Rust.Round}
    {xs : List Rust.Round} {last : List Sextic}
variable {r : Route (P a j)} {enc : r.Format Goldilocks} {ch : Channels Response r}
    {v : View (P a j)}
variable {tail : Route (P a k)} {tailEnc : tail.Format Goldilocks}
    {cs : Channels Response tail} {l : Plan.Layout (P a j) (P a k)}

theorem step_layer (valid : Valid b) (stage : b.stage i = stageAt a j)
    (lt : i < b.links) (succ : nextStage j = k) (link : Route.Link l)
    (track : Follows b (i+1) k tail tailEnc cs)
    (ih : entered c b (i+1) tail tailEnc cs last t)
    (rest : Tail b i (next::rs) (x::u::xs) last)
    (ans : v.answers = x.response (P a j))
    (ok : Active (engine c) b 99 ((carry root v).live b i) h t) :
    Rust.loop c.api c.feed c.coin last (.step l tail)
      (⟨encoding liveRoots a j,link⟩,tailEnc) (channel liveRoots a j,cs)
      (fmt a j i) root (next::rs) x (u::xs) v h = .done t := by
  obtain ⟨z,s,draw,opened⟩ := bind_child valid lt rest.key track.here rest.more.here ok
  obtain ⟨ids,y,w,checked,combined⟩ := inspect_layer (valid.answerCount (by omega) stage rest.here)
    stage rest.here ans opened
  obtain ⟨β,batch,batchEq,atLoop⟩ := reduce_claims stage combined
  obtain ⟨γ,result,cursor,stepsEq,atFold⟩ :=
    run_polys valid lt track.here rest.more.here atLoop
  have cont := shrink valid lt track.here rest.key succ link.size link.len atFold u
  have done := ih rest.more rfl cont
  erw [Rust.loop,track.channel_eq,draw,checked,batchEq,stepsEq]
  exact done

theorem loop (valid : Valid b) (track : Follows b i j r enc ch) :
    entered c b i r enc ch last t := by
  induction track with
  | @last i j stage endAt =>
    intro root rs x xs v h rest ans ok
    have nr := rest.rootCount
    have np := rest.roundCount
    rw [valid.roots,endAt] at nr
    rw [valid.checked.2.2.1,endAt,List.length_cons] at np
    have er : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ex : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst rs xs
    exact last_step valid stage endAt rest.here ans rest.table ok
  | @step i j k stage lt succ l link tail fmt cs more ih =>
    intro root rs x xs v h rest ans ok
    have nr := rest.rootCount
    have np := rest.roundCount
    rw [valid.roots] at nr
    rw [valid.checked.2.2.1,List.length_cons] at np
    cases rs with
    | nil => simp only [List.length_nil] at nr; omega
    | cons next rs =>
      cases xs with
      | nil => simp only [List.length_nil] at np; omega
      | cons u xs => exact step_layer valid stage lt succ link more ih rest ans ok

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
