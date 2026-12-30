module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackReduce
public import FormalProof4FHE.HasteBoots.HayateSwitchBackShrink
public import FormalProof4FHE.HasteBoots.HayateSwitchBackLast

@[expose] public section
/-! The complete verifier loop also runs in the converse direction.
A vector success constructs a successful continuation at the same
root, stage, and cursor with arbitrary dead locals. -/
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
open Back (Ensures)
variable {c : Config a} {b : Args (Atom a)} {i : ℕ} {h t : Cursor}
variable {rs : List Digest} {root next : Digest} {x u : Rust.Round}
    {xs : List Rust.Round} {last : List Sextic}
variable {r : Route (P a j)} {enc : r.Format Goldilocks} {ch : Channels Response r}
    {v : View (P a j)}
variable {tail : Route (P a k)} {tailEnc : tail.Format Goldilocks}
    {cs : Channels Response tail} {l : Plan.Layout (P a j) (P a k)}

def sufficient (c : Config a) (b : Args (Atom a)) (i : ℕ)
    (r : Route (P a j)) (enc : r.Format Goldilocks) (ch : Channels Response r)
    (last : List Sextic) (t : Cursor) : Prop :=
  ∀ {root : Digest} {rs : List Digest} {x : Rust.Round} {xs : List Rust.Round}
    {v : View (P a j)} {h : Cursor},
    Tail b i rs (x::xs) last →
    v.answers = x.response (P a j) →
    Rust.loop c.api c.feed c.coin last r enc ch (fmt a j i) root rs x xs v h = .done t →
    Ensures (engine c) b 99 ((carry root v).live b i) h t

theorem through_layer (valid : Valid b) (stage : b.stage i = stageAt a j)
    (lt : i < b.links) (succ : nextStage j = k) (link : Route.Link l)
    (track : Follows b (i+1) k tail tailEnc cs)
    (ih : sufficient c b (i+1) tail tailEnc cs last t)
    (rest : Tail b i (next::rs) (x::u::xs) last)
    (ans : v.answers = x.response (P a j))
    (ok : Rust.loop c.api c.feed c.coin last (.step l tail)
      (⟨encoding liveRoots a j,link⟩,tailEnc) (channel liveRoots a j,cs)
      (fmt a j i) root (next::rs) x (u::xs) v h = .done t) :
    Ensures (engine c) b 99 ((carry root v).live b i) h t := by
  erw [Rust.loop,track.channel_eq] at ok
  refine through_child valid lt rest.key track.here rest.more.here ok ?_
  intro z s opened
  refine through_inspect (valid.answerCount (by omega) stage rest.here)
    stage rest.here ans opened ?_
  intro ids y w combined
  refine through_batch stage combined ?_
  intro β batch atLoop
  refine through_polys valid lt track.here rest.more.here atLoop ?_
  intro γ result cursor atFold
  refine through_shrink (u := u) valid lt track.here rest.key succ link.size link.len ?_
  exact ih rest.more rfl atFold

theorem through_loop (valid : Valid b) (track : Follows b i j r enc ch) :
    sufficient c b i r enc ch last t := by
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
    exact through_last valid stage endAt rest.here ans rest.table ok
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
      | cons u xs => exact through_layer valid stage lt succ link more ih rest ans ok

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
