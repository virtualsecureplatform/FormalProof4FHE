module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameAdvance
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameShrink

@[expose] public section
/-! Link an iterator offset to a typed schedule. Each constructor
fixes the actual sampler and encoder at that offset and the successor
stage for nonterminal folds. -/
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

inductive Follows (b : Args (Atom a)) :
    (i : ℕ) → (j : Fin 6) → (r : Route (P a j)) →
      r.Format Goldilocks → Channels Response r → Prop where
  | last {i : ℕ} {j : Fin 6} (stage : b.stage i = stageAt a j) (endAt : i = b.links) :
    Follows b i j (.last _) (encoding liveRoots a j) (channel liveRoots a j)
  | step {i : ℕ} {j k : Fin 6} (stage : b.stage i = stageAt a j) (lt : i < b.links)
      (succ : nextStage j = k) {l : Plan.Layout (P a j) (P a k)} (link : Route.Link l)
      {tail : Route (P a k)} {fmt : tail.Format Goldilocks} {cs : Channels Response tail}
      (more : Follows b (i+1) k tail fmt cs) :
    Follows b i j (.step l tail) (⟨encoding liveRoots a j,link⟩,fmt) (channel liveRoots a j,cs)

theorem Follows.here (track : Follows b i j r enc ch) : b.stage i = stageAt a j := by
  cases track with
  | last h _ | step h _ _ _ _ => exact h

theorem Follows.channel_eq (track : Follows b i j r enc ch) :
    first (s := r) ch = channel liveRoots a j := by
  cases track <;> rfl

def entered (c : Config a) (b : Args (Atom a)) (i : ℕ)
    (r : Route (P a j)) (enc : r.Format Goldilocks) (ch : Channels Response r)
    (last : List Sextic) (t : Cursor) : Prop :=
  ∀ {root : Digest} {rs : List Digest} {x : Rust.Round} {xs : List Rust.Round}
    {v : View (P a j)} {h : Cursor},
    Tail b i rs (x::xs) last →
    v.answers = x.response (P a j) →
    Active (engine c) b 99 ((carry root v).live b i) h t →
    Rust.loop c.api c.feed c.coin last r enc ch (fmt a j i) root rs x xs v h = .done t

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
