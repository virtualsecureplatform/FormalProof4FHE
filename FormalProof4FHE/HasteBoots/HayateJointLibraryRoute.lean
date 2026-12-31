module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryTail

@[expose] public section
/-! A dependent schedule records the stage, encoding
and challenge maps that correspond to each extension. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

open Model (Config)
variable {cfg : Config a} {b : Inputs (Atom a)} {v : View (P a j)}
    {x : Rust.Round} {layer : ℕ} {y : (P a j).Col → K} {ids : (P a j).Draws}
    {o : Outcome} {s r : Site (Atom a) Cursor}

variable {rs : List Digest} {root next : Digest} {xx : Rust.Round}
    {xs : List Rust.Round} {last : List Sextic}
variable {rte : Route (P a j)} {enc : rte.Format Goldilocks} {ch : Channels Response rte}

inductive Follows (b : Inputs (Atom a)) :
    (i : ℕ) → (j : Fin 6) → (r : Route (P a j)) →
      r.Format Goldilocks → Channels Response r → Prop where
  | last {i : ℕ} {j : Fin 6} (stage : b.stage (i+1) = stageAt a j) (endAt : i+1 = b.links) :
    Follows b i j (.last _) (encoding liveRoots a j) (channel liveRoots a j)
  | step {i : ℕ} {j k : Fin 6} (stage : b.stage (i+1) = stageAt a j) (lt : i+1 < b.links)
      (succ : Model.nextStage j = k) {l : Plan.Layout (P a j) (P a k)} (link : Route.Link l)
      {tail : Route (P a k)} {fmt : tail.Format Goldilocks} {cs : Channels Response tail}
      (more : Follows b (i+1) k tail fmt cs) :
    Follows b i j (.step l tail) (⟨encoding liveRoots a j,link⟩,fmt) (channel liveRoots a j,cs)

theorem Follows.here (track : Follows b i j rte enc ch) : b.stage (i+1) = stageAt a j := by
  cases track with
  | last h _ | step h _ _ _ _ => exact h

theorem Follows.channel_eq (track : Follows b i j rte enc ch) :
    first (s := rte) ch = channel liveRoots a j := by
  cases track <;> rfl


def entered (cfg : Config a) (b : Inputs (Atom a)) (i : ℕ)
    (r : Route (P a j)) (enc : r.Format Goldilocks) (ch : Channels Response r) : Prop :=
  ∀ {root : Digest} {rs : List Digest} {x : Rust.Round} {xs : List Rust.Round}
    {last : List Sextic} {v : View (P a j)} {h : Cursor},
    Tail b i (root::rs) (x::xs) last →
    v.answers = x.response (P a j) →
    realizes cfg (phase b (i+1) v h)
      (Rust.loop cfg.api cfg.feed cfg.coin last r enc ch (sexticFmt (P a j)) root rs x xs v h)

theorem end_route (ok : Valid b) (stage : b.stage (i+1) = stageAt a j)
    (endAt : i+1 = b.links) :
    entered cfg b i (.last (P a j)) (encoding liveRoots a j) (channel liveRoots a j) := by
  intro root rs x xs last v h remaining eq
  have len := ok.length
  have lt : i < b.links := by omega
  have a₁ := remaining.rootCount
  have a₂ := remaining.roundCount
  rw [List.length_cons] at a₁ a₂
  have nr : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have nx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst rs xs
  have count := ok.checked.2.2.2.2.2.1
  rw [remaining.table,← endAt,stage] at count
  erw [Rust.loop]
  refine last_table (v := v) (i := i+1) (mix := .rows _ v.rows) ok endAt stage remaining.table ?_
  intro ids t
  refine inspect ok lt stage remaining.here remaining.key (ok.counts lt stage remaining.here).1 eq ?_
  intro y s
  exact terminal stage remaining.table count _

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
