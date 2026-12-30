module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameRefinement
public import FormalProof4FHE.HasteBoots.HayateSwitchBackBind
public import FormalProof4FHE.HasteBoots.HayateSwitchBackAuth

@[expose] public section
/-! A successful continuation cannot have exhausted its response.
Recover the exact draw and cursor at the local call site. -/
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

theorem successful {Y : Type} {fr : Frame} {get : Response → Option Y}
    {w : Y → Cursor → Outcome} (c : Config a)
    (ok : sample c.api.hash c.feed h [fr] get w = .done t) :
    ∃ z s, (∀ pack, offer c h fr get pack = some (pack z,tape,s)) ∧ w z s = .done t := by
  simp only [sample] at ok
  split at ok
  · contradiction
  rename_i z found
  exact ⟨z,_,fun pack => by rw [offer,found]; rfl,ok⟩

theorem head_done {coin : Sampler Response (Fin n → K)} {w : (Fin n → K) → Cursor → Outcome}
    (ok : Replay.rows c.api.hash c.feed h n coin w = .done t) :
    ∃ γ s, drawHead c h n coin = some ((coords γ).cell,tape,s) ∧ w γ s = .done t := by
  cases n with
  | zero => exact ⟨Fin.elim0,_,rfl,ok⟩
  | succ n =>
    rw [Replay.rows] at ok
    obtain ⟨γ,s,draw,run⟩ := successful c ok
    exact ⟨γ,s,draw (fun z => (coords z).cell),run⟩

theorem points_done {w : (P a j).Points → Cursor → Outcome}
    (ok : sample c.api.hash c.feed h [Wire.request 3 ((P a j).m * (P a j).t)]
      (channel liveRoots a j).points.read w = .done t) :
    ∃ z s, pointDraw c j h = some ((points (a := a) (j := j) z).cell,tape,s) ∧
      w z s = .done t := by
  obtain ⟨z,s,draw,run⟩ := successful c ok
  exact ⟨z,s,draw (fun z => (points (a := a) (j := j) z).cell),run⟩

theorem indices_done {w : (P a j).Draws → Cursor → Outcome}
    (ok : sample c.api.hash c.feed h [Wire.request 4 (P a j).count]
      (channel liveRoots a j).ids.read w = .done t) :
    ∃ ids s, indexDraw c j h = some (.custom (.index j ids),tape,s) ∧ w ids s = .done t := by
  obtain ⟨ids,s,draw,run⟩ := successful c ok
  exact ⟨ids,s,draw (fun v => .custom (.index j v)),run⟩

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
