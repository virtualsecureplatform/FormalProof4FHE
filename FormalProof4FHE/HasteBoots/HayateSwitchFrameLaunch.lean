module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLink

@[expose] public section
/-! The first two sampler calls start from the actual prepared
header. In particular the initial row request uses ilog2 of the checked
stage row count, including when this is zero. -/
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
variable {rest : SetupTail} {arg : Rust.Public} {pf : Rust.Proof} {x : Rust.Round}

def args (c : Config a) (rest : SetupTail) (arg : Rust.Public) (pf : Rust.Proof) :=
  load arg pf (inputs (a := a) c.api rest arg)

theorem header (ok : Active (engine c) (args c rest arg pf) 50 [] (initial c.api rest arg) t) :
    Active (engine c) (args c rest arg pf) 54 [(69,tape)] (Rust.beginAt c.api rest arg) t := by
  have actual : (args c rest arg pf).root = digest arg.root := rfl
  obtain ⟨v,s,op,more⟩ := start_call actual (root_slot ok actual)
  have eq : some (tape,Rust.beginAt c.api rest arg) = some (v,s) :=
    (start_eq c.api rest arg pf).symm.trans op
  cases eq
  exact more

theorem sample_head (valid : Valid b) (stage : b.stage 0 = stageAt a c.top)
    (here : b.round 0 = round x) (ok : Active (engine c) b 54 [(69,tape)] h t) :
    ∃ z s,
      (∀ w, sample c.api.hash c.feed h [request 3 ((P a c.top).m*(P a c.top).t)]
        (channel liveRoots a c.top).points.read w = w z s) ∧
      Active (engine c) b 72 [(69,tape),(74,(points (a := a) (j := c.top) z).cell)]
        (answered c s x) t := by
  obtain ⟨z,tp,s,op,more⟩ := first_points ok
  rw [stage] at op
  change pointDraw c c.top h = some (z,tp,s) at op
  unfold pointDraw at op
  obtain ⟨z,rfl,rfl,draw⟩ := offer_eq c op
  obtain ⟨ans,tp,w,op,more⟩ := first_answers more (by rw [valid.checked.2.2.1]; omega)
  rw [here] at op
  obtain ⟨rfl,rfl,hw⟩ := absorb_fields op
  change w = s.feed c.api.hash [fieldFrame 6 (elements (fields (a := a) x.answers.val).cell)] at hw
  rw [elements_fields] at hw
  subst w
  exact ⟨z,s,draw,more⟩

theorem sample_rows {z : Slot a} (stage : b.stage 0 = stageAt a c.top)
    (ok : Active (engine c) b 72 [(69,tape),(74,z)] h t) :
    ∃ γ s,
      (∀ w, Replay.rows c.api.hash c.feed h (P a c.top).d c.head w = w γ s) ∧
      Active (engine c) b 83 [(69,tape),(74,z),(85,.custom (.rows (P a c.top).d γ))] s t := by
  obtain ⟨g,tp,s,op,more⟩ := first_draw ok (by rw [stage]; exact pow_ne_zero _ (by decide))
  have lg : (b.stage 0).rows.log2 = (P a c.top).d := by
    rw [stage]; exact Nat.log2_two_pow
  rw [lg] at op
  change (if (P a c.top).d = (P a c.top).d then drawHead c h (P a c.top).d c.head
    else none) = some (g,tp,s) at op
  rw [ite_eq_left rfl] at op
  obtain ⟨γ,rfl,rfl,draw⟩ := drawHead_eq c op
  obtain ⟨r,u,op,more⟩ := first_eq more
  change some (Cell.custom (rowFrom (a := a) (elements (coords (a := a) γ).cell)),s) =
    some (r,u) at op
  rw [elements_coords,rowFrom_eq] at op
  cases op
  exact ⟨γ,s,draw,more⟩

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
