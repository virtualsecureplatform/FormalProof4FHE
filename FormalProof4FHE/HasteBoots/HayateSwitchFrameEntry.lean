module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLaunch

@[expose] public section
/-! Initialize the typed loop state with the submitted target dot
product, explicit public weights and caller's root. Compose the first
two draws with the iterator theorem to derive vector acceptance. -/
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

def firstView (j : Fin 6) (arg : Rust.Public) (x : Rust.Round) (z : (P a j).Points)
    (γ : Fin (P a j).d → K) : View (P a j) :=
  ⟨z,x.response (P a j),γ,Rust.firstValue γ arg.targets,
    Residual.start Goldilocks (Rust.elems (P a j).k arg.weights)⟩

theorem seed_loop (arg : Rust.Public) (x : Rust.Round) (valid : Valid b)
    (stage : b.stage 0 = stageAt a c.top)
    (root : b.root = digest arg.root) (targets : b.targets = fields arg.targets)
    (ws : b.weights = fields arg.weights)
    (z : (P a c.top).Points) (γ : Fin (P a c.top).d → K)
    (ok : Active (engine c) b 83 [(69,tape),(74,(points (a := a) (j := c.top) z).cell),
      (85,.custom (.rows (P a c.top).d γ))] h t) :
    Active (engine c) b 99
      ((carry arg.root (firstView (a := a) c.top arg x z γ)).live b 0) h t := by
  have len : arg.targets.length = 2^(P a c.top).d := by
    have eq := valid.checked.1
    rw [stage,targets] at eq
    exact eq
  obtain ⟨v,s,op,more⟩ := first_dot ok
  rw [targets] at op
  change (dotExt (.custom (.rows _ γ)) (fields (a := a) arg.targets).cell).map (·,h) =
    some (v,s) at op
  rw [targets_run (j := c.top) _ _ len,Option.map_some] at op
  cases op
  obtain ⟨r,w,op,more⟩ := first_residual more
  rw [ws] at op
  change some (initResidual c.top (fields arg.weights).cell,h) = some (r,w) at op
  rw [initResidual,elements_fields] at op
  cases op
  have enter := first_loop more
  rw [root] at enter
  exact enter

variable {r : Route (P a c.top)} {enc : r.Format Goldilocks}
    {src : PublicCoin.Source Response r}

theorem verifyAt (track : Follows (args c rest arg pf) 0 c.top r enc src.steps)
    (coin : src.coin = c.coin) (head : src.head = c.head)
    (pre : Rust.preflight r arg pf) (good : Valid (args c rest arg pf))
    (ok : Active (engine c) (args c rest arg pf) 50 [] (initial c.api rest arg) t) :
    Rust.verifyAt c.api c.feed rest r src enc arg pf = .done t := by
  obtain ⟨x,xs,eq,_⟩ := Rust.first_round pre
  have body := whole (a := a) arg pf c.api rest
  rw [eq] at body
  obtain ⟨z,s,pointEq,atRows⟩ := sample_head good track.here body.here (header ok)
  obtain ⟨γ,u,rowEq,atSeed⟩ := sample_rows track.here atRows
  have starting := seed_loop arg x good track.here rfl rfl rfl z γ atSeed
  have done := loop (c := c) good track (last := pf.table.val) (t := t) body rfl starting
  rw [Rust.verifyAt,ite_eq_left pre,eq]
  change Rust.launch c.api c.feed rest r src enc arg pf x xs = _
  rw [Rust.launch,track.channel_eq,pointEq,head,coin]
  erw [rowEq]
  exact done

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
