module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackLaunch

@[expose] public section
/-! Complete the converse at the caller's initial frame. Both
shapes use the real prepared header, and the entire loop uses the
same source of response coins. -/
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
variable {rest : SetupTail} {arg : Rust.Public} {pf : Rust.Proof} {x : Rust.Round}
variable {r : Route (P a c.top)} {enc : r.Format Goldilocks}
    {src : PublicCoin.Source Response r}

theorem through_entry (track : Follows (args c rest arg pf) 0 c.top r enc src.steps)
    (coin : src.coin = c.coin) (head : src.head = c.head)
    (pre : Rust.preflight r arg pf) (good : Valid (args c rest arg pf))
    (ok : Rust.verifyAt c.api c.feed rest r src enc arg pf = .done t) :
    accepts (engine c).vm 0 ((args c rest arg pf).init (initial c.api rest arg)) t := by
  obtain ⟨x,xs,eq,_⟩ := Rust.first_round pre
  have body := whole (a := a) arg pf c.api rest
  rw [eq] at body
  rw [Rust.verifyAt,ite_eq_left pre,eq] at ok
  change Rust.launch c.api c.feed rest r src enc arg pf x xs = .done t at ok
  rw [Rust.launch,track.channel_eq,head,coin] at ok
  have actual : (args c rest arg pf).root = digest arg.root := rfl
  apply Back.start (valid_rows _ _ _) good.checked
  apply Back.root_slot actual
  refine Back.start_call actual (x := tape) (u := Rust.beginAt c.api rest arg)
    (start_eq c.api rest arg pf) ?_
  refine through_head good track.here body.here ok ?_
  intro z s atRows
  refine through_rows track.here atRows ?_
  intro γ u atSeed
  refine through_seed arg x good track.here rfl rfl rfl z γ ?_
  exact through_loop good track (last := pf.table.val) (t := t) (c := c) body rfl atSeed

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
