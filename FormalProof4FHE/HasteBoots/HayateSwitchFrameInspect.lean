module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameTail

@[expose] public section
/-! Restore the typed current view from the live locals. A successful
opening must authenticate relative to the running root. It records the
actual keys, uses the proper width and builds claims from this round. -/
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

def carry (root : Digest) (v : View (P a j)) : Carry (Atom a) :=
  ⟨.digest root,tape,(points v.pts).cell,.rows (P a j).d v.rows,scalar v.value,
    .custom (.residual j v.residual)⟩

def fmt (a : Setup) (j : Fin 6) (i : ℕ) := format a j (decide (i = 0))

theorem root_auth (stage : b.stage i = stageAt a j) (here : b.round i = round x)
    (ok : Active (engine c) b 121
      ((carry root v).selected b i child pts (.index j ids)) h t) :
    ∃ keys, (fmt a j i).authenticate c.api x.opening root ids = some keys ∧
      Active (engine c) b 132 ((carry root v).selected b i child pts (.index j ids))
        (h.record keys) t := by
  obtain ⟨u,call,more⟩ := authenticate ok
  rw [here,stage] at call
  change (if stageKey (stageAt a j).cell = some j then
    some (auth c.api a j (Serialize.opening x) root ids (decide (i = 0)) h) else none) =
    some (.flag true,u) at call
  rw [ite_eq_left (key j),Option.some.injEq,auth,Serialize.opening_eq] at call
  cases eq : (format a j (decide (i = 0))).authenticate c.api x.opening root ids with
  | none => rw [eq] at call; cases call
  | some keys =>
    rw [eq] at call
    cases call
    exact ⟨keys,eq,more⟩

theorem get_values (here : b.round i = round x)
    (ok : Active (engine c) b 132
      ((carry root v).selected b i child pts (.index j ids)) h t) :
    x.symbols.val.length = (fmt a j i).width * (Wire.positions ids).length ∧
    Active (engine c) b 139
      ((172,.present (vector (requested (p := P a j) ids
        ((fmt a j i).observe x.opening ids v.rows))).cell)::
        (carry root v).selected b i child pts (.index j ids)) h t := by
  obtain ⟨z,u,call,more⟩ := read_symbols ok
  rw [here] at call
  change some (observed a j (Serialize.opening x) ids v.rows (decide (i = 0)),h) = some (z,u) at call
  rw [observed_eq,Option.some.injEq,Prod.mk.injEq] at call
  obtain ⟨rfl,rfl⟩ := call
  split at more
  · exact ⟨by assumption,more⟩
  exact False.elim (missing more)

theorem get_claims (len : x.answers.val.length = 2^(P a j).d * (P a j).t)
    (here : b.round i = round x) (ans : v.answers = x.response (P a j))
    (ok : Active (engine c) b 139 ((172,.present (vector (requested (p := P a j) ids y)).cell)::
      (carry root v).selected b i child pts (.index j ids)) h t) :
    Active (engine c) b 157
      ((185,(bundle v y ids).cell)::(carry root v).bound b i child pts) h t := by
  obtain ⟨z,u,call,more⟩ := claims ok
  rw [here] at call
  change (if (P a j).d < 64 then some (assemble a j (scalar v.value) (points v.pts).cell (fields x.answers.val).cell
    v.rows ids (vector (requested (p := P a j) ids y)).cell,h) else none) = some (z,u) at call
  rw [ite_eq_left (stage_depth a j),assemble_eq x v len ans,Option.some.injEq,Prod.mk.injEq] at call
  obtain ⟨rfl,rfl⟩ := call
  exact more

theorem inspect_layer (count : x.answers.val.length = 2^(P a j).d * (P a j).t)
    (stage : b.stage i = stageAt a j) (here : b.round i = round x)
    (ans : v.answers = x.response (P a j))
    (ok : Active (engine c) b 117 ((carry root v).bound b i child pts) h t) :
    ∃ ids y u,
      (∀ w : (P a j).Draws → ((P a j).Col → K) → Cursor → Outcome,
        sample c.api.hash c.feed h [request 4 (P a j).count]
        (channel liveRoots a j).ids.read (fun is s =>
          Rust.inspect c.api (fmt a j i) root x v.rows is s (w is)) = w ids y u) ∧
      Active (engine c) b 157 ((185,(bundle v y ids).cell)::
        (carry root v).bound b i child pts) u t := by
  obtain ⟨is,tp,s,call,run⟩ := parent_indices ok
  rw [stage] at call
  change indexDraw c j h = some (is,tp,s) at call
  unfold indexDraw at call
  obtain ⟨ids,rfl,rfl,draw⟩ := offer_eq c call
  have selected : Active (engine c) b 121
      ((carry root v).selected b i child pts (.index j ids)) s t := run
  obtain ⟨keys,authOk,atValues⟩ := root_auth stage here selected
  obtain ⟨len,atClaims⟩ := get_values here atValues
  refine ⟨ids,_,_,?_,get_claims count here ans atClaims⟩
  intro w
  rw [draw,Rust.inspect,authOk]
  exact ite_eq_left len

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
