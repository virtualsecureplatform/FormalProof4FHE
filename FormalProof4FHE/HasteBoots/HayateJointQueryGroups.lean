module
public import FormalProof4FHE.HasteBoots.HayateJointQueryGroup

@[expose] public section
/-! Recover the ordered group log and show that replacing the oracle outside the log preserves every successful authentication. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
open HayateWide (Reads)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api alt : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes} {A Y : Type} {w : A → Y} {I : Access A Y}

namespace Layout
variable {v : Layout n} {op : v.Openings} {ids : Fin m → Col i} {g : Fin v.groups}

def grouped (v : Layout n) (I : Access A Y) (op : v.Openings) (ids : Fin m → Col i) :
    Reads A Y (Option (List Bytes)) :=
  (Query.all (v.fetch I op ids)).bind fun traces =>
    .done (if ∀ g, (traces g).isSome then
      some (List.ofFn (fun g => (traces g).getD [])).flatten else none)

theorem grouped_eq (w : A → Y) :
    (v.grouped I op ids).result w = v.authenticate (I.api w) op ids := by
  simp only [grouped,Reads.result_bind,Query.all_result,fetch_eq,Reads.result,authenticate]

theorem grouped_cost (pass : v.authenticate (I.api w) op ids = some keys) :
    (v.grouped I op ids).cost w ≤ keys.length := by
  rw [grouped,Reads.cost_bind,Reads.cost,add_zero]
  unfold authenticate at pass
  dsimp only at pass
  split at pass
  · rename_i ok
    rw [←Option.some.inj pass]
    apply Query.flat_cost
    intro g
    obtain ⟨ks,eq⟩ := Option.isSome_iff_exists.mp (ok g)
    rw [eq]
    exact fetch_cost eq
  contradiction

theorem grouped_again (ok : v.authenticate api op ids = some keys)
    (same : EqualOn api.hash alt.hash keys) : v.authenticate alt op ids = some keys := by
  have eq : v.inspect alt op ids = v.inspect api op ids := by
    funext g
    obtain ⟨ks,first,mem⟩ := recorded ok g
    rw [first]
    exact inspect_again first (fun x hx => same x (mem x hx))
  unfold authenticate
  rw [eq]
  exact ok

end Layout

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
