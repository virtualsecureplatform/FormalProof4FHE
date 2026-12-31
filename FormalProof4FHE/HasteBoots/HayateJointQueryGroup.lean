module
public import FormalProof4FHE.HasteBoots.HayateJointQueryAll

@[expose] public section
/-! Sparse access for one physical group, with exactly the checked symbol count and column width. -/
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

def fetch (v : Layout n) (I : Access A Y) (op : v.Openings) (ids : Fin m → Col i)
    (g : Fin v.groups) : Reads A Y (Option (List Bytes)) :=
  let js := Wire.positions ids
  if v.width g * js.length = (op g).symbols.length then
    I.leaves (unpack (v.width g) js (op g).symbols)
      (v.root g) (stage i).N.log2 js (op g).siblings
  else .done none

theorem fetch_eq (w : A → Y) (g : Fin v.groups) :
    (v.fetch I op ids g).result w = v.inspect (I.api w) op ids g := by
  simp only [fetch,inspect,Backend.authenticate]
  split
  · exact I.leaves_eq ..
  rfl

theorem fetch_cost (pass : v.inspect (I.api w) op ids g = some keys) :
    (v.fetch I op ids g).cost w ≤ keys.length := by
  simp only [fetch,inspect,Backend.authenticate] at *
  split at pass
  · rw [ite_eq_left (by assumption)]
    exact I.leaves_cost pass
  contradiction

theorem inspect_again (ok : v.inspect api op ids g = some keys)
    (same : EqualOn api.hash alt.hash keys) :
    v.inspect alt op ids g = some keys := by
  unfold inspect Backend.authenticate at ok ⊢
  split at ok
  · rw [ite_eq_left (by assumption)]
    exact leaves_again ok same
  contradiction

end Layout

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
