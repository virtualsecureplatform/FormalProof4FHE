module
public import FormalProof4FHE.HasteBoots.HayateJointQueryCheck

@[expose] public section
/-! The byte reader returns the same outcome even on parse failure. On acceptance the logged inputs suffice for an exact replay. -/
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

namespace Vectors
variable {b : Fin 1024} {t cap : ℕ} {role : Bool} {fit : cap < 2^64} {d : Pending t b} {pf : Proof}

theorem checkTree_again (h : Dimensions d pf cap)
    (pass : check api (I.coins w) rest a role cap fit d pf = .done s)
    (dir : EqualOn api.hash (I.hash w) (Directory.queries (tables d pf) h.valid fit api.hash))
    (same : EqualOn api.hash (I.hash w) s.queries) :
    let ks := Directory.queries (tables d pf) h.valid fit api.hash
    let read := checkTree I rest a role cap fit d pf
    read.result w = (ks,.done s) ∧ read.cost w ≤ ks.length + s.total := by
  obtain ⟨_,resolved,run⟩ := check_iff.mp pass
  obtain ⟨eq,also⟩ := Directory.again _ h.valid fit dir
  have second : check (I.api w) (I.coins w) rest a role cap fit d pf = .done s :=
    check_iff.mpr ⟨h,also.mpr resolved,rerun run same⟩
  have got := checkTree_pass h second
  rw [eq] at got
  exact got

def readBytes (I : Access A Y) (rest : SetupTail) (a : Setup) (role : Bool)
    (cap : ℕ) (fit : cap < 2^64) (d : Pending t b) (bs : Bytes) :
    Reads A Y (List Bytes × Outcome) :=
  ((parse bs).map (checkTree I rest a role cap fit d)).getD (.done ([],.reject))

theorem readBytes_eq (I : Access A Y) (w : A → Y) (rest : SetupTail) (a : Setup) (role : Bool)
    (cap : ℕ) (fit : cap < 2^64) (d : Pending t b) (bs : Bytes) :
    ((readBytes I rest a role cap fit d bs).result w).2 =
      encoded (I.api w) (I.coins w) rest a role cap fit d bs := by
  unfold readBytes encoded
  cases parse bs
  · rfl
  exact checkTree_eq ..

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
