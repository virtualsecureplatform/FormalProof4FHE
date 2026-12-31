module
public import FormalProof4FHE.HasteBoots.HayateJointQuerySlots

@[expose] public section
/-! An executable decision tree for dimension checking, directory resolution, both vector schedules and their complete authentication logs. -/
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

def checkTree (I : Access A Y) (rest : SetupTail) (a : Setup) (role : Bool)
    (cap : ℕ) (fit : cap < 2^64) (d : Pending t b) (pf : Proof) :
    Reads A Y (List Bytes × Outcome) :=
  if h : Dimensions d pf cap then
    (Directory.reader (tables d pf) h.valid fit I).bind fun v =>
      if v.2 then
        (reader I rest a role h.claim pf.authentication).bind fun out => .done (v.1,out)
      else .done (v.1,.reject)
  else .done ([],.reject)

theorem checkTree_eq (I : Access A Y) (w : A → Y) (rest : SetupTail) (a : Setup) (role : Bool)
    (cap : ℕ) (fit : cap < 2^64) (d : Pending t b) (pf : Proof) :
    ((checkTree I rest a role cap fit d pf).result w).2 =
      check (I.api w) (I.coins w) rest a role cap fit d pf := by
  unfold checkTree check
  split
  · rename_i h
    rw [Reads.result_bind,(Directory.reader_spec _ _ _ I w).1]
    simp only [decide_eq_true_eq,show (I.api w).hash = I.hash w from rfl]
    split
    · rw [Reads.result_bind,(reader_spec ..).1,Reads.result]
    rfl
  rfl

theorem checkTree_pass (h : Dimensions d pf cap)
    (pass : check (I.api w) (I.coins w) rest a role cap fit d pf = .done s) :
    let ks := Directory.queries (tables d pf) h.valid fit (I.hash w)
    let read := checkTree I rest a role cap fit d pf
    read.result w = (ks,.done s) ∧ read.cost w ≤ ks.length + s.total := by
  obtain ⟨_,resolved,run⟩ := check_iff.mp pass
  obtain ⟨eq,cost⟩ := Directory.reader_spec (tables d pf) h.valid fit I w
  obtain ⟨out,usage⟩ := reader_spec I w rest a role h.claim pf.authentication
  have yes : Directory.resolve (tables d pf) h.valid fit (I.hash w) := resolved
  simp only [checkTree,dite_eq_left h,Reads.result_bind,Reads.cost_bind,eq,decide_eq_true yes,
    ite_true,Reads.result,Reads.cost,add_zero,out,run,true_and]
  exact Nat.add_le_add cost (usage s run)

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
