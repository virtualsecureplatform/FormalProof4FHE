module
public import FormalProof4FHE.HasteBoots.HayateJointQueryBank

@[expose] public section
/-! The public rotation and switching roots used by the verifier are outputs of the same two adaptive bank constructions. -/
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

namespace PublicRows
variable {H G : Hash} {b : ℕ} {pk : HayateStatementWords.Key}
open Honest (tree input)

def prepare (I : Access A Y) (a : Setup) (pk : HayateStatementWords.Key)
    (left right : Digest) :
    Reads A Y (((Fin 16 → Digest) × (Fin 13 → Digest)) × List Bytes) :=
  ((blindBank left pk).reader I a).bind fun x =>
    ((switchBank right pk).reader I a).bind fun y => .done ((x.1,y.1),x.2 ++ y.2)

def roots (a : Setup) (H : Hash) (pk : HayateStatementWords.Key) (left right : Digest) :=
  ((blindBank left pk).tags a H,(switchBank right pk).tags a H)

theorem prepare_ok (I : Access A Y) (w : A → Y) (a : Setup) (pk : HayateStatementWords.Key)
    (left right : Digest) :
    (prepare I a pk left right).result w =
      (roots a (I.hash w) pk left right,build a (I.hash w) pk left right) ∧
    (prepare I a pk left right).cost w ≤ 2113565 := by
  obtain ⟨one,l⟩ := (blindBank left pk).read I w a
  obtain ⟨two,r⟩ := (switchBank right pk).read I w a
  simp only [prepare,Reads.result_bind,Reads.cost_bind,Reads.result,Reads.cost,add_zero,one,two]
  refine ⟨rfl,?_⟩
  rw [← count_both a (I.hash w) pk left right,build,List.length_append]
  exact Nat.add_le_add l r

theorem prepare_again {left right : Digest} (same : EqualOn H (I.hash w) (build a H pk left right)) :
    (prepare I a pk left right).result w = (roots a H pk left right,build a H pk left right) := by
  obtain ⟨l,blind⟩ := (blindBank left pk).again (a := a) same.left
  obtain ⟨r,key⟩ := (switchBank right pk).again (a := a) same.right
  rw [(prepare_ok ..).1,roots,roots,build,build,blind,key,l,r]

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
