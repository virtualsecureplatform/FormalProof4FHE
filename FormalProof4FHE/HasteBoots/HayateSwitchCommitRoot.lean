module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitBase
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitFinish

@[expose] public section
/-! The root field of Oracle::base agrees with the committed original
table for every supported setup stage. The intermediate theorem also
retains every encoded row and every tree level. No code-distance
hypothesis or honest choice of message representatives is needed. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Rows
open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire.Replay
open WhirMultiProof (Raw baseValue)

open NativeFieldRepresentation

theorem canonical (x : Goldilocks) : goldCanonical (gold x) = (gold x).val := by
  rw [goldCanonical,ite_eq_right (Nat.not_le_of_lt (show (gold x).val < goldilocksModulus
    from ZMod.val_lt x))]

theorem valid (a : Setup) (i : Fin 6) (msg : List Raw) :
    Leaf.Valid (stage i).N (Honest.columns a i (Rust.source i msg)) := by
  obtain ⟨_,hi,dvd,bound⟩ := fit i
  refine ⟨Nat.pow_pos (by decide),bound,dvd,?_,?_⟩
  · exact (Honest.size i).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · intro j _ r
    exact canonical _

def perform (p : Shake.Primitive) (t : Node.Tagged) := base (Oracle.execute p t)

theorem perform_eq (p : Shake.Primitive) {t : Node.Tagged} (ok : Node.Correct t p.hash)
    (a : Setup) (i : Fin 6) (msg : List Raw) (h : msg.length = width i * (stage i).K) :
    ∃ g, perform p t a i msg =
        some (.pair (Oracle.tree (stage i).N.log2
          (Honest.commit p.hash a i (Rust.source i msg)) g)
          (Leaf.inputs (stage i).N (Honest.columns a i (Rust.source i msg)))) ∧
      Layout.Holds p.hash (Honest.columns a i (Rust.source i msg)) (stage i).N.log2 0 g := by
  let c := Honest.columns a i (Rust.source i msg)
  have good := valid a i msg
  have align := Honest.size i
  rw [align] at good
  obtain ⟨g,hg,all⟩ := Oracle.execute_eq p ok (fit i).2.1 good
  refine ⟨g,?_,all⟩
  rw [perform,base_eq _ _ _ _ h]
  change Oracle.execute p t (Leaf.inputs (stage i).N c) =
    some (.pair (Oracle.tree _ _ g) (Leaf.inputs (stage i).N c))
  rw [← align] at hg
  exact hg

def rootField (p : Shake.Primitive) (t : Node.Tagged) (a : Setup) (i : Fin 6)
    (msg : List Raw) : Option Digest := do
  let oracle ← perform p t a i msg
  Node.asDigest ((oracle.field 0).field 1)

theorem root_eq (p : Shake.Primitive) {t : Node.Tagged} (ok : Node.Correct t p.hash)
    (a : Setup) (i : Fin 6) (msg : List Raw) (h : msg.length = width i * (stage i).K) :
    rootField p t a i msg = some (Honest.commit p.hash a i (Rust.source i msg)) := by
  obtain ⟨_,hg,_⟩ := perform_eq p ok a i msg h
  rw [rootField,hg]
  rfl

theorem root_iff (p : Shake.Primitive) {t : Node.Tagged} (ok : Node.Correct t p.hash)
    (a : Setup) (i : Fin 6) (msg : List Raw) (d : Digest) :
    rootField p t a i msg = some d ↔
      msg.length = width i * (stage i).K ∧ d = Honest.commit p.hash a i (Rust.source i msg) := by
  by_cases h : msg.length = width i * (stage i).K
  · rw [root_eq p ok a i msg h,Option.some.injEq,and_iff_right h,eq_comm]
  · simp [rootField,perform,mismatch _ a i msg h,h]

end Rows

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
