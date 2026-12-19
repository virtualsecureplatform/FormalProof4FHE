module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerOffset
import all Init.Data.String.Defs
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTraffic
public import FormalProof4FHE.HasteBoots.WhirHonestGate

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGateTraffic

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirNativeFractionMeter (Log Traffic)
open WhirNativeFractionScalar (requests)
open WhirNativeFractionTraffic (grow)
open WhirHonestLoop (Run Frames parts done draw rest)
open WhirForkExecution (scalar Series)
open WhirGateWire (yFrame endFrame sizes)
open WhirGateLoop (Batch)
open WhirGateTransfer (rTag zTag)
open WhirGateReplay (rhoTag)
open WhirHonestGate (generate empty frames initial)
noncomputable section

variable {pr : Digest} {w : World} {a b : Input} {log : Log}

/-- Bytes absorbed in a fixed-size sequence of draws, excluding the
eight bytes per word included in the separate receipt stream. -/
def fee (frame tag : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, p => p + frame + tag + 1233 +
      fee frame tag n (p + frame + (1296 + 2*tag))

theorem vector {n m : ℕ} {f : Frames n} {tag : Input} {r : Series n}
    (size : ∀ x i, (f x i).extra.length = m)
    (run : Run w (draw pr 9 tag n f a) r log) :
    r.post.length = a.length + n * (m + (1296 + 2*tag.length)) ∧
    ∃ t, Traffic log n t (fee m tag.length n a.length) := by
  induction n generalizing a log with
  | zero =>
    rw [draw] at run
    obtain ⟨rfl,rfl⟩ := done run
    rw [Nat.zero_mul,Nat.add_zero]
    exact ⟨rfl,0,WhirNativeFractionMeter.empty⟩
  | succ n ih =>
    rw [draw] at run
    obtain ⟨⟨u,x⟩,l,_,first,next,rfl⟩ := parts run
    obtain ⟨v,k,_,tail,ret,rfl⟩ := parts next
    obtain ⟨rfl,rfl⟩ := done ret
    have len := grow first
    obtain ⟨t,pay⟩ := requests first
    rw [List.length_append,size] at len pay
    obtain ⟨post,tr,bill⟩ := ih (fun _ _ => size _ _) tail
    rw [len] at post bill
    rw [List.append_nil,fee,Nat.add_mul,one_mul]
    constructor
    · dsimp only
      omega
    · rw [Nat.add_comm n]
      exact ⟨_,WhirNativeFractionMeter.append pay bill⟩

theorem gate {n m : ℕ} {c : WhirGateLayout.Circuit n m 11} {u : WhirOtp.Memory}
    {lin : K} {res : Input × Batch 11}
    (start : a.length = 3183) (run : Run w (generate pr 9 c u lin a) res log) :
    res.1.length = 36269 ∧ ∃ t, Traffic log 23 t 456256 := by
  rw [generate] at run
  obtain ⟨r,l,_,first,more,rfl⟩ := parts run
  obtain ⟨⟨s,h⟩,k,_,scale,last,rfl⟩ := parts more
  unfold WhirForkExecution.guard at last
  split at last
  · obtain ⟨z,o,_,rounds,ret,rfl⟩ := parts last
    obtain ⟨rfl,rfl⟩ := done ret
    let y := initial c u lin
    let p := WhirHonestBatch.batch c u lin r.xs h z.xs
    have initialSize : (yFrame y).length = 74 := (sizes 0 (by decide) y p.sent).1
    have endSize : (endFrame p.sent).length = 176 := (sizes 0 (by decide) y p.sent).2.2
    have fixed : ∀ x i, ((frames c u lin r.xs h x) i).extra.length = 176 :=
      fun x i => (sizes i.val (by omega) y
        ((WhirHonestBatch.batch c u lin r.xs h x).polys i)).2.1
    obtain ⟨rl,t1,b1⟩ := vector (m := 0) (fun _ _ => rfl) first
    obtain ⟨t2,b2⟩ := requests scale
    have sl := grow scale
    obtain ⟨zl,t3,b3⟩ := vector fixed rounds
    rw [List.length_append,start,initialSize,show rTag.length = 27 by decide +kernel] at rl b1
    have len1 : r.post.length = 18107 := rl
    rw [len1,show rhoTag.length = 29 by decide +kernel] at sl b2
    have len2 : s.length = 19461 := sl
    rw [len2,show zTag.length = 20 by decide +kernel] at zl b3
    have len3 : z.post.length = 36093 := zl
    rw [List.append_nil]
    constructor
    · change (z.post ++ endFrame p.sent).length = 36269
      rw [List.length_append,len3,endSize]
    · exact ⟨_,WhirNativeFractionMeter.append b1 (WhirNativeFractionMeter.append b2 b3)⟩
  · change (none,[]) = (some res,_) at last
    simp at last

theorem root {v : K} (start : a.length = 36269)
    (run : Run w (scalar pr 9 WhirAuxBatch.foldTag a) (b,v) log) :
    b.length = 37623 ∧ ∃ t, Traffic log 1 t 37531 := by
  obtain ⟨t,bill⟩ := requests run
  have len := grow run
  rw [start,show WhirAuxBatch.foldTag.length = 29 by decide +kernel] at len bill
  exact ⟨len,t,bill⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGateTraffic
