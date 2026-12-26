module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionScalar
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTraffic
open InputIndexedOracle (Input World bytes)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirHonestNativeReplies (bytesOf)
noncomputable section
open WhirNativeFractionMeter (Log start starts input absorbed rate blocks answers Allowed Valid Traffic)
open WhirNativeFractionReplay (Event Replay lengthStep)
open WhirNativeFractionBounds (scalarStride fixedBytes after finish finishReplay)
open WhirNativeFractionScalar (requests)
open WhirHonestLoop (Run parts done)
open WhirForkExecution (scalar)
open WhirLookupRetry (challenges retry label Values)
open WhirGoldFour (K)
variable {pr : Digest} {w : World} {a b : Input} {log : Log}

theorem replay {xs : List Event} (h : Replay pr 9 w a xs b log) :
    ∃ t, Traffic log xs.length t (fixedBytes a.length xs) := by
  induction h with
  | nil => exact ⟨0,WhirNativeFractionMeter.empty⟩
  | @next a mid post x es head tail run rest ih =>
    obtain ⟨n,l⟩ := requests run
    obtain ⟨m,r⟩ := ih
    have len := lengthStep (a := a) (x := x) run
    rw [scalarStride] at len
    have grow : mid.length = after a.length x := by unfold after; omega
    rw [List.length_append] at l
    rw [grow] at r
    rw [List.length_cons,Nat.add_comm es.length]
    exact ⟨n+m,WhirNativeFractionMeter.append l r⟩

theorem bounded (n : ℕ) (xs : List Event) :
    n ≤ finish n xs ∧ fixedBytes n xs ≤ xs.length * finish n xs := by
  induction xs generalizing n with
  | nil => simp [finish,fixedBytes]
  | cons x xs ih =>
    obtain ⟨lt,le⟩ := ih (after n x)
    rw [finish,fixedBytes,List.length_cons,Nat.add_mul,one_mul]
    unfold after at *
    omega

theorem grow {tag : Input} {v : K} (run : Run w (scalar pr 9 tag a) (b,v) log) :
    b.length = a.length + (1296 + 2*tag.length) := by
  have passed := WhirHonestLookupSampler.passed run
  have len := (WhirGateLoop.receipt (WhirForkExecution.sampled pr 9 passed)).1
  rw [scalarStride] at len
  exact len

theorem once {len : ℕ} {table : WhirLookupWeights.Table len} {v : K}
    (h : Run w (retry pr 9 table 1 a) (b,v) log) :
    Run w (scalar pr 9 (label false) a) (b,v) log := by
  rw [retry] at h
  obtain ⟨z,l,r,ok,ret,rfl⟩ := parts h
  split at ret
  · obtain ⟨rfl,rfl⟩ := done ret
    rwa [List.append_nil]
  · rw [retry] at ret
    have ne : (none : Option (Input × K)) = some (b,v) := congrArg Prod.fst ret
    contradiction

def fee : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, pos => (pos + 1263) + (pos + 1356 + 1269) + fee n (pos + 2724)

theorem tables {n len : ℕ} {rows : Fin n → WhirLookupRetry.Rows len} {v : Values n}
    (h : Run w (challenges pr 9 1 n rows a) (b,v) log) :
    b.length = a.length + n*2724 ∧ ∃ t, Traffic log (2*n) t (fee n a.length) := by
  induction n generalizing a b log with
  | zero =>
    rw [challenges] at h
    obtain ⟨eq,rfl⟩ := done h
    exact ⟨congrArg List.length (congrArg Prod.fst eq).symm,0,WhirNativeFractionMeter.empty⟩
  | succ n ih =>
    rw [challenges] at h
    obtain ⟨⟨p,y⟩,l,_,sy,next,rfl⟩ := parts h
    obtain ⟨⟨q,z⟩,m,_,tryZ,more,rfl⟩ := parts next
    obtain ⟨⟨r,u⟩,k,_,later,ret,rfl⟩ := parts more
    obtain ⟨eq,rfl⟩ := done ret
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have sz := once tryZ
    obtain ⟨i,hi⟩ := requests sy
    obtain ⟨j,hj⟩ := requests sz
    obtain ⟨len,t,tail⟩ := ih later
    have a1 := grow sy
    have a2 := grow sz
    have h1 : (label true).length = 30 := by decide +kernel
    have h2 : (label false).length = 36 := by decide +kernel
    rw [h1] at a1 hi
    rw [h2] at a2 hj
    dsimp only at a2 hj len tail
    have len1 : p.length = a.length + 1356 := by omega
    have len2 : q.length = a.length + 2724 := by omega
    rw [len1] at hj
    rw [len2] at tail
    let head := WhirNativeFractionMeter.append hi hj
    have both := WhirNativeFractionMeter.append head tail
    rw [List.append_nil,← List.append_assoc,show 2*(n+1) = 1+1+2*n by omega]
    dsimp only
    exact ⟨by omega,_,both⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTraffic
