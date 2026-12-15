module
public import FormalProof4FHE.HasteBoots.WhirHonestSparseRecipe

@[expose] public section
/-! Locate the reciprocal request that actually succeeded. Each
rejected draw contributes its own receipt to the intervening prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRetryPosition
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (shared)
open WhirRowReplay (stride)
open WhirGamma (completed)
open WhirLookupWeights (Table)
open WhirLookupRetry (retry label Rows Values challenges)
open WhirForkExecution (Passed split sampled returned)
open WhirGateLoop (receipt)
noncomputable section

variable (pr : Digest) (fuel : ℕ) {w : World} {log : List Observation} {len : ℕ}
    {pre : Input} {attempts : ℕ}

theorem locate (t : Table len) {out : Input × K}
    (ok : Passed w log (retry pr fuel t attempts pre) out) :
    ∃ (i : Fin attempts) (xs : Input), pre <+: xs ∧
      xs.length = pre.length + i.val * stride pr (label false) ∧
      completed pr (label false) xs out.1 out.2 (shared w) log := by
  induction attempts generalizing pre with
  | zero =>
    have no : (none : Option (Input × K)) = some out := ok.1
    contradiction
  | succ n ih =>
    rw [retry] at ok
    obtain ⟨z,hz,rest⟩ := split ok
    have done := sampled pr fuel hz
    split at rest
    · rw [← returned rest]
      exact ⟨0,pre,List.prefix_refl _,by simp,done⟩
    · obtain ⟨i,xs,sub,sz,last⟩ := ih rest
      obtain ⟨le,sub0⟩ := receipt done
      exact ⟨i.succ,xs,sub0.trans sub,by rw [sz,le,Fin.val_succ,Nat.succ_mul]; omega,last⟩

def distance (i : ℕ) := stride pr (label true) + i * stride pr (label false)

def Pair (attempts : ℕ) (w : World) (log : List Observation) (y z : K) :=
  ∃ (i : Fin attempts) (a b xs post : Input),
    completed pr (label true) a b y (shared w) log ∧ a <+: xs ∧
    xs.length = a.length + distance pr i.val ∧
    completed pr (label false) xs post z (shared w) log

theorem recorded {n : ℕ} {rows : Fin n → Rows len} {out : Input × Values n}
    (ok : Passed w log (challenges pr fuel attempts n rows pre) out) (g : Fin n) :
    Pair pr attempts w log (out.2 g).1 (out.2 g).2 := by
  induction n generalizing pre with
  | zero => exact Fin.elim0 g
  | succ n ih =>
    rw [challenges] at ok
    obtain ⟨y,hy,rest⟩ := split ok
    obtain ⟨z,hz,rest⟩ := split rest
    obtain ⟨tail,ht,last⟩ := split rest
    rw [← returned last]
    cases g using Fin.cases with
    | zero =>
      obtain ⟨i,xs,sub,sz,done⟩ := locate pr fuel _ hz
      have first := sampled pr fuel hy
      obtain ⟨le,sub0⟩ := receipt first
      exact ⟨i,pre,y.1,xs,z.1,first,sub0.trans sub,by rw [sz,le,distance,Nat.add_assoc],done⟩
    | succ j => exact ih ht j

end
end FormalProof4FHE.HasteBoots.WhirHonestRetryPosition
