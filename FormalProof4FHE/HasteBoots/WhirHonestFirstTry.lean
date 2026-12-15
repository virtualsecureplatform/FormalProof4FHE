module
public import FormalProof4FHE.HasteBoots.WhirHonestProgress
public import FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates

@[expose] public section
/-! Only the first reciprocal candidate is needed for a sufficient
success bound. The empty row covers a zero reciprocal challenge. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFirstTry
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirHonestPaddingCandidates (Pool test targets)
open WhirLookupWeights (accepts row)
open WhirLookupRetry (Rows attach challenges retry label)
open WhirForkExecution (Passed scalar sampled)
open WhirHonestProgress (Productive Enough request ret)
open WhirHonestRetryPosition (Pair distance)
open scoped Classical
noncomputable section

variable {len : ℕ} (pool : Pool)

def Includes {n : ℕ} (rs : Fin n → Rows len) :=
  ∀ g i, (rs g).data i ∈ pool

def Clear (pr : Digest) (w : World) (log : List Observation) :=
  ∀ y z, Pair pr 1 w log y z → ¬ test pool y z

theorem accepted (r : Rows len) (zero : [] ∈ pool) (inc : ∀ i, r.data i ∈ pool)
    (y z : K) (safe : ¬ test pool y z) : accepts (attach r y) z = true := by
  unfold accepts
  apply decide_eq_true
  constructor
  · intro eq
    exact safe (Finset.mem_image.mpr ⟨[],zero,by simp [row,eq]⟩)
  · intro i eq
    exact safe (Finset.mem_image.mpr ⟨r.data i,inc i,(eq_neg_of_add_eq_zero_left eq).symm⟩)

variable {w : World} {log : List Observation} {pr : Digest} {fuel attempts : ℕ}
    (positive : 0 < fuel) (enough : Enough pr fuel w log)
    (tries : 0 < attempts) (zero : [] ∈ pool) (clear : Clear pool pr w log)

include positive enough tries zero clear

theorem first (r : Rows len) (inc : ∀ i, r.data i ∈ pool) {pre : Input} {y : Input × K}
    (hy : Passed w log (scalar pr fuel (label true) pre) y) :
    Productive w log (retry pr fuel (attach r y.2) attempts y.1) := by
  cases attempts with
  | zero => contradiction
  | succ n =>
    rw [retry]
    apply WhirHonestProgress.seq (request positive enough _ _)
    intro z hz
    obtain ⟨sz,sub⟩ := WhirGateLoop.receipt (sampled pr fuel hy)
    have pair : Pair pr 1 w log y.2 z.2 :=
      ⟨0,pre,y.1,y.1,z.1,sampled pr fuel hy,sub,by simpa [distance] using sz,
        sampled pr fuel hz⟩
    rw [ite_eq_left (accepted pool r zero inc _ _ (clear _ _ pair))]
    exact ret _

theorem allRows (n : ℕ) (rs : Fin n → Rows len) (inc : Includes pool rs) (pre : Input) :
    Productive w log (challenges pr fuel attempts n rs pre) := by
  induction n generalizing pre with
  | zero => exact ret _
  | succ n ih =>
    rw [challenges]
    apply WhirHonestProgress.seq (request positive enough _ _)
    intro y hy
    apply WhirHonestProgress.seq (first pool positive enough tries zero clear _ (inc 0) hy)
    intro z _
    apply WhirHonestProgress.seq (ih (Fin.tail rs) (fun g => inc g.succ) z.1)
    exact fun _ _ => ret _

end
end FormalProof4FHE.HasteBoots.WhirHonestFirstTry
