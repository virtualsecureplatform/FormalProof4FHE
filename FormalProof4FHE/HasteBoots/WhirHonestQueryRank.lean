module
public import FormalProof4FHE.HasteBoots.WhirLiftFreeze

@[expose] public section
/-! Count distinct matching keys, including hash probes and partial reads.
The rank is fixed before seeing the first response at that key. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryRank
open InputIndexedOracle NativeTranscript
open WhirSharedMachine (seen history first exposed)
open WhirMerkleCache (keys mem_keys cut exists_cut prefix_seen)
open WhirStoppedCache (before)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
  (matchKey : Input → Prop) (q : ℕ)

def inputs (l : List Observation) := (keys l).toFinset.filter matchKey

def stop (n : ℕ) (_ : ℕ) (h : (S ⊕ A) × List Observation) :=
  (inputs matchKey h.2).card = n ∧ ∃ x, first step h = some x ∧ matchKey x

def exposedKeys (w : World) := inputs matchKey (history step q start w).2

theorem member (w : World) (x : Input) :
    x ∈ exposedKeys step start matchKey q w ↔ seen step x q start w = true ∧ matchKey x := by
  simp only [exposedKeys,inputs,Finset.mem_filter,List.mem_toFinset,mem_keys,seen]

private theorem absent (h : (S ⊕ A) × List Observation) (x : Input)
    (hit : first step h = some x) : h.2.any (exposed x) = false := by
  unfold first at hit
  split at hit <;> simp at hit
  all_goals
    obtain ⟨yes,rfl⟩ := hit
    simp_all

private theorem strict (w : World) {j : ℕ} (lt : j < q)
    (x : Input) (hit : first step (history step j start w) = some x) (ok : matchKey x) :
    (exposedKeys step start matchKey j w).card < (exposedKeys step start matchKey q w).card := by
  apply Finset.card_lt_card
  constructor
  · intro y hy
    obtain ⟨prior,m⟩ := (member step start matchKey j w y).mp hy
    exact (member step start matchKey q w y).mpr ⟨prefix_seen step start lt.le w y prior,m⟩
  · intro sub
    have now := WhirLiftFreeze.observed step start q w ⟨j,lt⟩ x hit
    have old := (member step start matchKey j w x).mp
      (sub ((member step start matchKey q w x).mpr ⟨now,ok⟩))
    exact Bool.false_ne_true ((absent step _ x hit).symm.trans old.1)

theorem locate (w : World) (x : Input) (matchX : matchKey x) (contact : seen step x q start w = true) :
    ∃ n < (exposedKeys step start matchKey q w).card,
      let j := cut step start (stop step matchKey n) q w
      j = before step start q x w ∧ first step (history step j start w) = some x := by
  obtain ⟨i,hi⟩ := WhirSharedMachine.first_observation step x q start w contact
  let watch := fun (_ : ℕ) h => first step h = some x
  obtain ⟨lt,hit⟩ := WhirCacheAgreement.cut_hit step start q watch w i hi
  let j := before step start q x w
  change first step (history step j start w) = some x at hit
  let n := (exposedKeys step start matchKey j w).card
  refine ⟨n,strict step start matchKey q w lt x hit matchX,?_⟩
  let test := stop step matchKey n
  have found : test j (history step j start w) := ⟨rfl,x,hit,matchX⟩
  have le : cut step start test q w ≤ j :=
    Nat.find_min' (exists_cut step start test q w) (.inr found)
  have eq : cut step start test q w = j := by
    apply le.antisymm
    by_contra! early
    obtain ⟨_,same,y,hy,ok⟩ := WhirCacheAgreement.cut_hit step start q test w ⟨j,lt⟩ found
    exact (strict step start matchKey j w early y hy ok).ne same
  exact ⟨eq,eq.symm ▸ hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryRank
