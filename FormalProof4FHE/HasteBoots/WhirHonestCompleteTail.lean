module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteRound

@[expose] public section
/-! Bound the entire WHIR continuation using its actual opening depths and query counts. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteTail
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteRound (price round series last)
open WhirHonestCompleteOpen (first later keys)
open WhirHonestStageRisk (seqCost)
open NativeBabyBearLookupLogBudget (Entries)
open WhirGoldFour (K)
open WhirSharedMachine (shared)
open WhirHonestLoop (Run parts done)
open WhirForkPath (Public)
open WhirForkVerifier (Wire Output verify)
open WhirAuxFork (Parent)
open NativeRootMessage (Digest)
open WhirHonestAdaptivePlan (cost)
open WhirHonestCompleteReplay (tail)
noncomputable section

def budget (fuel : ℕ) :=
  price fuel 2 106 80 + (price fuel 3 78 14 + (price fuel 3 47 13 +
    (1*(fuel+3) + ((5+14*34) + 0))))

theorem formula (fuel : ℕ) : budget fuel = 15*(fuel+3) + 10679 := by
  unfold budget price
  ring

variable (w : World)

theorem continuation {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (fuel : ℕ) (inst : WhirSharedPath.Instance) (data : WhirBatchBridge.Data) (beta eta : K)
    (pre : Input) (p : WhirProofLoop.Proof) (t : WhirGroupSlots.Table)
    (ht : t.keys.length ≤ 4) :
    Entries (WhirContinuation.program aux fuel inst data beta eta pre p t)
      (shared w) (budget fuel) := by
  unfold WhirContinuation.program budget
  apply seqCost _ (round w _ _ _ _ _ _ _ 80 (fun js => first _ _ js _ _ t ht _))
  intro
  apply seqCost _ (round w _ _ _ _ _ _ _ 14 (fun js => later _ _ _ js _ 13 _))
  intro
  apply seqCost _ (round w _ _ _ _ _ _ _ 13 (fun js => later _ _ _ js _ 12 _))
  intro
  apply seqCost _ (series _ _ _ _ _ _ _ _ _)
  intro
  exact seqCost _ (last w _ _ _ _ _ _ _ _ _) fun _ => Entries.pure _ _ _

variable {n m k : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)
    (a : Parent) (p : Wire k) (fuel : ℕ) (o : Output k) (log : List Observation)

theorem size (h : Run w (verify pr pub a p fuel) o log) : o.table.keys.length ≤ 4 := by
  unfold verify at h
  iterate 5
    obtain ⟨_,_,_,_,h,_⟩ := parts h
  obtain ⟨tab,_,_,prep,h,_⟩ := parts h
  obtain ⟨_,_,_,_,ret,_⟩ := parts h
  rw [← (done ret).1]
  exact keys _ _ ((WhirHonestPrepare.prepared w p.groups (WhirForkCache.commits pub.ctx a)
    p.proof.firstPath.paths.length tab).mp (congrArg Prod.fst prep)).1

theorem limit (pow18 : Bool) (h : Run w (verify pr pub a p fuel) o log) :
    cost (tail pow18 pr pub fuel a p o) w ≤ budget fuel :=
  continuation _ _ _ _ _ _ _ _ _ _ (size w pr pub a p fuel o log h)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteTail
