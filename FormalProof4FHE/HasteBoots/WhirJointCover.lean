module
public import FormalProof4FHE.HasteBoots.WhirDemandConflict

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirJointCover
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirDemandConflict (Agrees discarded retained loss)
open scoped Classical
noncomputable section

open WhirStageReader (Spec Package Message stages)
open WhirMainStages (Machine bits)
open WhirAuxFork (Parent)
open WhirLookupRegistration (Setup Prelude)
open WhirRepresentative (step)
open WhirPacketMass (logs weight)
open WhirExactReader (tested)
open WhirCausalVerifier (program)
open ObservationReplay

variable {k pl rl : ℕ} (pow18 : Bool) (pr : Digest) (q fuel : ℕ)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    (x : Machine k q)
variable {br ks : Setup} {n m pk rr : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (packets : Parent → Package l z br ks n m k) (y : Machine k q) (lc rc : Digest)

def Feasible (bad : Finset (List Observation)) :=
  Agrees lc pow18 pr q fuel prog x (fun p => WhirStageReader.resize l (packets p).leftWidth)
    (fun p => (packets p).left.payload) bad ∧
  Agrees rc pow18 pr q fuel prog y (fun p => WhirStageReader.resize z (packets p).rightWidth)
    (fun p => (packets p).right.payload) bad

def candidates :=
  (logs (step k) prog q).powerset.filter (Feasible pow18 pr q fuel prog x l z packets y lc rc)

theorem greedy :
    discarded pow18 pr q fuel prog x l z packets y lc rc ∈
      candidates pow18 pr q fuel prog x l z packets y lc rc := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_,?_⟩
  · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · apply retained
    exact Finset.subset_union_left
  · apply retained
    exact Finset.subset_union_right

def cost (bad : Finset (List Observation)) := ∑ a ∈ bad, weight a

/-- Minimize the weight of one common exception set for all six readers. -/
def best :=
  (Finset.exists_min_image (candidates pow18 pr q fuel prog x l z packets y lc rc)
    cost ⟨_,greedy pow18 pr q fuel prog x l z packets y lc rc⟩).choose

theorem optimal :
    let chosen := best pow18 pr q fuel prog x l z packets y lc rc
    Feasible pow18 pr q fuel prog x l z packets y lc rc chosen ∧
    ∀ bad ∈ candidates pow18 pr q fuel prog x l z packets y lc rc, cost chosen ≤ cost bad := by
  have h := (Finset.exists_min_image (candidates pow18 pr q fuel prog x l z packets y lc rc)
    cost ⟨_,greedy pow18 pr q fuel prog x l z packets y lc rc⟩).choose_spec
  exact ⟨(Finset.mem_filter.mp h.1).2,h.2⟩

theorem comparison :
    cost (best pow18 pr q fuel prog x l z packets y lc rc) ≤
      cost (discarded pow18 pr q fuel prog x l z packets y lc rc) :=
  (optimal pow18 pr q fuel prog x l z packets y lc rc).2 _ (greedy _ _ _ _ _ _ _ _ _ _ _ _)

theorem estimate :
    ∃ maps, tested l z pow18 pr q fuel packets x y lc rc prog maps ≤
      cost (best pow18 pr q fuel prog x l z packets y lc rc) := by
  obtain ⟨left,right⟩ := (optimal pow18 pr q fuel prog x l z packets y lc rc).1
  exact loss _ _ _ _ _ _ _ _ _ _ _ _ _ left right

open WhirReaderBudget (Budget enough allowance)

theorem budget (ctx : Digest) {index : ℕ} [NeZero k] (attempts : ℕ) (mode : Prelude br ks index k)
    (hq : q ≤ 2^46)
    (small : let start := program pow18 pr q fuel attempts mode (stages l z packets) ctx
             cost (best pow18 pr q fuel start x l z packets y lc rc) ≤ allowance) :
    Budget l z pow18 pr q fuel attempts mode packets ctx x y lc rc (1 / 2^81) (1 / 2^80) := by
  apply enough _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq
  obtain ⟨maps,h⟩ := estimate pow18 pr q fuel
    (program pow18 pr q fuel attempts mode (stages l z packets) ctx) x l z packets y lc rc
  exact ⟨maps,h.trans small⟩

end
end FormalProof4FHE.HasteBoots.WhirJointCover
