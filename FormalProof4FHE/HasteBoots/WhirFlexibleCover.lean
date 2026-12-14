module
public import FormalProof4FHE.HasteBoots.WhirJointCover
public import FormalProof4FHE.HasteBoots.WhirReaderBudget

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFlexibleCover
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMainDemand (Covered Demand)
open scoped Classical
noncomputable section

open WhirDemandConflict (Case active saved)
open WhirBlockReader (Consistent criterion)
open WhirMainDemand (Valid characterize)
variable (ctx : Digest)

open WhirStageReader (Spec Package Message stages)
open WhirMainStages (Machine bits)
open WhirAuxFork (Parent)
open WhirLookupRegistration (Setup Prelude)
open WhirSharedMachine (history)
open WhirForkVerifier (Output)
open WhirRepresentative (step)
open WhirPreludeCases (tape)
open WhirPacketMass (logs)
open WhirChosenAudit (fails)
open WhirCausalVerifier (program)
open ObservationReplay

variable {k pl rl : ℕ} (pow18 : Bool) (pr : Digest) (q fuel : ℕ)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))
    (x : Machine k q) {width : Parent → ℕ} (s : (p : Parent) → Spec (width p) rl) (msg : (p : Parent) → Message (s p))
    (bad : Finset (List Observation))

def Possible :=
  let live := active ctx pow18 pr q fuel prog x s msg bad
  ∃ d : Case → Demand, (∀ i, live i →
    Valid (step k) prog (tape i.1) ctx fuel pr (bits pow18) x (s i.2) (msg i.2) (d i)) ∧
    Consistent ctx live (saved q prog) d

theorem possible_iff :
    Possible ctx pow18 pr q fuel prog x s msg bad ↔
    ∃ maps, ∀ i, active ctx pow18 pr q fuel prog x s msg bad i →
      WhirMainObserved.Execution (step k) prog (tape i.1) ctx fuel pr (bits pow18) x (s i.2) (msg i.2) maps := by
  constructor
  · rintro ⟨d,h,ok⟩
    obtain ⟨maps,hm⟩ := WhirBlockReader.plan _ _ _ _ ok
    exact ⟨maps,fun i hi => (h i hi).2 maps (hm i hi)⟩
  · rintro ⟨maps,works⟩
    let live := active ctx pow18 pr q fuel prog x s msg bad
    have each : ∀ i, ∃ d, live i →
        Valid (step k) prog (tape i.1) ctx fuel pr (bits pow18) x (s i.2) (msg i.2) d ∧
          Covered ctx (saved q prog i) maps d := by
      intro i
      by_cases hi : live i
      · obtain ⟨d,h⟩ := (characterize _ _ _ _ _ _ _ _ _ _ _).mp (works i hi)
        exact ⟨d,fun _ => h⟩
      · exact ⟨⟨⟨[],0,[]⟩,⟨[],0,[]⟩,⟨[],0,[]⟩⟩,fun h => (hi h).elim⟩
    choose d hd using each
    exact ⟨d,fun i hi => (hd i hi).1,
      (criterion _ _ _ _ (fun i hi => (hd i hi).1.1)).mpr ⟨maps,fun i hi => (hd i hi).2⟩⟩
variable {br ks : Setup} {n m pk rr : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (packets : Parent → Package l z br ks n m k) (y : Machine k q) (lc rc : Digest)

def Feasible (bad : Finset (List Observation)) :=
  Possible lc pow18 pr q fuel prog x (fun p => WhirStageReader.resize l (packets p).leftWidth)
    (fun p => (packets p).left.payload) bad ∧
  Possible rc pow18 pr q fuel prog y (fun p => WhirStageReader.resize z (packets p).rightWidth)
    (fun p => (packets p).right.payload) bad

open WhirJointCover (cost)
open MeasureTheory
open WhirReaderChoice (Plan risk)

def missed (maps : Plan) :=
  (logs (step k) prog q).filter fun a =>
    tape a ∈ fails l z pow18 pr q fuel packets x y lc rc prog maps

theorem feasible_iff :
    Feasible pow18 pr q fuel prog x l z packets y lc rc bad ↔
    ∃ maps, missed pow18 pr q fuel prog x l z packets y lc rc maps ⊆ bad := by
  unfold Feasible
  rw [possible_iff,possible_iff]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨(a,b),?_⟩
    intro t ht
    obtain ⟨mem,parent,p,o,hit,miss⟩ := Finset.mem_filter.mp ht
    by_contra good
    rcases miss with ⟨raw,no⟩ | ⟨raw,no⟩
    · exact no (ha (t,parent) ⟨mem,good,⟨p,o,hit⟩,raw⟩)
    · exact no (hb (t,parent) ⟨mem,good,⟨p,o,hit⟩,raw⟩)
  · rintro ⟨maps,h⟩
    refine ⟨⟨maps.1,?_⟩,⟨maps.2,?_⟩⟩
    · rintro ⟨t,parent⟩ ⟨mem,good,⟨p,o,hit⟩,raw⟩
      by_contra no
      exact good (h (Finset.mem_filter.mpr ⟨mem,parent,p,o,hit,Or.inl ⟨raw,no⟩⟩))
    · rintro ⟨t,parent⟩ ⟨mem,good,⟨p,o,hit⟩,raw⟩
      by_contra no
      exact good (h (Finset.mem_filter.mpr ⟨mem,parent,p,o,hit,Or.inr ⟨raw,no⟩⟩))

theorem threshold (limit : ENNReal) :
    risk (step k) prog q (fails l z pow18 pr q fuel packets x y lc rc prog) ≤ limit ↔
    ∃ bad, bad ⊆ logs (step k) prog q ∧
      Feasible pow18 pr q fuel prog x l z packets y lc rc bad ∧ cost bad ≤ limit := by
  rw [WhirExactReader.threshold]
  constructor
  · rintro ⟨maps,h⟩
    refine ⟨missed pow18 pr q fuel prog x l z packets y lc rc maps,
      Finset.filter_subset _ _,(feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨maps,fun _ ha => ha⟩,h⟩
  · rintro ⟨bad,_,ok,cap⟩
    obtain ⟨maps,h⟩ := (feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp ok
    exact ⟨maps,(Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => bot_le)).trans cap⟩

theorem minimum :
    let penalty := risk (step k) prog q (fails l z pow18 pr q fuel packets x y lc rc prog)
    ∃ bad, bad ⊆ logs (step k) prog q ∧
      Feasible pow18 pr q fuel prog x l z packets y lc rc bad ∧ cost bad = penalty ∧
      ∀ other, other ⊆ logs (step k) prog q →
        Feasible pow18 pr q fuel prog x l z packets y lc rc other → penalty ≤ cost other := by
  intro penalty
  have eq := threshold pow18 pr q fuel prog x l z packets y lc rc
  obtain ⟨bad,sub,ok,cap⟩ := (eq penalty).mp le_rfl
  exact ⟨bad,sub,ok,le_antisymm cap ((eq _).mpr ⟨bad,sub,ok,le_rfl⟩),
    fun other hs ho => (eq _).mpr ⟨other,hs,ho,le_rfl⟩⟩

open WhirReaderBudget (Budget)
open WhirObservedAudit (extra)

theorem budget_iff {index : ℕ} [NeZero k] (attempts : ℕ) (mode : Prelude br ks index k)
    (bound total : ENNReal) :
    Budget l z pow18 pr q fuel attempts mode packets ctx x y lc rc bound total ↔
    let start := program pow18 pr q fuel attempts mode (stages l z packets) ctx
    ∃ bad, bad ⊆ logs (step k) start q ∧
      Feasible pow18 pr q fuel start x l z packets y lc rc bad ∧
      bound + extra q + cost bad ≤ total := by
  let start := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  constructor
  · rintro ⟨maps,h⟩
    refine ⟨missed pow18 pr q fuel start x l z packets y lc rc maps,
      Finset.filter_subset _ _,(feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨maps,fun _ ha => ha⟩,h⟩
  · rintro ⟨bad,_,ok,cap⟩
    obtain ⟨maps,h⟩ := (feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp ok
    refine ⟨maps,(add_le_add le_rfl ?_).trans cap⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => bot_le)

end
end FormalProof4FHE.HasteBoots.WhirFlexibleCover
