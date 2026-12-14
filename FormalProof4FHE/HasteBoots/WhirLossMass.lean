module
public import FormalProof4FHE.HasteBoots.WhirMachineTransfer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLossMass
open InputIndexedOracle NativeTranscript OracleProgram ObservationReplay MeasureTheory
open WhirSharedMachine (shared view history compile simulation pack unpack)
open OracleProgramMachine (step)
open WhirPreludeCases (tape candidates includes truthful)
open WhirPrefixCongruence (done)
open scoped Classical
noncomputable section

variable {A : Type} (p : WhirForkExecution.Check A) (q : ℕ)

def logOf (w : World) := (history step q p w).2

def fiber (l : List Observation) := {w | logOf p q w = l}

theorem same_history {w v : World} (h : logOf p q w = logOf p q v) :
    history step q p w = history step q p v := by
  let r := OracleMachine.take step q p
  have ok := (run_replay r).truthful (shared w)
  change Agrees (shared w) (logOf p q w) at ok
  rw [h] at ok
  exact (run_replay r).replay (shared v) (shared w) ok

theorem weight (l : List Observation) (hit : logOf p q (tape l) = l) :
    MeasurableSet (fiber p q l) ∧ law (fiber p q l) =
      (256 : ENNReal)⁻¹ ^ (footprint (l.map view)).card := by
  let r := OracleMachine.take (compile step) q (p,[])
  have eq : fiber p q l = {v | (run r v).run = (run r (tape l)).run} := by
    ext v
    change logOf p q v = l ↔ _
    simp only [Set.mem_ofPred_eq,r,simulation]
    constructor
    · intro h
      rw [same_history p q (h.trans hit.symm)]
    · intro h
      have he := congrArg WhirSharedMachine.original h
      rw [unpack,unpack] at he
      exact (congrArg Prod.snd he).trans hit
  rw [eq,fiber_mass (run_replay r)]
  refine ⟨fiber_measurable (run_replay r) _,?_⟩
  unfold r
  rw [simulation]
  change _ ^ (footprint ((logOf p q (tape l)).map view)).card = _
  rw [hit]

def casesOf (event : Set World) :=
  (candidates (OracleMachine.take step q p)).filter fun l =>
    logOf p q (tape l) = l ∧ tape l ∈ event

theorem total (event : Set World)
    (stable : ∀ w v, logOf p q w = logOf p q v → w ∈ event → v ∈ event) :
    law event = ∑ l ∈ casesOf p q event,
      (256 : ENNReal)⁻¹ ^ (footprint (l.map view)).card := by
  have cover : event = ⋃ l ∈ casesOf p q event, fiber p q l := by
    ext w
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      let r := OracleMachine.take step q p
      have eq : logOf p q (tape (logOf p q w)) = logOf p q w :=
        congrArg Prod.snd ((run_replay r).replay (shared w) _
          (truthful ((run_replay r).truthful (shared w))))
      exact ⟨_,Finset.mem_filter.mpr ⟨includes r (shared w),eq,stable _ _ eq.symm h⟩,rfl⟩
    · rintro ⟨l,hl,hw⟩
      obtain ⟨eq,h⟩ := (Finset.mem_filter.mp hl).2
      exact stable _ _ (eq.trans (Eq.symm hw)) h
  have dis : Set.PairwiseDisjoint ↑(casesOf p q event) (fiber p q) := by
    intro l _ m _ ne
    exact Set.disjoint_left.mpr fun _ hl hm => ne ((Eq.symm hl).trans hm)
  calc
    _ = law (⋃ l ∈ casesOf p q event, fiber p q l) := congrArg law cover
    _ = ∑ l ∈ casesOf p q event, law (fiber p q l) :=
      measure_biUnion_finset dis fun l hl => (weight p q l (Finset.mem_filter.mp hl).2.1).1
    _ = _ := Finset.sum_congr rfl fun l hl => (weight p q l (Finset.mem_filter.mp hl).2.1).2

open WhirMachineTransfer (original loss passes)
open WhirLookupRegistration (Setup Prelude released)
open WhirForkExecution (Check split)
open WhirForkPath (Public)
open WhirForkVerifier (Wire Output pipeline)
open WhirAuxFork (Parent)
open WhirTerminalMachine (Job)
open NativeRootMessage (Digest)

variable {br ks : Setup} {n m k index : ℕ} (pr : Digest) [NeZero k] (fuel attempts : ℕ)
    (mode : Prelude br ks index k) (job : Parent → Job br ks n m k)
    (pub : Public n m k) (tail : Parent → Wire k → Output k → Check Unit)

theorem stable (w v : World)
    (eq : logOf (original pr fuel attempts mode job pub tail) q w =
      logOf (original pr fuel attempts mode job pub tail) q v)
    (h : w ∈ loss pr q fuel attempts mode job pub tail) :
    v ∈ loss pr q fuel attempts mode job pub tail := by
  obtain ⟨⟨x,hx⟩,bad⟩ := h
  rw [same_history _ _ eq] at hx
  refine ⟨⟨x,hx⟩,?_⟩
  intro ok
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ok
  have hit := WhirForkVerifier.completed q _ v x hx
  unfold original pipeline at hit
  obtain ⟨_,boot,_⟩ := split hit
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨b,pre,_⟩ := split boot
  have raw := (released pr fuel attempts br ks mode pre).2
  have ret := WhirPreludeAudit.reflects pr fuel attempts mode job ha
  obtain rfl := WhirPreludeAudit.unique raw.1 ret
  have agree : Agrees (shared w) (logOf (original pr fuel attempts mode job pub tail) q v) := by
    rw [← eq]
    exact (run_replay _).truthful _
  exact bad (Option.isSome_iff_exists.mpr ⟨_,WhirPreludeAudit.stable pr fuel attempts mode job
    raw agree ha⟩)

/-- Exact finite loss, charging each distinct shared byte once per transcript. -/
theorem exact_mass :
    law (loss pr q fuel attempts mode job pub tail) =
      ∑ l ∈ casesOf (original pr fuel attempts mode job pub tail) q
        (loss pr q fuel attempts mode job pub tail),
        (256 : ENNReal)⁻¹ ^ (footprint (l.map view)).card :=
  total _ q _ (stable q pr fuel attempts mode job pub tail)

/-- Only accepted, reachable transcripts need to be certified. -/
theorem zero_iff :
    law (loss pr q fuel attempts mode job pub tail) = 0 ↔
      casesOf (original pr fuel attempts mode job pub tail) q
        (loss pr q fuel attempts mode job pub tail) = ∅ := by
  rw [exact_mass]
  constructor
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro l hl
    have le := Finset.single_le_sum
      (f := fun xs : List Observation => (256 : ENNReal)⁻¹ ^ (footprint (xs.map view)).card)
      (fun _ _ => zero_le) hl
    rw [h] at le
    exact (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))) (le_antisymm le (zero_le))
  · intro h
    rw [h,Finset.sum_empty]

end
end FormalProof4FHE.HasteBoots.WhirLossMass
