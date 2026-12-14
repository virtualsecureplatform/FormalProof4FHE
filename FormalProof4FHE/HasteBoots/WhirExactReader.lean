module
public import FormalProof4FHE.HasteBoots.WhirLogReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirExactReader
noncomputable section
open WhirStageReader (Spec Package stages)
open WhirMainStages (Machine bits)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory InputIndexedOracle NativeTranscript
open WhirLookupRegistration (Setup Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkVerifier (Output)
open WhirCausalVerifier (program)
open WhirRepresentative (step)
open WhirReaderChoice (Plan choose risk cost failed optimal)
open WhirPreludeCases (tape)
open WhirPacketMass (logs logOf weight mass restore present)
open WhirMerkleCache (past stable)
open WhirChosenAudit (fails selected penalty)
open WhirLogReplay (raw execution)

variable {br ks : Setup} {n m k rl rr index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) (q fuel : ℕ)
    (packets : Parent → Package l z br ks n m k)
    (x y : Machine k q) (lc rc : Digest)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k))

theorem determined (maps : Plan) (u v : World)
    (eq : (past (step k) prog q u).run = (past (step k) prog q v).run)
    (h : u ∈ fails l z pow18 pr q fuel packets x y lc rc prog maps) :
    v ∈ fails l z pow18 pr q fuel packets x y lc rc prog maps := by
  obtain ⟨parent,p,o,hit,miss⟩ := h
  rw [(stable (step k) prog (le_refl q) v u eq).1] at hit
  refine ⟨parent,p,o,hit,?_⟩
  rcases miss with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨raw (step k) prog lc fuel pr (bits pow18) x _ _ eq a,
      fun c => b (execution (step k) prog lc fuel pr (bits pow18) x _ _ maps.1 eq.symm c)⟩
  · exact Or.inr ⟨raw (step k) prog rc fuel pr (bits pow18) y _ _ eq a,
      fun c => b (execution (step k) prog rc fuel pr (bits pow18) y _ _ maps.2 eq.symm c)⟩

theorem replay (maps : Plan) :
    let miss := fails l z pow18 pr q fuel packets x y lc rc prog
    failed (step k) prog q miss maps =
      (logs (step k) prog q).filter (fun a => tape a ∈ miss maps) := by
  intro miss
  ext a
  simp only [failed,Finset.mem_filter]
  constructor
  · rintro ⟨ha,u,hu,rfl⟩
    exact ⟨ha,determined l z pow18 pr q fuel packets x y lc rc prog maps u _
      (restore (step k) prog q u).symm hu⟩
  · rintro ⟨ha,h⟩
    exact ⟨ha,tape a,h,(Finset.mem_filter.mp ha).2⟩

theorem exactCost (maps : Plan) :
    let miss := fails l z pow18 pr q fuel packets x y lc rc prog
    cost (step k) prog q miss maps = law (miss maps) := by
  intro miss
  rw [mass (step k) prog q _ (determined l z pow18 pr q fuel packets x y lc rc prog maps),
    cost,replay l z pow18 pr q fuel packets x y lc rc prog maps]

theorem minimum :
    let miss := fails l z pow18 pr q fuel packets x y lc rc prog
    risk (step k) prog q miss = ⨅ maps, law (miss maps) := by
  intro miss
  refine le_antisymm (le_iInf fun maps => ?_) ?_
  · rw [← exactCost l z pow18 pr q fuel packets x y lc rc prog maps]
    exact optimal _ _ _ _ _
  · exact (iInf_le _ (choose (step k) prog q miss)).trans
      (le_of_eq (exactCost l z pow18 pr q fuel packets x y lc rc prog _).symm)

def tested (maps : Plan) :=
  ∑ a ∈ (logs (step k) prog q).filter (fun a =>
    tape a ∈ fails l z pow18 pr q fuel packets x y lc rc prog maps), weight a

theorem tested_eq (maps : Plan) :
    tested l z pow18 pr q fuel packets x y lc rc prog maps =
      law (fails l z pow18 pr q fuel packets x y lc rc prog maps) :=
  (mass (step k) prog q _ (determined l z pow18 pr q fuel packets x y lc rc prog maps)).symm

theorem threshold (limit : ENNReal) :
    risk (step k) prog q (fails l z pow18 pr q fuel packets x y lc rc prog) ≤ limit ↔
    ∃ maps, tested l z pow18 pr q fuel packets x y lc rc prog maps ≤ limit := by
  let miss := fails l z pow18 pr q fuel packets x y lc rc prog
  constructor
  · intro h
    refine ⟨choose (step k) prog q miss,?_⟩
    rw [tested_eq,← exactCost l z pow18 pr q fuel packets x y lc rc prog]
    exact h
  · rintro ⟨maps,h⟩
    rw [tested_eq,← exactCost l z pow18 pr q fuel packets x y lc rc prog] at h
    exact (optimal _ _ _ _ maps).trans h

theorem best :
    let miss := fails l z pow18 pr q fuel packets x y lc rc prog
    risk (step k) prog q miss = law (miss (choose (step k) prog q miss)) :=
  exactCost l z pow18 pr q fuel packets x y lc rc prog _

end
end FormalProof4FHE.HasteBoots.WhirExactReader
