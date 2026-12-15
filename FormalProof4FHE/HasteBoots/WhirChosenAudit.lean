module
public import FormalProof4FHE.HasteBoots.WhirMainRaw
public import FormalProof4FHE.HasteBoots.WhirReaderChoice
public import FormalProof4FHE.HasteBoots.WhirObservedAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirChosenAudit
noncomputable section
open WhirStageReader (Spec Package stages planAt)
open WhirMainStages (Report Machine bits)
open WhirAuxFork (Parent)
open scoped Classical
open MeasureTheory
open WhirLiftFreeze (Source)
open WhirLookupRegistration (Setup)
variable {br ks : Setup} {n m k gl gr rl rr : ℕ}
open WhirLiftTerminal (jobs)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open WhirLookupRegistration (Prelude)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirMultiplicity (publicData)
open WhirForkVerifier (Output)
open WhirCausalVerifier (program)
open WhirJointBatch (main)
open WhirStageAudit (audit Certificate missed)
open WhirMachineTransfer (loss)
open WhirCausalVerifier (tail)
open WhirRepresentative (step)
open WhirLocalMachine (enforce)
variable {index pl pk : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel attempts : ℕ)
    (mode : Prelude br ks index k) (packets : Parent → Package l z br ks n m k) (ctx : Digest)
    (left : Source br gl rl 18 228 19 1) (right : Source ks gr rr 18 228 19 1)

variable (x y : Machine k q)

open WhirMainReconstruct (Caches readers)
open WhirMainRaw (Execution)
open WhirReaderChoice (Plan choose risk)
open WhirMainStages (charge)
open WhirMerkleCache (cache)
open WhirMultiProof (Collision)
open WhirMainInner (schedule node)
open WhirMainStages (opening)
variable (lc rc : Digest)

def branch {p r : ℕ} (spec : Spec p r) (msg : WhirStageReader.Message spec)
    (seed selected : Machine k q) (context : Digest)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (w : World) :=
  Execution (step k) prog w context fuel pr (bits pow18) seed spec msg →
  WhirMainFold.Chain (step k) prog q (schedule pr (bits pow18) selected) w
    (node pr (bits pow18) selected (opening spec msg pr))


def fails (prog : WhirForkExecution.Check (WhirForkVerifier.Result k)) (maps : Plan) :=
  {w : World | ∃ parent p, ∃ o : Output k,
    (history (step k) q prog w).1 = .inr (some (parent,p,o)) ∧
    ((Execution (step k) prog w lc fuel pr (bits pow18) x _ (packets parent).left.payload ∧
      ¬ WhirMainObserved.Execution (step k) prog w lc fuel pr (bits pow18) x _
        (packets parent).left.payload maps.1) ∨
     (Execution (step k) prog w rc fuel pr (bits pow18) y _ (packets parent).right.payload ∧
      ¬ WhirMainObserved.Execution (step k) prog w rc fuel pr (bits pow18) y _
        (packets parent).right.payload maps.2))}

def selected :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  choose (step k) prog q (fails l z pow18 pr q fuel packets x y lc rc prog)

def penalty :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  risk (step k) prog q (fails l z pow18 pr q fuel packets x y lc rc prog)

def Guarantee (bound : ENNReal) :=
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  let maps := selected l z pow18 pr q fuel attempts mode packets ctx x y lc rc
  let a := readers (step k) lc pr (bits pow18) x l maps.1
  let b := readers (step k) rc pr (bits pow18) y z maps.2
  ∃ exc : Set World, law exc ≤ bound + penalty l z pow18 pr q fuel attempts mode packets ctx x y lc rc ∧
    ∀ u ∉ exc, ∀ parent p (o : Output k),
      (history (step k) q prog u).1 = .inr (some (parent,p,o)) →
      Report (index := index) l z pow18 pr q fuel attempts packets ctx left right a b prog u parent p o ∧
      WhirStageAudit.Pair l z pr fuel packets parent u (history (step k) q prog u).2 ∧
      branch pow18 pr q fuel _ (packets parent).left.payload x a lc prog u ∧
      branch pow18 pr q fuel _ (packets parent).right.payload y b rc prog u

theorem combine {bound : ENNReal}
    (ok : let maps := selected l z pow18 pr q fuel attempts mode packets ctx x y lc rc
          WhirObservedAudit.Guarantee l z pow18 pr q fuel attempts mode packets ctx left right
            x y lc rc maps.1 maps.2 bound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc bound := by
  let prog := program pow18 pr q fuel attempts mode (stages l z packets) ctx
  let miss := fails l z pow18 pr q fuel packets x y lc rc prog
  let maps := selected l z pow18 pr q fuel attempts mode packets ctx x y lc rc
  obtain ⟨exc,small,run⟩ := ok
  refine ⟨exc ∪ miss maps,(measure_union_le _ _).trans
    (add_le_add small (WhirReaderChoice.bound (step k) prog q miss maps)),?_⟩
  intro w outside parent p o hit
  rw [Set.mem_union,not_or] at outside
  obtain ⟨good,covered⟩ := outside
  obtain ⟨rep,draws,a,b⟩ := run w good parent p o hit
  refine ⟨rep,draws,?_,?_⟩
  · intro raw
    apply a
    by_contra no
    exact covered ⟨parent,p,o,hit,Or.inl ⟨raw,no⟩⟩
  · intro raw
    apply b
    by_contra no
    exact covered ⟨parent,p,o,hit,Or.inr ⟨raw,no⟩⟩
theorem localBound
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts
      (enforce pr fuel attempts (audit l z pr fuel attempts mode packets)
        (WhirLiftTerminal.jobs (stages l z packets))) packets ctx left right x y lc rc (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts _ packets ctx left right x y lc rc
    (WhirObservedAudit.localBound l z pow18 pr q fuel attempts mode packets ctx left right
      x y lc rc _ _ dl dr hq hn hl hr fl fr)

theorem original
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound)
    (prior : WhirPreludeCases.Certificate pr fuel attempts mode (WhirLiftTerminal.jobs (stages l z packets)))
    (draws : Certificate l z pr fuel attempts mode packets) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc (1 / 2^80) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc
    (WhirObservedAudit.original l z pow18 pr q fuel attempts mode packets ctx left right
      x y lc rc _ _ dl dr hq hn hl hr fl fr prior draws)

theorem unchanged
    (dl : left.code = main) (dr : right.code = main)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64)
    (fl : (planAt l pr).DegreeBound) (fr : (planAt z pr).DegreeBound) :
    Guarantee l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc
      (1 / 2^80 +
        law (loss pr q fuel attempts mode (jobs (stages l z packets))
          (publicData ctx (registered (design (jobs (stages l z packets)))))
          (tail pow18 pr q fuel (stages l z packets) ctx)) +
        law (missed l z pr fuel attempts mode packets pow18 q ctx)) :=
  combine l z pow18 pr q fuel attempts mode packets ctx left right x y lc rc
    (WhirObservedAudit.unchanged l z pow18 pr q fuel attempts mode packets ctx left right
      x y lc rc _ _ dl dr hq hn hl hr fl fr)

end
end FormalProof4FHE.HasteBoots.WhirChosenAudit
