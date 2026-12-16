module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveOpening
public import FormalProof4FHE.HasteBoots.WhirPreludeObserved

@[expose] public section
/-! Joint PBS extraction after state collection. The original verifier pays
for accepted runs that fail prelude alignment. Its locally checked version
needs no external alignment hypothesis. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptivePBS
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup before)
open WhirLiftTerminal (jobs)
open WhirTerminalMachine (Logged)
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptiveReport (Gate Prepared prepared)
open WhirLiftFreeze (Source)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirCausalVerifier (budget Report RoundReport)
open WhirPreludeTrace (Good)
open WhirPreludeObserved (guardMode)
noncomputable section

variable {br ks : Setup} {index n m k gl gr rl rr h t b f : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)
    (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)

def checked (s : Selection br ks index n m k) :=
  {s with mode := guardMode pr s.fuel s.attempts s.mode (jobs s.stages)}

omit [NeZero k] in
private theorem logged (s : Selection br ks index n m k) :
    Logged pr s.fuel s.attempts (checked pr s).mode (jobs s.stages) :=
  WhirPreludeObserved.logged _ _ _ _ _

private theorem transfer (s : Selection br ks index n m k)
    {prog : OracleProgram.Program (Option (WhirForkVerifier.Result k))}
    {w : World} {a : WhirAuxFork.Parent} {p : WhirForkVerifier.Wire k} {o : WhirForkVerifier.Output k}
    (ok : Prepared pr ctx q prog s w a p o)
    (pass : Good pr s.fuel s.attempts s.mode (jobs s.stages) w) :
    Prepared pr ctx q prog (checked pr s) w a p o := by
  have eq := WhirPreludeObserved.execution pr s.fuel s.attempts s.mode (jobs s.stages) w
  simp only [pass,ite_true,Prod.mk.eta] at eq
  refine ⟨?_,ok.2⟩
  have head := ok.1
  simp only [WhirForkExecution.Passed,checked,WhirMultiplicity.prepare,
    WhirForkExecution.next,OracleProgram.run_bind,ObservationReplay.run_bind,eq] at head ⊢
  exact head

def verified (w : World) :=
  let s := choose (answer pre w)
  let joint := program pow18 pr ctx q pre choose
  ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
    Report (index := index) pow18 pr q s.fuel s.attempts s.stages ctx left right joint w a p o ∧
    RoundReport pow18 pr q s.fuel s.stages ctx joint w a p o

def loss : Set World :=
  {w | let s := choose (answer pre w)
       (∃ x, (history (step k) q (program pow18 pr ctx q pre choose) w).1 = .inr (some x)) ∧
       ¬ Good pr s.fuel s.attempts s.mode (jobs s.stages) w}

def price (q n gl gr b f g : ℕ) := WhirHonestAdaptiveBooks.price q gl gr b f +
  (WhirGateTransfer.budget q n + WhirRoundChain.price q g)

theorem comparison (q n gl gr b f g : ℕ) :
    price q n gl gr b f g ≤ budget q n gl gr b f g := by
  rw [price,← add_assoc,add_comm (WhirHonestAdaptiveBooks.price ..)]
  unfold budget WhirHonestAdaptiveBooks.price WhirCausalExtraction.scaled
  apply add_le_add _ le_add_self
  simp only [← add_assoc]
  exact add_le_add (add_le_add (add_le_add (add_le_add le_self_add le_rfl) le_rfl) le_rfl) le_rfl

theorem joint (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ price q n gl gr b f (if pow18 then 18 else 17) ∧
      ∀ w ∉ e,
        let s := choose (answer pre w)
        (Logged pr s.fuel s.attempts s.mode (jobs s.stages) ∨
          w ∉ loss pow18 pr ctx q pre choose) →
        verified pow18 pr ctx q pre choose left right w := by
  let joint := program pow18 pr ctx q pre choose
  let ref := (choose (answer pre (fun _ => 0))).stages
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveReport.simultaneous pow18 pr ctx q joint ref left right
    index (hq.trans (by decide))
  obtain ⟨f,sf,hf⟩ := WhirHonestAdaptiveOpening.machine pow18 pr ctx q pre choose guarded hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro w out s good a p o done
  obtain ⟨gate,rounds⟩ := hf w (fun h => out (.inr h)) a p o done
  have old := prepared pow18 pr ctx q pre choose done
  have finish := he w (fun h => out (.inl h))
  refine ⟨?_,rounds⟩
  rcases good with conn|out
  · exact finish s conn a p o old gate
  · have pass : Good pr s.fuel s.attempts s.mode (jobs s.stages) w :=
      Classical.byContradiction fun no => out ⟨⟨_,done⟩,no⟩
    exact finish (checked pr s) (logged pr s) a p o (transfer pr ctx q s old pass) gate

theorem localMachine (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ price q n gl gr b f (if pow18 then 18 else 17) ∧
      ∀ w ∉ e, verified pow18 pr ctx q pre (fun x => checked pr (choose x)) left right w := by
  obtain ⟨e,se,he⟩ := joint pow18 pr ctx q pre (fun x => checked pr (choose x)) left right guarded hq
  exact ⟨e,se,fun w out => he w out (.inl (logged pr _))⟩

theorem original (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ price q n gl gr b f (if pow18 then 18 else 17) +
        law (loss pow18 pr ctx q pre choose) ∧
      ∀ w ∉ e, verified pow18 pr ctx q pre choose left right w := by
  obtain ⟨e,se,he⟩ := joint pow18 pr ctx q pre choose left right guarded hq
  refine ⟨e ∪ loss pow18 pr ctx q pre choose,(measure_union_le _ _).trans (add_le_add se le_rfl),?_⟩
  intro w out
  exact he w (fun h => out (.inl h)) (.inr (fun h => out (.inr h)))

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptivePBS
