module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMint

@[expose] public section
/-! Discharge the actual proof search using one covering log in the same oracle world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMined
open InputIndexedOracle NativeTranscript
open OracleProgram (run)
open WhirLogSelection (Case)
open WhirHonestLayout (Layout)
open WhirHonestHeader (Header finish exact_run)
open WhirHonestParent (Early seed)
open WhirHonestCompleteMine (mine Ready Produced)
open WhirHonestProver (throughEta start)
open WhirHonestPostReplay (Clear generated)
open WhirHonestMining (Good)
open WhirHonestDrawRisk (good)
open WhirHonestDrawHeader (choose selected task)
open WhirHonestAdaptivePlan (value)
open WhirHonestEtaSelector (program hit)
open WhirHonestCovered (Enough)
open WhirHonestCompleteResponse (config)
open WhirForkPath (Public)
open WhirPreludeTrace (events)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirGroundQueries (answer)
open WhirOodBinding (Auxiliary)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (h : Header) (a b d : Memory) (v : ℕ → K) (w : World)
local notation "P" => finish aux l w c h a b d
local notation "Z" => seed aux l w c a b d
local notation "M" => mine aux l c h a b d v
local notation "Q" => program aux l c h a b d v

private theorem suffix {A B : Type} (selector : WhirForkExecution.Check A)
    (f : A → WhirForkExecution.Check B) (x : A) (sel : answer selector w = some x) :
    (events w (f x)).Sublist (events w (WhirForkExecution.next selector f)) := by
  unfold events WhirForkExecution.next
  unfold answer at sel
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,sel]
  exact List.sublist_append_right _ _

private theorem found (selector : WhirForkExecution.Check WhirHonestChain.Setup)
    (x : WhirHonestChain.Setup) (sel : answer selector w = some x)
    (log : List Observation)
    (covered : (events w (WhirHonestPostRisk.schedule aux selector)).Sublist log)
    (pos : 0 < x.fuel) (clear : Clear aux x w log) (nonce : Good g 267 w) :
    ∃ ns, answer (WhirHonestPostRisk.schedule aux selector) w = some ns ∧
      WhirHonestPostReplay.Small g 267 ns ∧ ¬ WhirHonestFailure.Rejected aux w x ns := by
  let f := fun y => WhirHonestPostChain.program aux y 267
  obtain ⟨ns,run,small,passes⟩ := generated aux x 267 w log pos clear nonce
    ((suffix w selector f x sel).trans covered)
  exact ⟨ns,(WhirHonestPrepare.success w selector f ns).mpr ⟨x,sel,run⟩,small,passes⟩

private theorem project {A : Type} (p : OracleProgram.Program A) (w : World) (x : A)
    (eq : (run p (WhirSharedMachine.shared w)).run.1 = x) : value p w = x := eq

private theorem selectedDraw (early : Early l)
    (draw : let _ := c.nz
            good c.d c.fuel w (value (choose aux l c h a b d v) w)) :
    let _ := c.nz
    WhirHonestDraws.Samples c.d c.ctx (WhirHonestCompiled.spec c) P a b d Z c.fuel w aux.first.w v := by
  let _ := c.nz
  have eq : value (choose aux l c h a b d v) w = task aux l c h a b d v w :=
    project _ w _ (selected aux l c h a b d v w early).1
  dsimp only at draw
  rw [eq] at draw
  exact draw

private theorem post (x : WhirHonestChain.Setup) (sel : answer Q w = some x)
    (log : List Observation) (covered : (events w M).Sublist log)
    (pos : 0 < x.fuel) (clear : Clear aux x w log) (nonce : Good g 267 w) :
    ∃ ns, answer M w = some ns ∧
      WhirHonestPostReplay.Small g 267 ns ∧ ¬ WhirHonestFailure.Rejected aux w x ns :=
  found aux w Q x sel log covered pos clear nonce

set_option maxHeartbeats 850000 in
theorem produced (early : Early l) (pos : 0 < c.fuel)
    (ready : Ready aux l c h a b d w)
    (draw : let _ := c.nz
            good c.d c.fuel w (value (choose aux l c h a b d v) w))
    (log : List Observation) (covered : (events w M).Sublist log)
    (clear : ∀ x : WhirHonestChain.Setup, x.fuel = c.fuel → Clear aux x w log)
    (nonce : Good g 267 w) : Produced aux l c h a b d v w := by
  let _ := c.nz
  have samples := selectedDraw aux l c h a b d v w early draw
  obtain ⟨valid,lookup,clean⟩ := ready
  have full (ns : WhirHonestChain.Nonces) := exact_run aux l w c h a b d v ns early valid lookup
  cases hx : answer (throughEta aux w c P a b d Z v) w with
  | none =>
    obtain ⟨f,o,tr,gen,_⟩ := (full ⟨0,0,0,0⟩).mpr
      ⟨⟨samples,fun fo hy => by cases hx.symm.trans hy⟩,clean⟩
    unfold WhirHonestProver.generate at gen
    rw [hx] at gen
    cases gen
  | some fo =>
    let x := start c P a b d v fo.1 fo.2
    have sel : answer Q w = some x := hit aux l c h a b d v w early fo hx
    obtain ⟨ns,run,small,passes⟩ := post aux l c h a b d v w x sel log covered pos (clear x rfl) nonce
    refine ⟨ns,run,small,(full ns).mpr ⟨⟨samples,?_⟩,clean⟩⟩
    intro other hy
    cases Option.some.inj (hx.symm.trans hy)
    exact passes

variable (ref : Public c.n c.m c.k)

theorem returns (early : Early l) (pos : 0 < c.fuel)
    (ready : Ready (config c ref) l c h a b d w)
    (draw : let _ := c.nz
            good c.d c.fuel w (value (choose (config c ref) l c h a b d v) w))
    (log : List Observation)
    (covered : (events w (mine (config c ref) l c h a b d v)).Sublist log)
    (safe : Enough w log c.d c.fuel) (nonce : Good (if c.pow18 then 18 else 17) 267 w) :
    WhirHonestNativeMaskMint.proof c ref l h a b d v w ≠ none := by
  apply WhirHonestNativeMaskMint.returns
  refine produced (config c ref) l c h a b d v w early pos ready draw log covered ?_ nonce
  intro x fuel
  rw [← fuel] at safe
  exact ⟨safe,safe,safe,safe⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMined
