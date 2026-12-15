module
public import FormalProof4FHE.HasteBoots.WhirHonestPrepare
public import FormalProof4FHE.HasteBoots.WhirGateFailure

@[expose] public section
/-! Characterize prefix generation through eta using only the actual
challenge draws and the commitment and table conditions. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrefix
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestPrepare (success prepared Roots)
open WhirForkExecution (Check next scalar)
open WhirForkVerifier (Wire Output beginChild stage inst verify)
open WhirHonestGate (initial frames)
open WhirHonestLoop (draw Run)
open WhirGateTransfer (rTag zTag)
open WhirGateReplay (rhoTag)
open WhirGateWire (yFrame endFrame)
open WhirAuxFork (Parent child)
open WhirAuxWire (multFrame crossFrame)
open WhirAuxBatch (linTag foldTag betaTag)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (suffix)
open WhirMultiplicity (Lookup circuit publicData)
open WhirHonestFork (generate Honest)
open WhirHonestWire (wire)
open WhirHonestBatch (batch)
open WhirOtp (Memory)
noncomputable section

variable {A B : Type} (w : World)

theorem follow (p : Check A) (f : A → Check B) :
    answer (next p f) w ≠ none ↔ ∃ x, answer p w = some x ∧ answer (f x) w ≠ none := by
  simp only [Option.ne_none_iff_exists',success]
  exact ⟨fun ⟨b,x,e,h⟩ => ⟨x,e,b,h⟩,fun ⟨x,e,b,h⟩ => ⟨b,x,e,h⟩⟩

theorem nested (p : Check A) (f : A → Check B) {D : Type} (g : B → Check D) :
    answer (next (next p f) g) w ≠ none ↔
      ∃ x, answer p w = some x ∧ answer (next (f x) g) w ≠ none := by
  simp only [follow,success]
  exact ⟨fun ⟨b,⟨x,e,h⟩,t⟩ => ⟨x,e,b,h,t⟩,fun ⟨x,e,b,h,t⟩ => ⟨b,⟨x,e,h⟩,t⟩⟩

theorem guarded (q : Prop) (p : Check A) (f : A → Check B) :
    answer (next (WhirForkExecution.guard q p) f) w ≠ none ↔
      q ∧ answer (next p f) w ≠ none := by
  unfold WhirForkExecution.guard
  split
  · simp [*]
  · rw [follow]
    simp [*,answer,OracleProgram.run]

theorem returned (x : A) (f : A → Check B) :
    answer (next (.pure (some x)) f) w ≠ none ↔ answer (f x) w ≠ none := by
  rw [follow]
  have eq : answer (.pure (some x)) w = some x := rfl
  simp [eq]

theorem final_draw (p : Check A) (f : A → B) :
    answer (next p (fun x => .pure (some (f x)))) w ≠ none ↔ answer p w ≠ none := by
  rw [follow,Option.ne_none_iff_exists']
  simp [answer,OracleProgram.run]

variable {n m k : ℕ} [NeZero k] (pr ctx : Digest) (spec : Parent → Lookup n m k)
    (p : Parent) (a b d : Memory) (seed : Wire k) (fuel : ℕ)

theorem begin_eq : answer (beginChild pr p) w = some (child pr p w) := by
  unfold answer beginChild
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  exact WhirAuxFork.actual pr p w

def Ready :=
  let l := spec p
  let c := circuit l
  let pub := publicData ctx spec
  let commits := WhirForkCache.commits ctx p
  ∃ lin, answer (scalar pr fuel linTag ((child pr p w).input ++ multFrame l.claims)) w = some lin ∧
  ∃ r, answer (draw pr fuel rTag k WhirHonestGate.empty (lin.1 ++ yFrame (initial c a lin.2))) w = some r ∧
  ∃ rho, answer (scalar pr fuel rhoTag r.post) w = some rho ∧ rho.2 ≠ 0 ∧
  ∃ z, answer (draw pr fuel zTag k (frames c a lin.2 r.xs rho.2) rho.1) w = some z ∧
  let t := batch c a lin.2 r.xs rho.2 z.xs
  ∃ fold, answer (scalar pr fuel foldTag (z.post ++ endFrame t.sent)) w = some fold ∧
  let f := wire l a b d lin.2 r.xs rho.2 z.xs fold.2 seed
  ∃ beta, answer (scalar pr fuel betaTag (fold.1 ++ crossFrame f.cross)) w = some beta ∧
  ∃ table, (WhirGroupSlots.Accepted seed.groups table ∧ seed.proof.firstPath.paths.length =
    table.keys.length ∧ Roots w seed.groups commits) ∧
    ¬ WhirGateFailure.Exhausted pr fuel w etaTag
      (beta.1 ++ suffix (inst pub p f (stage pub p f t lin.2 fold.2) beta.2))

theorem ready_iff :
    answer (generate pr ctx spec p a b d seed fuel) w ≠ none ↔
      Ready w pr ctx spec p a b d seed fuel := by
  unfold generate Ready
  rw [follow,begin_eq]
  simp only [Option.some.injEq,exists_eq_left']
  rw [follow]
  apply exists_congr
  intro lin
  apply and_congr Iff.rfl
  rw [WhirHonestGate.generate,nested]
  apply exists_congr
  intro r
  apply and_congr Iff.rfl
  rw [nested]
  apply exists_congr
  intro rho
  apply and_congr Iff.rfl
  rw [guarded]
  apply and_congr Iff.rfl
  rw [nested]
  apply exists_congr
  intro z
  apply and_congr Iff.rfl
  rw [returned,follow]
  apply exists_congr
  intro fold
  apply and_congr Iff.rfl
  rw [follow]
  apply exists_congr
  intro beta
  apply and_congr Iff.rfl
  rw [follow]
  apply exists_congr
  intro table
  rw [prepared,final_draw,Ne,WhirGateFailure.exhausted]
  rfl

theorem trace (p : Check A) (x : A) (eq : answer p w = some x) :
    Run w p x (WhirLifetimeSearch.path p w) := Prod.ext eq rfl

theorem verified (ready : Ready w pr ctx spec p a b d seed fuel) :
    ∃ f o log, Run w (generate pr ctx spec p a b d seed fuel) (f,o) log ∧
      Run w (verify pr (publicData ctx spec) p f fuel) o log ∧
      Honest spec p a b d seed f o := by
  let program := generate pr ctx spec p a b d seed fuel
  have yes : answer program w ≠ none := (ready_iff w pr ctx spec p a b d seed fuel).mpr ready
  obtain ⟨res,eq⟩ := Option.ne_none_iff_exists'.mp yes
  have h := trace w program res eq
  exact ⟨res.1,res.2,WhirLifetimeSearch.path program w,h,
    WhirHonestFork.replay pr ctx spec p a b d seed fuel h⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPrefix
