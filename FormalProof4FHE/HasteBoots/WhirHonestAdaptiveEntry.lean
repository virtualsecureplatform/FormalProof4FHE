module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveWire

@[expose] public section
/-! Lookup schemas and public row layouts survive the sampled chain,
reader replacement and package writer. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveEntry
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirStageReader (Branch Spec Package resize)
open WhirRootRegistration (Entry)
open WhirHonestPackageSampler (Recipe assemble)
open WhirFixedAssignment (Fixed compiled)
open scoped Classical
noncomputable section

variable {s t : Setup} {n m k r pl pk rl rr : ℕ} {c : WhirGkrLayout.Chain s n m}
    {d : WhirGkrTerminal.Data s} {cfg : Spec d.shape.extra r}
    {l : Spec pl rl} {z : Spec pk rr}

def books (p : Package l z s t n m k) : Entry s rl × Entry t rr :=
  (WhirRootRegistration.entry p.left,WhirRootRegistration.entry p.right)

private theorem written (a : WhirOtp.Memory) (b : Branch c d cfg)
    (x : WhirHonestPointers.Plan s r) (f : WhirHonestChainWriter.Flags s) :
    WhirRootRegistration.entry (WhirHonestRebind.branch a b x f) = WhirRootRegistration.entry b :=
  congrArg (WhirRootRegistration.Entry.mk (WhirGkrBooks.schema d))
    (WhirHonestRebind.move a b x f).layout

theorem assembled (a : WhirOtp.Memory) (x : Recipe l z s t n m k)
    (out : WhirHonestPackageSampler.Pair x) :
    books (assemble a x out) = books x.base := by
  let p := WhirHonestPackageSampler.fill x out
  exact congrArg₂ Prod.mk
    (written a p.left (WhirHonestPackageSampler.left x) x.flags.left)
    (written a p.right (WhirHonestPackageSampler.right x) x.flags.right)

private theorem reader (pr : Digest) (fuel : ℕ) (w : World) {p : ℕ}
    (spec : Spec p r) (width : p = d.shape.extra) (b : Branch c d (resize spec width)) :
    WhirRootRegistration.entry (WhirHonestReaderBranch.branch pr fuel w spec width b) =
      WhirRootRegistration.entry b := by
  subst p
  rfl

theorem configured (pr : Digest) (fuel : ℕ) (w : World) (p : Package l z s t n m k) :
    books (WhirHonestReaderFixed.pkg pr fuel w p) = books p :=
  congrArg₂ Prod.mk (reader pr fuel w l p.leftWidth p.left) (reader pr fuel w z p.rightWidth p.right)

private theorem query (b : Branch c d cfg) (fresh : WhirGkrLayout.Chain s n m) :
    WhirRootRegistration.entry (WhirHonestRequery.branch b fresh) = WhirRootRegistration.entry b :=
  congrArg (Entry.mk (WhirGkrBooks.schema d)) (WhirHonestRequery.same b fresh)

theorem retarget (x : Recipe l z s t n m k)
    (b : WhirGkrLayout.Chain s n m) (d : WhirGkrLayout.Chain t n m)
    (ok : WhirHonestRetarget.Positions x b d) :
    books (WhirHonestRetarget.base x b d ok) = books x.base :=
  congrArg₂ Prod.mk (query x.base.left b) (query x.base.right d)

open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySchedule (Job)
open WhirHonestQueryState (finish State decode)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)

variable (u : Fixed) (x : InputPlan u) (h : Fields u.base.index u.base.k)
    (key : Digest) (w : World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)

private theorem installed (r : Digest) :
    let v := WhirHonestReaderFixed.fixed w u
    let p := (WhirHonestQueryTape.family u x h key w).2
    books ((compiled (WhirHonestQuerySelector.writeRoots v p rs)).reg.template r) =
      if r = key ∧ Within v key (WhirHonestStageRegistry.entry u.base.d u.base.fuel u.aux w
        (WhirHonestReaderFixed.recipe w u x)) then books x.base else books (u.base.reg.template r) := by
  intro v p
  let y := WhirHonestReaderFixed.recipe w u x
  let pkg := WhirHonestStageRegistry.entry u.base.d u.base.fuel u.aux w y
  change books ((WhirHonestRegistryUpdate.update v.base.reg
    (WhirHonestAdaptiveRisk.placed v p).1 key).template r) = _
  rw [WhirHonestRegistryUpdate.template]
  by_cases eq : r = key
  · subst r
    rw [ite_eq_left rfl]
    change books (if ok : Within v key pkg then
      (⟨pkg,ok⟩ : {q // Within v key q}) else ⟨_,WhirHonestRegistryPlacement.original v key⟩).1 = _
    by_cases ok : Within v key pkg
    · rw [dite_eq_left ok,ite_eq_left ⟨rfl,ok⟩]
      exact (assembled u.aux y (WhirHonestStageRegistry.payloads u.base.d u.base.fuel u.aux w y)).trans
        (configured u.base.d u.base.fuel w x.base)
    · rw [dite_eq_right ok,ite_eq_right (fun h => ok h.2)]
      exact configured u.base.d u.base.fuel w _
  · rw [ite_eq_right eq,ite_eq_right (fun h => eq h.1)]
    exact configured u.base.d u.base.fuel w _

theorem finished (j : Job u) (r : Digest) :
    books ((compiled (finish u (j,w) rs)).reg.template r) = books j.seed.base := by
  refine (installed (WhirHonestQuerySchedule.fixed u j) (WhirHonestQuerySchedule.plan u j) j.h j.key w rs r).trans ?_
  split <;> exact retarget j.seed j.b j.d j.pos

variable (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    (fields : Roots → Fields u.base.index u.base.k)

private theorem seed (a : WhirHonestFixedSampling.Task u)
    (out : Option (WhirHonestDenominatorPair.Pair u.base.br u.base.ks u.base.n u.base.m)) :
    (WhirHonestQuerySchedule.build u recipes space a out).seed = recipes (a.roots 0) := by
  cases out with
  | none => rfl
  | some pair => unfold WhirHonestQuerySchedule.build; dsimp only; split <;> rfl

private theorem atPair (z : Job u × World) (r : Digest) :
    books ((compiled (finish u z rs)).reg.template r) = books z.1.seed.base :=
  finished u z.2 rs z.1 r

set_option maxHeartbeats 1000000 in
theorem decoded (st : State) (r : Digest) :
    books ((compiled (decode u recipes space fields st)).reg.template r) =
      books (recipes (st.1.1 0)).base := by
  unfold decode
  rw [atPair]
  let a := WhirHonestQueryPhases.task u recipes fields st.1.1
  let out := WhirHonestPhaseReplay.replay (WhirHonestJointHistory.produce u.base.d u.base.fuel a) st.1.2.1
  exact congrArg (fun p : InputPlan u => books p.base) (seed u recipes space a out)

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveEntry
