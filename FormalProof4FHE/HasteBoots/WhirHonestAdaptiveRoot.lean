module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveWire

@[expose] public section
/-! The first root selects the recipe and is reproduced in the final prelude. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestParent (digest)
open WhirHonestPhaseReplay (collect)
open WhirHonestQueryPhases (record initial read)
open WhirHonestQueryState (State collectState commit base packet)
open WhirHonestFixedSampling (bl dr)
open WhirHonestAdaptiveRisk (b d)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section



private theorem runCollect {A B : Type} (p : OracleProgram.Program A) (f : A → OracleProgram.Program B)
    (w : World) : answer (collect p f) w = (answer p w,answer (f (answer p w)) w) := by
  unfold answer collect
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  rfl

variable {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    (fields : Roots → Fields u.base.index u.base.k) (w : World)

/-- Both commitment passes start with the auxiliary row and a zero gate
placeholder. Only the two multiplicity rows can change between passes. -/
def Stable (l : Layout) :=
  ∀ j < (l.width 0).val, l.order 0 j = 0 ∨ l.order 0 j = 3

theorem stable (first : FirstOnly l) : Stable l :=
  fun j h => Or.inl (first j h)

open WhirHonestParent (before)
open WhirHonestSource (blocks)

private theorem unchanged (c : WhirLogSelection.Case) (a x y : WhirOtp.Memory) (first : Stable l) :
    digest aux l w c a x y = digest aux l w c a 0 0 := by
  have eq : (fun j (t : Fin (l.width 0).val) =>
      blocks aux.first.w (before a x y) aux.first.half (l.order 0 t.val) j) =
      (fun j (t : Fin (l.width 0).val) =>
      blocks aux.first.w (before a 0 0) aux.first.half (l.order 0 t.val) j) := by
    funext j t
    refine congrFun (WhirHonestParent.block_eq aux _ _ _ ?_) j
    rcases first _ t.isLt with h | h <;> rw [h] <;> rfl
  have trees : WhirHonestLayout.tree l w c.ctx (blocks aux.first.w (before a x y) aux.first.half) 0 =
      WhirHonestLayout.tree l w c.ctx (blocks aux.first.w (before a 0 0) aux.first.half) 0 := by
    unfold WhirHonestLayout.tree WhirHonestLayout.hash
    rw [eq]
  have same : WhirHonestParent.describe aux l w c (before a x y) 0 =
      WhirHonestParent.describe aux l w c (before a 0 0) 0 :=
    congrArg (fun t => WhirMultiProof.Descriptor.mk t (l.slot 0) (l.width 0)) trees
  simp only [digest,WhirHonestRound.commitments,same]

private theorem initialAt (p : OracleProgram.Program Digest)
    (f : Digest → WhirGroupSlots.Row → OracleProgram.Program Digest)
    {x : Digest} {n : ℕ} (ok : WhirHonestRootProgram.Computes w p x n) :
    answer (WhirHonestFourRoots.collect p f) w 0 = x := by
  unfold answer WhirHonestFourRoots.collect
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  exact ok.1

private theorem finalAt (p : OracleProgram.Program WhirHonestDrawRoots.Pair)
    (f : Digest → WhirGroupSlots.Row → OracleProgram.Program WhirHonestDrawRoots.Pair) :
    answer (WhirHonestDrawRoots.collect p f) w 0 = answer p w := by
  unfold answer WhirHonestDrawRoots.collect
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  rfl

private theorem projected {A : Type} (p : OracleProgram.Program A) (x : A)
    (f : A → Digest) (r : Digest)
    (h : (OracleProgram.run p (WhirSharedMachine.shared w)).run.1 = x) (e : f x = r) :
    f (answer p w) = r := (congrArg f h).trans e

private theorem firstDigest (ctx : Digest) (rows : WhirGroupSlots.Blocks)
    (later : Digest → WhirGroupSlots.Blocks) :
    answer (WhirHonestFourRoots.program l ctx rows later) w 0 =
      (WhirHonestRound.commitments w ctx (WhirHonestLayout.info l w ctx rows)).roots 0 := by
  exact initialAt w (WhirHonestRootSelector.Row.selector l ctx rows 0)
    (fun d => WhirHonestRootSelector.Row.selector l ctx (later d))
    (WhirHonestRootSelector.Row.exact_cost l ctx rows 0 w)

private theorem lastDigest (ctx : Digest) (rows : WhirGroupSlots.Blocks)
    (later : Digest → WhirGroupSlots.Row → OracleProgram.Program WhirHonestDrawRoots.Pair) :
    (answer (WhirHonestDrawRoots.collect (WhirHonestDrawRoots.one l ctx rows 0) later) w 0).2 =
      (WhirHonestRound.commitments w ctx (WhirHonestLayout.info l w ctx rows)).roots 0 := by
  rw [finalAt]
  exact projected w (WhirHonestDrawRoots.one l ctx rows 0) _ Prod.snd _
    (WhirHonestDrawRoots.row l ctx w rows 0).1 rfl

private theorem last (c : WhirLogSelection.Case) (a x y : WhirOtp.Memory) (first : Stable l) :
    (answer (WhirHonestDrawRoots.schedule l aux c a x y) w 0).2 = digest aux l w c a 0 0 := by
  exact (lastDigest l w c.ctx (blocks aux.first.w (before a x y) aux.first.half)
    (fun r => WhirHonestDrawRoots.one l c.ctx
      (blocks aux.first.w (WhirHonestTemplate.sources c r a x y) aux.first.half))).trans
    (unchanged aux l w c a x y first)

private theorem finalRoot (z : WhirHonestQuerySchedule.Job u × World) (first : Stable l) :
    (answer (commit u aux l z) w 0).2 = digest aux l w (compiled u) u.aux 0 0 := by
  let f := base u z
  let p := packet u z
  exact last aux l w (compiled (WhirHonestAdaptiveRisk.fixed f p)) f.aux
    (b f p) (d f p) first

def Same (p : OracleProgram.Program State) (v : World) :=
  let st := answer p v
  (st.2 0).2 = st.1.1 0

private theorem both (p : OracleProgram.Program Roots)
    (f : Roots → OracleProgram.Program (WhirHonestPhaseReplay.Log × WhirHonestPhaseReplay.Log))
    (g : WhirHonestQueryPhases.Prefix → OracleProgram.Program (WhirGroupSlots.Row → WhirHonestDrawRoots.Pair))
    (r : Digest) (hi : answer p w 0 = r) (lo : ∀ t, (answer (g t) w 0).2 = r) :
    Same (collect (collect p f) g) w := by
  unfold Same
  rw [runCollect,runCollect]
  exact (lo _).trans hi.symm

theorem consistentStable (first : Stable l) :
    Same (collectState u recipes space aux l fields) w := by
  refine both w (initial u recipes aux l)
    (fun rs => WhirHonestQueryPhases.trace u recipes space (WhirHonestQueryPhases.task u recipes fields rs))
    (fun t => commit u aux l (read u recipes space fields t)) (digest aux l w (compiled u) u.aux 0 0) ?_ ?_
  · exact firstDigest l w (compiled u).ctx (WhirHonestRootSchedule.initial aux u.aux)
      (WhirHonestRootSchedule.later aux (compiled u) u.aux (bl u recipes) (dr u recipes))
  · intro t
    exact finalRoot aux l u w (read u recipes space fields t) first

theorem consistent (first : FirstOnly l) :
    Same (collectState u recipes space aux l fields) w :=
  consistentStable aux l u recipes space fields w (stable l first)

open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptiveWire (pick select)
open WhirHonestAdaptiveReport (Prepared prepared)
open WhirLookupRegistration (Setup released)
open WhirForkExecution (split returned)
open WhirRootRegistration (root)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirAuxFork (Parent)

private def Starts {br ks : Setup} {index n m k : ℕ}
    (s : Selection br ks index n m k) (r : Digest) :=
  ∃ st msg, s.mode.initial = .pure (some (st,msg)) ∧ st.aux = r

private theorem accepted {br ks : Setup} {index n m k : ℕ} [NeZero k]
    {pr ctx : Digest} {q : ℕ} {prog : OracleProgram.Program (Option (WhirForkVerifier.Result k))}
    {s : Selection br ks index n m k} {a : Parent} {p : WhirForkVerifier.Wire k}
    {o : WhirForkVerifier.Output k} {r : Digest}
    (ok : Prepared pr ctx q prog s w a p o) (start : Starts s r) : root a = r := by
  obtain ⟨st,msg,h,rfl⟩ := start
  have boot := ok.1
  unfold WhirMultiplicity.prepare at boot
  obtain ⟨⟨par,body⟩,pass,ret⟩ := split boot
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned ret)
  have raw := (released pr s.fuel s.attempts br ks _ pass).2
  unfold WhirLookupRegistration.rawBefore at raw
  obtain ⟨⟨t,b⟩,init,rest⟩ := split raw
  rw [h] at init
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned init)
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned ret)
  rfl

variable (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

private theorem starts (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) :
    Starts (pick u posL posR z rs) (rs 0).2 :=
  ⟨_,_,rfl,rfl⟩

def Bound {br ks : Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program State)
    (choose : State → Selection br ks index n m k) (v : World) :=
  ∀ a p o, (history (step k) q (program pow18 pr ctx q pre choose) v).1 = .inr (some (a,p,o)) →
    root a = (answer pre v).1.1 0

private theorem atRoot {br ks : Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program State)
    (choose : State → Selection br ks index n m k)
    (start : ∀ st, Starts (choose st) (st.2 0).2)
    (eq : Same pre w) :
    Bound pow18 pr ctx q pre choose w := by
  intro a p o hit
  exact (accepted w (prepared pow18 pr ctx q pre choose hit) (start _)).trans eq

theorem ofSame (same : Same (collectState u recipes space aux l fields) w) :
    let _ := u.base.nz
    Bound u.base.pow18 u.base.d u.base.ctx u.base.budget (collectState u recipes space aux l fields)
      (select u recipes space fields posL posR) w := by
  intro inst
  exact atRoot w u.base.pow18 u.base.d u.base.ctx u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR)
    (fun st => starts u posL posR (read u recipes space fields st.1) st.2)
    same

theorem selected (first : FirstOnly l) :
    let _ := u.base.nz
    Bound u.base.pow18 u.base.d u.base.ctx u.base.budget (collectState u recipes space aux l fields)
      (select u recipes space fields posL posR) w :=
  ofSame aux l u recipes space fields w posL posR (consistent aux l u recipes space fields w first)

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot
