module
public import FormalProof4FHE.HasteBoots.WhirGkrTree

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrTrials
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory Finset
open WhirSharedMachine (history shared)
open WhirGamma (completed completed_observed)
open WhirParameters (goldExt4Size)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGkrExecution (muTag alphaTag rhoTag Wires Trace Observed draws)
open WhirGkrRewind (Level tree Clean sent truth muBad alphaBad rhoBad report foldedAt)
open WhirGkrLayout (Chain Index)
open WhirLookupRegistration (Setup)
open WhirOtp (Memory)
open scoped Classical
noncomputable section

/-- A list of possible cancellation sets for one transcript prefix. -/
structure Test (d : ℕ) where
  bad : K → Prop
  small : (univ.filter bad).card ≤ d

variable {b d : ℕ} {S R : Type} (run : S → OracleMachine.Command S R) (start : S)
    (pr : Digest) (q : ℕ)

def anyBad (xs : Fin b → Test d) (x : K) := ∃ i, (xs i).bad x

theorem union {F : Type} [Fintype F] (xs : Fin b → F → Prop)
    (le : ∀ i, (univ.filter (xs i)).card ≤ d)
    (p : F → Prop) [DecidablePred p] (imp : ∀ x, p x → ∃ i, xs i x) :
    (univ.filter p).card ≤ b*d := by
  let part := fun i => univ.filter (xs i)
  have sub : univ.filter p ⊆ univ.biUnion part := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨i,hi⟩ := imp x hx.2
    rw [mem_biUnion]
    refine ⟨i,mem_univ _,?_⟩
    unfold part
    rw [mem_filter]
    exact ⟨hx.1,hi⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (s := univ) fun i => fun _ => le i).trans (by simp)

theorem count (xs : Fin b → Test d) :
    (univ.filter (anyBad xs)).card ≤ b*d :=
  union (fun i => (xs i).bad) (fun i => (xs i).small) (anyBad xs) (fun _ h => h)

structure Reader (pr : Digest) (tag : Input) (b d : ℕ) where
  read : ℕ → Input → World → Execution (Fin b → Test d)
  replay : ∀ f pre, Replayable (read f pre)
  safe : ∀ f pre w, CausalStreamExposure.seen (read f pre w).run.2
    (WhirRowSearch.streamKey pr tag pre) = false

variable {tag : Input}
def Covers (r : Reader pr tag b d) (w : World) (pre : Input) (bad : K → Prop) :=
  ∃ xs, (∃ n, ∀ f ≥ n, (r.read f pre w).run.1 = xs) ∧
    ∃ i, (xs i).bad = bad

def Safe (r : Reader pr tag b d) (w : World) :=
  ∀ pre post x, completed pr tag pre post x (shared w) (history run q start w).2 →
    ∀ bad, Covers pr r w pre bad → ¬ bad x

def cost (q b d : ℕ) := (q : ENNReal) * (((b*d : ℕ) : ENNReal) / goldExt4Size)

theorem trials (r : Reader pr tag b d) :
    ∃ exc : Set World, law exc ≤ cost q b d ∧ ∀ w ∉ exc, Safe run start pr q r w := by
  obtain ⟨exc,size,ok⟩ := WhirGamma.trials run start pr q tag r.read r.replay r.safe
    (fun _ => anyBad) (b*d) (fun _ => count)
  refine ⟨exc,size,?_⟩
  rintro w out pre post x done bad ⟨xs,st,i,rfl⟩ hx
  exact ok w out pre x (completed_observed run start pr q done) xs st ⟨i,hx⟩


structure Plan (pr : Digest) (b d : ℕ) where
  mu : Reader pr muTag b 1
  alpha : Reader pr alphaTag b d
  rho : Reader pr rhoTag b 3

variable (p : Plan pr b d) (w : World) {s : Setup} {n m : ℕ} (c : Chain s n m)
    (a : Memory) (leaf : Level s (s.layers+1))

def muTest (k : ℕ) (h : k ≤ s.layers) : Test 1 :=
  ⟨muBad (sent c a k h) (truth c k h (tree leaf k h)), WhirGkrRewind.mu_count _ _⟩

def alphaTest (bound : WhirLookupLayout.slots s.keys * 2 ≤ d) (j : Index s) : Test d :=
  ⟨alphaBad (report c a j.val j.isLt.le) (foldedAt c j.val j.isLt.le (tree leaf j.val j.isLt.le)),
    (WhirGkrRewind.alpha_count _ _).trans bound⟩

def rhoTest (j : Index s) (l : Fin (j.val+1)) : Test 3 :=
  ⟨rhoBad c j a (tree leaf (j.val+1) j.isLt) l,WhirGkrRewind.rho_count _ _ _ _ _⟩

def Listed (r : Reader pr tag b d) (pre : Input) (t : Test d) :=
  ∃ xs, (∃ n, ∀ f ≥ n, (r.read f pre w).run.1 = xs) ∧ ∃ i, xs i = t

theorem listed (r : Reader pr tag b d) (pre : Input) (t : Test d)
    (h : Listed pr w r pre t) : Covers pr r w pre t.bad := by
  obtain ⟨xs,st,i,rfl⟩ := h
  exact ⟨xs,st,i,rfl⟩

variable (wire : Wires s)
def Ready (log : List Observation) (pre post : Input) :=
  ∃ bound : WhirLookupLayout.slots s.keys * 2 ≤ d,
    Listed pr w p.mu pre (muTest c a leaf 0 (Nat.zero_le _)) ∧
    ∀ (j : Index s) u v states, pre <+: u → v <+: post →
      Trace pr wire j w log u v (c.layers j) states →
      Listed pr w p.alpha u (alphaTest c a leaf bound j) ∧
      Listed pr w p.mu (states (j.val+1) ++ WhirGkrExecution.frame wire j)
        (muTest c a leaf (j.val+1) j.isLt) ∧
      ∀ l : Fin (j.val+1), Listed pr w p.rho (states l.val ++ (WhirGkrExecution.step wire j l).extra)
        (rhoTest c a leaf j l)

def Protected :=
  Safe run start pr q p.mu w ∧ Safe run start pr q p.alpha w ∧ Safe run start pr q p.rho w

def risk (q b d : ℕ) := cost q b 1 + (cost q b d + cost q b 3)

theorem protect :
    ∃ exc : Set World, law exc ≤ risk q b d ∧ ∀ u ∉ exc, Protected run start pr q p u := by
  obtain ⟨e,se,fe⟩ := trials run start pr q p.mu
  obtain ⟨x,sx,fx⟩ := trials run start pr q p.alpha
  obtain ⟨y,sy,fy⟩ := trials run start pr q p.rho
  refine ⟨e ∪ (x ∪ y),(measure_union_le _ _).trans (add_le_add se
    ((measure_union_le _ _).trans (add_le_add sx sy))),?_⟩
  intro u h
  exact ⟨fe u (fun i => h (.inl i)),fx u (fun i => h (.inr (.inl i))),
    fy u (fun i => h (.inr (.inr i)))⟩


open WhirGateLoop (receipt)
open WhirForkExecution (Passed)
open WhirGkrExecution (execute executed)

theorem clean (safe : Protected run start pr q p w) (fuel : ℕ) (pre post : Input)
    (ok : Passed w (history run q start w).2 (execute pr fuel wire pre) (post,draws c))
    (ready : Ready pr p w c a leaf wire (history run q start w).2 pre post) :
    Clean c a leaf := by
  obtain ⟨_,xs,ys,obs⟩ := executed pr fuel wire ok
  obtain ⟨bound,first,all⟩ := ready
  have sub : pre <+: ys :=
    (receipt obs.first).2.trans ((List.prefix_append _ _).trans (receipt obs.zk).2)
  constructor
  · intro k h
    cases k with
    | zero => exact safe.1 _ _ _ obs.first _ (listed _ _ _ _ _ first)
    | succ k =>
      let j : Index s := ⟨k,h⟩
      obtain ⟨u,v,states,hu,hv,t⟩ := obs.layers j
      have cover := (all j u v states (sub.trans hu) hv t).2.1
      exact safe.1 _ _ _ t.fold _ (listed _ _ _ _ _ cover)
  · intro j
    obtain ⟨u,v,states,hu,hv,t⟩ := obs.layers j
    have cover := (all j u v states (sub.trans hu) hv t).1
    exact safe.2.1 _ _ _ t.alpha _ (listed _ _ _ _ _ cover)
  · intro j l
    obtain ⟨u,v,states,hu,hv,t⟩ := obs.layers j
    have cover := (all j u v states (sub.trans hu) hv t).2.2 l
    exact safe.2.2 _ _ _ (t.draws l) _ (listed _ _ _ _ _ cover)

open WhirTerminalWire (Recorded Message)
open WhirGkrTerminal (Data)
open WhirLiftSource (Lift Rep entry)
open WhirLiftPhysical (Physical tables folded)
open WhirGkrTree (Reduction Identity)

variable (data : Data s) (msg : Message data) (z : Lift c data) (v : Physical c data z)
    (fuel : ℕ)

def Covered (log : List Observation) :=
  ∀ first mid, let pre := first ++ WhirLookupTop.frame c.stage.top
    Passed w log (execute pr fuel msg.layers pre) (mid,draws c) →
      Ready pr p w c a (WhirGkrTree.leaf c data (tables c data z v)) msg.layers log pre mid

theorem reduce (aux : Memory) (safe : Protected run start pr q p w)
    (seen : Recorded data msg pr fuel w (history run q start w).2 c)
    (reduction : Reduction c data a z aux)
    (cover : Covered pr p w c a data msg z v fuel (history run q start w).2)
    (wrong : ¬ Identity c data (tables c data z v) a aux) :
    ∃ i : Rep data, ∃ j : Fin (z.count i), ∃ lane,
      folded c data z v i j lane ≠ WhirPulled.clear (entry (z.rows i) j) a lane := by
  obtain ⟨first,mid,_,ok,_⟩ := seen
  exact (reduction v wrong).resolve_left (not_not.mpr
    (clean run start pr q p w c a _ msg.layers safe fuel _ mid ok (cover first mid ok)))


def PhysicalError (aux : Memory) (log : List Observation) :=
  ∀ u : Physical c data z, Covered pr p w c a data msg z u fuel log →
    ¬ Identity c data (tables c data z u) a aux →
    ∃ i : Rep data, ∃ j : Fin (z.count i), ∃ lane,
      folded c data z u i j lane ≠ WhirPulled.clear (entry (z.rows i) j) a lane

end
noncomputable section
variable {n m k b : ℕ}
variable {br ks : Setup}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Link design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude before)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check)
open WhirMultiplicity (prepare publicData circuit)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (stages : WhirAuxFork.Parent → Stage br ks n m k)
variable (ctx : Digest)
variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
omit [NeZero k] in
theorem limit (t : WhirTopCircuit.Design br ks n m k) :
    WhirLookupLayout.slots br.keys * 2 + WhirLookupLayout.slots ks.keys * 2 ≤ 1638 := by
  have small : 2^k ≤ 2^12 := Nat.pow_le_pow_right (by decide) (WhirGateLayout.rounds t.template.capacity)
  have cap := t.template.padded
  have bound := t.right.loc.gates
  have order := t.gates
  omega

theorem machine (readers : Plan pr b 1638) (link : Link pr fuel attempts mode (jobs stages))
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) + risk q b 1638 ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let program := pipeline pr pub (prepare (registered (design (jobs stages))) (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        Seen pr fuel w (history machineStep q program w).2 (jobs stages a) ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design (jobs stages) a).left ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design (jobs stages) a).right ∧
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered (design (jobs stages)) a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered (design (jobs stages)) a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design (jobs stages) a) (e.base 0) (e.base 1) (e.base 2) ∧
          Valid (design (jobs stages) a).left (jobs stages a).layout.left.data (e.base 0) ∧
          Valid (design (jobs stages) a).right (jobs stages a).layout.right.data (e.base 0) ∧
          Sound (stages a) (e.base 0) ∧
          PhysicalError pr readers w _ (e.base 0) _ (stages a).job.left (stages a).left
            fuel (e.base 1) (history machineStep q program w).2 ∧
          PhysicalError pr readers w _ (e.base 0) _ (stages a).job.right (stages a).right
            fuel (e.base 2) (history machineStep q program w).2 := by
  let pub := publicData ctx (registered (design (jobs stages)))
  let program := pipeline pr pub (prepare (registered (design (jobs stages))) (before pr fuel attempts br ks mode)) fuel after
  let machineStep := @OracleProgramMachine.step (Option (Result k))
  obtain ⟨exc,size,good⟩ := WhirGkrTree.machine pr fuel attempts mode stages ctx q after
    (WhirTerminalMachine.of_link _ _ _ _ _ link) markers cfg hq
  obtain ⟨rare,small,safe⟩ := protect machineStep program pr q readers
  refine ⟨exc ∪ rare,(measure_union_le _ _).trans (add_le_add size small),?_⟩
  intro u out par p o pubData prog st done old data i circ aux P run
  have clean := safe u (fun h => out (.inr h))
  obtain ⟨seen,l,r,metadata,e,cross',term,zero,ok,left,right,verified,bl,kl,sound,br',ks'⟩ :=
    good u (fun h => out (.inl h)) par p o done run
  refine ⟨seen,l,r,metadata,e,cross',term,zero,ok,left,right,verified,bl,kl,sound,?_,?_⟩
  · exact fun v => reduce machineStep program pr q readers u _ _ _ (stages par).job.left
      (stages par).left v fuel _ clean seen.1 br'
  · exact fun v => reduce machineStep program pr q readers u _ _ _ (stages par).job.right
      (stages par).right v fuel _ clean seen.2 ks'

end
end FormalProof4FHE.HasteBoots.WhirGkrTrials
