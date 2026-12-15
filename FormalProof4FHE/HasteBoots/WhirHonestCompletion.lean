module
public import FormalProof4FHE.HasteBoots.WhirHonestProver

@[expose] public section
/-! Exact completion conditions for the composed generator. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletion
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirForkVerifier (Wire stage inst)
open WhirAuxFork (Parent child)
open WhirAuxWire (multFrame crossFrame)
open WhirAuxBatch (linTag foldTag betaTag)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (suffix)
open WhirForkExecution (scalar)
open WhirMultiplicity (Lookup circuit publicData)
open WhirHonestWire (wire)
open WhirGoldFour (K)
open WhirHonestMasked (generate update counted count)
open WhirHonestPrepare (Roots prepared)
open WhirHonestPrefix (follow begin_eq final_draw)
open WhirGroundQueries (answer)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pr ctx : Digest) (spec : Parent → Lookup n m k)
    (p : Parent) (a b d : Memory) (seed : Wire k) (fuel : ℕ)
    (w : World) (omega : K) (v : ℕ → K)

def Ready :=
  let l := spec p
  let pub := publicData ctx spec
  ∃ lin, answer (scalar pr fuel linTag ((child pr p w).input ++ multFrame l.claims)) w = some lin ∧
  ∃ checked, answer (WhirHonestGate.generate pr fuel (circuit l) a lin.2 lin.1) w = some checked ∧
  ∃ fold, answer (scalar pr fuel foldTag checked.1) w = some fold ∧
  let t := checked.2
  let f := wire l a b d lin.2 t.rs t.rho t.zs fold.2 seed
  ∃ beta, answer (scalar pr fuel betaTag (fold.1 ++ crossFrame f.cross)) w = some beta ∧
  let data := stage pub p f t lin.2 fold.2
  let out := wire l a b d lin.2 t.rs t.rho t.zs fold.2 (update ctx seed w omega v data beta.2)
  ∃ tab, (WhirGroupSlots.Accepted seed.groups tab ∧
    Roots w seed.groups (WhirForkCache.commits ctx p)) ∧
    ¬ WhirGateFailure.Exhausted pr fuel w etaTag
      (beta.1 ++ suffix (inst pub p out data beta.2))

theorem ready :
    answer (generate pr ctx spec p a b d seed fuel w omega v) w ≠ none ↔
      Ready pr ctx spec p a b d seed fuel w omega v := by
  unfold generate Ready
  rw [follow,begin_eq]
  simp only [Option.some.injEq,exists_eq_left']
  iterate 4
    rw [follow]
    apply exists_congr
    intro
    apply and_congr Iff.rfl
  rw [follow]
  apply exists_congr
  intro tab
  rw [prepared,final_draw,Ne,WhirGateFailure.exhausted]
  refine and_congr ?_ Iff.rfl
  change (WhirGroupSlots.Accepted seed.groups tab ∧
    (List.replicate (count seed.groups) ([] : List Digest)).length = tab.keys.length ∧ _) ↔ _
  rw [List.length_replicate]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,counted _ _ h.1,h.2⟩⟩

open WhirLogSelection (Case)
open WhirOodBinding (Auxiliary)
open WhirHonestProver (throughEta start)
open WhirHonestChain (Nonces)
open WhirHonestCompiled (spec)

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Case)
    (s : Wire c.k) (ns : Nonces)

def Available :=
  let _ := c.nz
  Ready c.d c.ctx (WhirHonestCompiled.spec c) p a b d s c.fuel w aux.first.w v ∧
    ∀ fo, answer (throughEta aux w c p a b d s v) w = some fo →
      ¬ WhirHonestFailure.Rejected aux w (start c p a b d v fo.1 fo.2) ns

theorem available :
    WhirHonestProver.generate aux w c p a b d s v ns ≠ none ↔
      Available p a b d w v aux c s ns := by
  let _ := c.nz
  simp only [Available,← ready]
  change _ ↔ answer (throughEta aux w c p a b d s v) w ≠ none ∧ _
  unfold WhirHonestProver.generate
  cases hp : answer (throughEta aux w c p a b d s v) w with
  | none => simp
  | some fo =>
    rw [Option.bind_some]
    simp only [← WhirHonestFailure.rejected,Option.some.injEq,forall_eq']
    cases WhirHonestChain.build aux w (start c p a b d v fo.1 fo.2) ns <;> simp

open WhirPbsAssignment (Assignment request pads)
open WhirPbsCase (build)
open WhirPbsTransfer (Separate original)
open WhirPbsRelation (result)
open WhirHonestStatement (Lookups)
open WhirHonestProver (Committed)
open WhirHonestInstall (Accepted)

def Complete :=
  let _ := c.nz
  ∃ f o tr, WhirHonestProver.generate aux w c p a b d s v ns = some (f,o,tr) ∧
    WhirStatement.holds c p o ∧
    Accepted c.d (publicData c.ctx (WhirHonestCompiled.spec c)) p f o c.fuel w
      (WhirLifetimeSearch.path (throughEta aux w c p a b d s v) w) aux f.proof tr

theorem compiled (u : Assignment) (parent : Parent) (br ks : Memory) (seedWire : Wire u.base.k)
    (readyRun : Available parent (pads u parent) br ks w v aux (build (request u)) seedWire ns)
    (bound : Committed aux w (build (request u)) parent (pads u parent) br ks seedWire)
    (sep : Separate u parent) {mem : Memory}
    (base : WhirRadixRows.Valid (original u parent) (pads u parent) mem)
    (right : u.claim.output = result u.claim)
    (lookup : Lookups (build (request u)) parent (pads u parent) br ks) :
    Complete parent (pads u parent) br ks w v aux (build (request u)) seedWire ns := by
  obtain ⟨⟨f,o,tr⟩,gen⟩ := Option.ne_none_iff_exists'.mp
    ((available parent (pads u parent) br ks w v aux (build (request u)) seedWire ns).mpr readyRun)
  exact ⟨f,o,tr,gen,WhirHonestProver.accepted aux w (build (request u)) parent
    (pads u parent) br ks seedWire v ns bound
    ((WhirPbsTransfer.compiled u parent sep base).mpr right) lookup f o tr gen⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletion
