module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveVerifier

@[expose] public section
/-! Bind the two delta checks to the joint history before selecting any
prelude or stage registration. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveDelta
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude before branch source Agrees released verified)
open WhirLookupLayout (count)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirForkExecution (Passed returned)
open WhirMultiplicity (prepare Lookup Registration Balanced)
open WhirDeltaTransfer (Receipt)
open WhirDeltaGroups (Separated)
open WhirCacheAgreement (Commitments All)
open WhirBatchBridge (packet Data Mask)
open WhirSharedMachine (history)
open WhirMerkleCache (cache)
open WhirEtaBase (Extraction)
open WhirOodBinding (Config)
open WhirRepresentative (step)
noncomputable section

variable {n m k g : ℕ} [NeZero k] (pr ctx : Digest) (q : ℕ)
    (prog : OracleProgram.Program (Option (WhirForkVerifier.Result k)))
    (br ks : Setup) (index : ℕ) (cfg : Config 15 2 13 106 g)

def Tested (s : Setup) (j : Fin 4) (w : World) :=
  ∀ (c : Commitments) (a : Registration), c.ctx = ctx → a.count ≤ count s.keys →
    Receipt (step k) prog q pr index (source s pr) j w c a →
    ∀ late, All c late (cache (step k) prog q w) →
    ∀ (d : Data) b (m : Mask) (e : Extraction ((packet c late d b m).frame cfg)),
      Balanced a j (e.base 0) (e.base j) → Separated a j (e.base 0) (e.base j)

def Protected (w : World) :=
  WhirForkCache.Bound pr ctx (step k) prog q w ∧
  Tested pr ctx q prog index cfg br 1 w ∧ Tested pr ctx q prog index cfg ks 2 w

omit [NeZero k] in
theorem protect :
    ∃ exc : Set World, law exc ≤ WhirLookupGroups.extra q (count br.keys) (count ks.keys) ∧
      ∀ w ∉ exc, Protected pr ctx q prog br ks index cfg w := by
  obtain ⟨x,sx,hx⟩ := WhirForkCache.sound pr ctx (step k) prog q
  obtain ⟨y,sy,hy⟩ := WhirDeltaTransfer.protect (step k) prog q pr ctx index
  obtain ⟨b,sb,hb⟩ := WhirDeltaTransfer.charge (step k) prog q pr ctx index cfg
    (source br pr) 1 (count br.keys) (by decide)
  obtain ⟨l,sl,hl⟩ := WhirDeltaTransfer.charge (step k) prog q pr ctx index cfg
    (source ks pr) 2 (count ks.keys) (by decide)
  refine ⟨(x ∪ y) ∪ (b ∪ l),(measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add sx sy))
    ((measure_union_le _ _).trans (add_le_add sb sl))),?_⟩
  intro w out
  have bound := hy w (fun h => out (.inl (.inr h)))
  exact ⟨hx w (fun h => out (.inl (.inl h))),hb w (fun h => out (.inr (.inl h))) bound,
    hl w (fun h => out (.inr (.inr h))) bound⟩

variable (fuel attempts : ℕ) (mode : Prelude br ks index k) (spec : Parent → Lookup n m k)
    {u : World} {a : Parent} {p : Wire k} {o : Output k}

omit [NeZero k] in
theorem receipts (link : Agrees pr fuel attempts br ks mode spec)
    (head : Passed u (history (step k) q prog u).2
      (prepare spec (before pr fuel attempts br ks mode)) (a,p)) :
    let cm := WhirForkCache.commits ctx a
    (spec a).br.count ≤ count br.keys ∧ (spec a).ks.count ≤ count ks.keys ∧
    Receipt (step k) prog q pr index (source br pr) 1 u cm (spec a).br ∧
    Receipt (step k) prog q pr index (source ks pr) 2 u cm (spec a).ks := by
  obtain ⟨⟨pa,body⟩,h,last⟩ := WhirForkExecution.split head
  have eq := (Prod.mk.inj (returned last)).1
  subst pa
  obtain ⟨allow,h⟩ := released pr fuel attempts br ks mode h
  obtain ⟨⟨initial,l⟩,hi,h⟩ := WhirForkExecution.split h
  obtain ⟨⟨x,v⟩,hx,h⟩ := WhirForkExecution.split h
  obtain ⟨r,hr,h⟩ := WhirForkExecution.split h
  obtain ⟨⟨y,z⟩,hy,h⟩ := WhirForkExecution.split h
  obtain ⟨o',ho,h⟩ := WhirForkExecution.split h
  have ha := (Prod.mk.inj (returned h)).1
  obtain ⟨ex,ey⟩ := link _ allow _ _ _ _ _ _ _ hi hx hr hy ho
  let cm := WhirForkCache.commits ctx a
  have left := verified br pr fuel attempts (j := 1) (c := cm) (by unfold cm; rw [← ha]; rfl)
    (by unfold cm; rw [← ha]; rfl) hx
  have right := verified ks pr fuel attempts (j := 2) (c := cm) (by unfold cm; rw [← ha]; rfl)
    (by unfold cm; rw [← ha]; rfl) hy
  have eb : (spec a).br = x := ha ▸ ex
  have ek : (spec a).ks = y := ha ▸ ey
  refine ⟨?_,?_,?_,?_⟩
  · rw [eb]; exact left.2.1.le
  · rw [ek]; exact right.2.1.le
  · rw [eb]
    have recpt := left.1
    rw [show (branch br initial l).parent.early.length = index from initial.atIndex] at recpt
    exact recpt
  · rw [ek]
    have recpt := right.1
    rw [show (branch ks initial r).parent.early.length = index from initial.atIndex] at recpt
    exact recpt

open WhirMultiplicity (publicData)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)

theorem held (bound : WhirForkCache.Bound pr ctx (step k) prog q u)
    (pass : Passed u (history (step k) q prog u).2
      (WhirForkVerifier.verify pr (publicData ctx spec) a p fuel) o) :
    All (WhirForkCache.commits ctx a) (oldAt (step k) prog q pr etaTag o.preEta u)
      (cache (step k) prog q u) := by
  obtain ⟨h⟩ := WhirForkVerifier.replay pr (publicData ctx spec) a p (step k) prog q pass
  have pref : (WhirAuxFork.child pr a u).input <+: h.path.c ++ h.path.later := by
    rw [← h.initial]
    exact (List.prefix_append _ _).trans ((WhirGateLoop.receipt h.path.first).2.trans
      ((List.prefix_append _ _).trans ((WhirGateLoop.receipt h.path.second).2.trans
        ((List.prefix_append _ _).trans ((WhirGateLoop.receipt h.path.third).2.trans
          (List.prefix_append _ _))))))
  rw [← h.key]
  exact (bound a h.forked _ _ _ _ pref h.path.fourth).2

open WhirForkVerifier (stage inst)
open WhirSharedPath (pack)
open WhirEtaBase (cross)

theorem separate (link : Agrees pr fuel attempts br ks mode spec)
    (safe : Protected pr ctx q prog br ks index cfg u)
    (head : Passed u (history (step k) q prog u).2
      (prepare spec (before pr fuel attempts br ks mode)) (a,p))
    (pass : Passed u (history (step k) q prog u).2
      (WhirForkVerifier.verify pr (publicData ctx spec) a p fuel) o) :
    let pub := publicData ctx spec
    let old := oldAt (step k) prog q pr etaTag o.preEta u
    let d := stage pub a p o.batch o.lin o.fold
    let i := inst pub a p d o.beta
    let P := pack i old d o.beta
    ∀ e : Extraction (P.frame cfg),
      (cross e P.weights P.sent).actual = P.sent →
      (∀ j, ((WhirMultiplicity.circuit (spec a)).equations j).value (e.base 0) (e.base 3) = 0) →
      Separated (spec a).br 1 (e.base 0) (e.base 1) ∧
      Separated (spec a).ks 2 (e.base 0) (e.base 2) := by
  intro pub old d i P e eq zero
  obtain ⟨nb,nk,rb,rk⟩ := receipts pr ctx q prog br ks index fuel attempts mode spec link head
  have rows := held pr ctx q prog fuel spec safe.1 pass
  have mult := WhirMultiplicity.linked spec _ head
  obtain ⟨l,r⟩ := WhirMultiplicity.diagonals ctx spec a p o e.base mult eq zero
  let mask := WhirAuxMask.frozenMask old p.root (WhirMultiProof.extValue p.mask)
  exact ⟨safe.2.1 i.commitments _ rfl nb rb old rows d o.beta mask e l,
    safe.2.2 i.commitments _ rfl nk rk old rows d o.beta mask e r⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveDelta
