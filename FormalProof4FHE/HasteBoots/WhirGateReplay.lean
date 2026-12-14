module
public import FormalProof4FHE.HasteBoots.WhirGateTransfer

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGateReplay
open WhirGoldFour (K)
open WhirGateTransfer WhirGateLayout WhirGateSteps WhirPriorScalars
open WhirGamma WhirRowReplay WhirSharedMachine
open WhirStageReplay (Schedule)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
noncomputable section

variable {r n m k : ℕ} (profile : Digest)

def rhoTag := utf8 "AuxZkBatch gate zerocheck rho"

structure Layout (r n m k : ℕ) where
  rs : Fin k → Fin r
  zs : Fin k → Fin r
  rho : Fin r
  circuit : Input → View r → Circuit n m k
  index : ℕ → Fin k
  msg : Input → Msg

variable (s : Schedule r n) (d : Layout r n m k)

def read : Reader n m k r where
  plan := s.plan
  roots := fun pre => s.roots (pre.take s.L)
  read := fun pre v =>
    ⟨d.circuit (pre.take s.L) (back profile s.plan s.L v),d.index pre.length,
     fun i => v (d.rs i),fun i => v (d.zs i),v d.rho,d.msg pre⟩

variable {u : World} {log : List Observation} {whole : Input} {v : View r}

def Seen (u : World) (log : List Observation) (whole : Input) (j : Fin r) (tag : Input) (x : K) :=
  (s.plan j).tag = tag ∧ stop profile (s.plan j) ≤ whole.length ∧
    ∃ post, completed profile tag (whole.take (s.plan j).pos) post x (shared u) log

theorem same {j : Fin r} {tag : Input} {x : K}
    (ready : Ready profile whole s.plan u v) (obs : Seen profile s u log whole j tag x) :
    v j = x := by
  obtain ⟨ht,le,post,f,st,done,hx,_⟩ := obs
  have sample := ready j
  rw [ite_eq_left le,ht] at sample
  obtain ⟨g,other,tr,done',eq⟩ := sample
  have h := collect_done profile tag (max f g) (le_max_left f g) done
  have h' := collect_done profile tag (max f g) (le_max_right f g)
    (pre := whole.take (s.plan j).pos) (tr := tr) done'
  rw [h] at h'
  subst other
  exact eq.trans hx.symm

theorem back_back (v : View r) {x y : ℕ} (le : x ≤ y) :
    back profile s.plan x (back profile s.plan y v) = back profile s.plan x v := by
  funext j
  simp only [back]
  split
  · rename_i h
    exact ite_eq_left (h.trans le)
  · rfl


structure Ordered (u : World) (log : List Observation) (whole : Input)
    (t : Round k) (p : Fin k → Msg) : Prop where
  first : ∀ i, s.L ≤ (s.plan (d.rs i)).pos
  rx : ∀ i, Seen profile s u log whole (d.rs i) rTag (t.r i)
  scale : Seen profile s u log whole d.rho rhoTag t.rho
  zx : ∀ i, Seen profile s u log whole (d.zs i) zTag (t.z i)
  rOrder : ∀ i j, j < i → stop profile (s.plan (d.rs j)) ≤ (s.plan (d.rs i)).pos
  rEnd : ∀ j, stop profile (s.plan (d.rs j)) ≤ (s.plan d.rho).pos
  zStart : ∀ i, stop profile (s.plan d.rho) ≤ (s.plan (d.zs i)).pos
  zOrder : ∀ i j, j < i → stop profile (s.plan (d.zs j)) ≤ (s.plan (d.zs i)).pos
  rIndex : ∀ i, d.index ((s.plan (d.rs i)).pos) = i
  zIndex : ∀ i, d.index ((s.plan (d.zs i)).pos) = i
  message : ∀ i, d.msg (whole.take ((s.plan (d.zs i)).pos)) = p i

theorem replay {t : Round k} {p : Fin k → Msg}
    (ready : Ready profile whole s.plan u v) (run : Ordered profile s d u log whole t p) :
    Receipts profile (read profile s d) u log (s.roots (whole.take s.L))
      (d.circuit (whole.take s.L) (back profile s.plan s.L v)) t p := by
  have small (j : Fin r) : (s.plan j).pos ≤ stop profile (s.plan j) := Nat.le_add_right _ _
  have late (i j : Fin k) : stop profile (s.plan (d.rs j)) ≤ (s.plan (d.zs i)).pos :=
    (run.rEnd j).trans ((small _).trans (run.zStart i))
  constructor
  · intro i
    obtain ⟨_,le,post,done⟩ := run.rx i
    have len := (small _).trans le
    refine ⟨_,post,_,done,truncate profile ready _ len,?_⟩
    simp only [read,List.take_take,min_eq_left (run.first i),List.length_take,min_eq_left len,
      back_back profile s v (run.first i),run.rIndex i,true_and]
    intro j hj
    change back profile s.plan (s.plan (d.rs i)).pos v (d.rs j) = t.r j
    rw [back,ite_eq_left (run.rOrder i j hj)]
    exact same profile s ready (run.rx j)
  · intro i
    obtain ⟨_,le,post,done⟩ := run.zx i
    have len := (small _).trans le
    have first := (run.first i).trans ((small _).trans (late i i))
    refine ⟨_,post,_,done,truncate profile ready _ len,?_⟩
    simp only [read,List.take_take,min_eq_left first,List.length_take,min_eq_left len,
      back_back profile s v first,run.zIndex i,run.message i,true_and]
    refine ⟨?_,?_,?_⟩
    · funext j
      rw [back,ite_eq_left (late i j)]
      exact same profile s ready (run.rx j)
    · rw [back,ite_eq_left (run.zStart i)]
      exact same profile s ready run.scale
    · intro j hj
      change back profile s.plan (s.plan (d.zs i)).pos v (d.zs j) = t.z j
      rw [back,ite_eq_left (run.zOrder i j hj)]
      exact same profile s ready (run.zx j)

open WhirGateCubic (Correct)
open WhirSharedSumcheck (State etaTag)
open WhirCacheAgreement (oldAt)
open WhirOodBinding (Auxiliary Chain)
open WhirBatchBridge (Mask packet)
open WhirEtaBase (Extraction cross)
open WhirMultiProof (Cache mixed)
open WhirStageReplay (Trace values ve earlyView midView)
open MeasureTheory

def schedule : Schedule r n := { s with book := fun pre v => book (d.circuit pre v) }

variable {g : ℕ} {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (mask : Input → Cache → View (r+3) → Mask)

theorem sound (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ budget q n ∧ ∀ u ∉ exc,
      WhirAuthenticatedChain.All step start q slots u ∧
      ∀ (tr : Trace profile u (history step q start u).2 s.L s.B s.C) (v : View r),
        let pe := tr.c ++ tr.gap''
        let old := oldAt step start q profile etaTag pe u
        let p := packet (s.roots tr.p) old (values profile (schedule s d) tr v) tr.beta (mask pe old (ve profile s tr v))
        let c := d.circuit tr.p (earlyView profile s v)
        ∀ (t : Round k) (msgs : Fin k → Msg) (claims : ℕ → K),
        Ready profile pe s.plan u v →
        s.last (tr.a ++ tr.gap) tr.z (midView profile s v) = terminal c t →
        t.rho ≠ 0 → Recurrence t msgs claims →
        Ordered profile s d u (history step q start u).2 pe t msgs →
        WhirCacheAgreement.All (s.roots tr.p) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims tr.eta →
          Chain step start q aux u ⟨aux.first.src (mixed p.base p.mask p.ctx tr.eta),state⟩ →
          ∃ ext : Extraction (p.frame aux.first.toConfig),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c t).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by
  obtain ⟨e,se,he⟩ := WhirGateTransfer.sound profile (read profile s d) step start q
    (schedule s d) mask aux slots hq threshold
  refine ⟨e,se,?_⟩
  intro u out
  obtain ⟨auth,h⟩ := he u out
  refine ⟨auth,?_⟩
  intro tr v pe old p c t msgs claims ready endEq nz run ordered
  have recs := replay profile s d ready ordered
  have stage := WhirStageReplay.replay profile s tr v ready
  have lb : s.L ≤ s.B := by
    have le := (WhirStageReplay.shape profile tr.lin tr.gap).1
    have h1 := tr.lp
    have h2 := tr.lm
    rw [List.length_append] at h2
    omega
  have bc : s.B ≤ s.C := by
    have le := (WhirStageReplay.shape profile tr.fold tr.gap').1
    have h1 := tr.lm
    have h2 := tr.lb
    rw [List.length_append] at h2
    omega
  have eq : earlyView profile s v = back profile s.plan s.L v := by
    rw [earlyView,midView,back_back profile s _ lb,back_back profile s _ (lb.trans bc)]
  have full : pe.take s.L = tr.p := stage.full
  rw [full,← eq] at recs
  exact h tr v c t msgs claims ready rfl endEq nz run recs

end
end FormalProof4FHE.HasteBoots.WhirGateReplay
