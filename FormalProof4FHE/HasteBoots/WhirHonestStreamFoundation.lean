module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamCircuit

@[expose] public section
/-! Keep a single witness for the first four conjuncts of the statement through case selection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFoundation
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirLogSelection (Case)
open WhirHonestStreamProfile (Profile Choice profile window passed)
open WhirHonestStreamCircuit (valid price simultaneous)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestOuterRun (core)
open WhirHonestStreamCache (keys packed)
open WhirHonestStreamCases (localReplay)
open WhirHonestLocalScope (clean)
open WhirLifetimeSearch (path)
open WhirTerminalMachine (design Logged)
open WhirGkrCircuit (registered Verified)
open WhirLiftTerminal (jobs)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open scoped Classical
noncomputable section

def foundation (c : Case) (a : WhirAuxFork.Parent) (o : WhirForkVerifier.Output c.k) :=
  let _ := c.nz
  let job := jobs (WhirStageReader.stages c.l c.z (WhirRootRegistration.packets c.reg))
  let z := WhirMultiplicity.circuit (registered (design job) a)
  ∃ base : Fin 4 → WhirOtp.Memory,
    ((WhirGateLayout.terminal z (WhirGateLoop.result o.batch)).bind (base 0) (base 3)).Consistent ∧
    (∀ j, (z.equations j).value (base 0) (base 3) = 0) ∧
    WhirGateCubic.Correct z (base 0) (base 3) ∧
    Verified (design job a) (base 0) (base 1) (base 2)

def failure (c : Case) : Set World := {w | ∃ a p o,
  value (WhirStatement.verifier c) w = some (a,p,o) ∧ ¬ foundation c a o}

theorem subset (c : Case) : failure c ⊆ WhirStatement.violation c := by
  rintro w ⟨a,p,o,h,no⟩
  refine ⟨a,p,o,h,?_⟩
  rintro ⟨base,terminal,zero,gates,v,_⟩
  exact no ⟨base,terminal,zero,gates,v⟩

private def Covers (r : Profile) (c : Case) (s : Choice r) :=
  let _ := r.nz
  ∀ w ∈ failure c,
    cost (core r.pow18 r.d r.ctx (window r.n) s) w ≤ c.budget ∧
    Logged r.d s.fuel s.attempts s.mode (jobs s.stages) ∧
    ∃ a p o, (history (step r.k) (window r.n) (core r.pow18 r.d r.ctx (window r.n) s) w).1 =
      .inr (some (a,p,o)) ∧ ¬ valid s a o

private theorem cover (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) :
    Covers (profile c) c (WhirHonestAdaptiveWire.wire c hl hr) := by
  let _ := c.nz
  rintro w ⟨a,p,o,hit,wrong⟩
  obtain ⟨_,le,ok⟩ := passed c w (a,p,o) hit
  have h := WhirHonestOuterRun.accepted c hl hr w (a,p,o) ok
  rw [WhirPrefixCongruence.done,WhirHonestOuterRun.reindex _ _ _ _ (window c.n)] at h
  refine ⟨h.1,WhirHonestAdaptiveWire.logged c hl hr,a,p,o,?_,wrong⟩
  rw [WhirPrefixCongruence.done]
  exact ⟨h.1.trans le,h.2⟩

private theorem existsChoice (r : Profile) (c : Case) (eq : profile c = r)
    (w : World) (h : w ∈ failure c) : ∃ s : Choice r, Covers r c s := by
  subst r
  let _ := c.nz
  obtain ⟨a,p,o,hit,_⟩ := h
  have ok := (passed c w (a,p,o) hit).2.2
  obtain ⟨hl,hr,_⟩ := (WhirInputAudit.accepted c.l c.z c.pow18 c.d c.budget c.fuel c.attempts
    c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w (a,p,o)).mp ok
  exact ⟨_,cover c hl hr⟩

variable {X : Type} (p : Program X) (read : X → Option Case) (r : Profile)

def within (q : ℕ) : Set World := {w | clean p w ∧ ∃ c, read (value p w) = some c ∧ profile c = r ∧
  (keys (path p w)).card + c.budget ≤ q ∧ w ∈ failure c}

private def select (fallback : Choice r) (x : X) : Choice r :=
  if h : ∃ s : Choice r, ∀ c, read x = some c → Covers r c s then h.choose else fallback

private theorem covers (fallback : Choice r) (x : X) (c : Case) (hc : read x = some c)
    (eq : profile c = r) (w : World) (wrong : w ∈ failure c) :
    Covers r c (select read r fallback x) := by
  obtain ⟨s,hs⟩ := existsChoice r c eq w wrong
  unfold select
  split
  · rename_i h
    exact h.choose_spec c hc
  · rename_i h
    refine False.elim (h ⟨s,?_⟩)
    intro d hd
    cases Option.some.inj (hc.symm.trans hd)
    exact hs

theorem priced (q : ℕ) (hq : q ≤ 2^128) : law (within p read r q) ≤
    price r.pow18 q (window r.n) r.n := by
  let _ := r.nz
  rcases Set.eq_empty_or_nonempty (within p read r q) with empty|⟨v,_,c,_,eq,_,h⟩
  · rw [empty,measure_empty]
    exact zero_le
  obtain ⟨s,_⟩ := existsChoice r c eq v h
  obtain ⟨e,se,he⟩ := simultaneous r.pow18 r.d r.ctx q (window r.n)
    (packed p) (select read r s) (WhirHonestStreamCache.guarded p) hq
  refine (measure_mono ?_).trans se
  rintro w ⟨ok,d,hd,eqd,room,wrong⟩
  by_contra out
  obtain ⟨same,le⟩ := localReplay p w ok
  obtain ⟨short,link,a,t,o,hit,no⟩ := covers read r s _ d hd eqd w wrong w wrong
  have good := he w out
  dsimp only at good
  change WhirGroundQueries.answer (packed p) w = value p w at same
  rw [same] at good
  exact no (good ((Nat.add_le_add le short).trans room) link a t o hit)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFoundation
