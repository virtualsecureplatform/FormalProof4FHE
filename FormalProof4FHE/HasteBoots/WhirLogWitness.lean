module
public import FormalProof4FHE.HasteBoots.WhirAuxFinish

@[expose] public section
/-! A single choice of polynomials and decoded memories from the completed
log works for every response function producing that log. -/
namespace FormalProof4FHE.HasteBoots.WhirLogWitness
noncomputable section
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude)
open WhirStageReader (Spec planAt)
open WhirRootRegistration (Registry root)
open WhirMainStages (Machine)
open WhirPointwiseAudit (failure Accepts Extracted)
open WhirWireAudit (prog reportVia)
open WhirTableInput (passes parsed groups payload)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirSharedMachine (shared)
open WhirPreludeCases (tape)
open WhirScopedReplay (active observations_eq active_valid record)
open OracleProgram (run)
open scoped Classical

abbrev Data := WhirEtaAgreement.Witness WhirGoldFour.K × (Fin 4 → WhirOtp.Memory)

def specific (data : Data) {f : WhirEtaTransfer.Frame} (P : WhirEtaBase.Extraction f → Prop) :=
  ∃ e, (e.polys, e.base) = data ∧ P e

variable {n m index : ℕ} {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

def certifies (w : World) (a : Parent) (p : Wire k) (o : Output k) (data : Data) :=
  ∃ (hl : passes left rl (root a) = true) (hr : passes right rr (root a) = true),
    let lp := (parsed left rl _ hl).valid.nonempty
    let rp := (parsed right rr _ hr).valid.nonempty
    let lg := groups left rl lp
    let rg := groups right rr rp
    let start := prog l z pow18 d budget fuel attempts mode reg ctx lg rg x y lc rc
      (payload left rl lp) (payload right rr rp)
    reportVia (index := index) l z pow18 d budget reg ctx lg rg (specific data) start w a p o

theorem exists_iff (w : World) (a : Parent) (p : Wire k) (o : Output k) :
    (∃ data, certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o data) ↔
      Extracted l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o := by
  constructor
  · rintro ⟨_,hl,hr,metadataOK,e,_,checks⟩
    exact ⟨hl,hr,metadataOK,e,checks⟩
  · rintro ⟨hl,hr,metadataOK,e,checks⟩
    exact ⟨(e.polys,e.base),hl,hr,metadataOK,e,rfl,checks⟩

def candidate (data : Data) : Set World :=
  {w | ∃ a p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o ∧
    certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o data}

def log (w : World) :=
  (run (WhirAuxFinish.verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run.2

theorem replay (w : World) (data : Data) :
    tape (log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w) ∈
        candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data ↔
      w ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data := by
  have logs := observations_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  unfold WhirScopedReplay.observations at logs
  refine WhirAuxFinish.copied _ _ _ _ _ logs _ ?_ ?_
    (fun _ => active_valid d ctx left right lc rc rl rr _) w
  · rintro a b same ⟨par,p,o,accept,hl,hr,report⟩
    refine ⟨par,p,o,WhirScopedReplay.accept_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      a b same par p o accept,hl,hr,?_⟩
    have both : 0 < gl ∧ 0 < gr :=
      ⟨(parsed left rl _ hl).valid.nonempty,(parsed right rr _ hr).valid.nonempty⟩
    rw [WhirExtractionReplay.core,dite_eq_left both,active,dite_eq_left both] at same
    have hit := (WhirPointwiseAudit.deterministic l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      a par p o accept).2.2.1
    exact (WhirScopedReplay.reportVia_eq l z pow18 reg ctx _ _ _ (specific data)
      same par p o hit).mp report
  · rintro v ⟨a,p,o,accept,_⟩
    unfold Accepts at accept
    rw [accept]
    simp

/-- Classical selection on the zero-filled log. No access to the actual
response function or a separate witness oracle is needed. -/
def recover (obs : List Observation) : Option Data :=
  if h : ∃ data, tape obs ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data
  then some h.choose else none

theorem sound (w : World) (data : Data)
    (h : recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w) = some data) :
    w ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data := by
  apply (replay l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w data).mp
  unfold recover at h
  split at h
  · rename_i ex
    cases Option.some.inj h
    exact ex.choose_spec
  · contradiction

theorem valid (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (accept : Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o)
    (data : Data) (h : recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w) = some data) :
    certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o data := by
  obtain ⟨b,s,t,other,cert⟩ := sound l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w data h
  unfold Accepts at accept other
  rw [accept] at other
  simp only [Option.some.injEq,Prod.mk.injEq] at other
  obtain ⟨rfl,rfl,rfl⟩ := other
  exact cert

theorem complete (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (accept : Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o)
    (ok : Extracted l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o) :
    ∃ data, recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w) = some data := by
  obtain ⟨data,cert⟩ := (exists_iff l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o).mpr ok
  have h := (replay l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w data).mpr
    ⟨a,p,o,accept,cert⟩
  unfold recover
  rw [dite_eq_left (Exists.intro data h)]
  exact ⟨_,rfl⟩

/-- The same returned data satisfies the report for every response
function yielding this log, including alternatives outside the support
of the response distribution. -/
theorem uniform (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (accept : Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o)
    (outside : w ∉ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) :
    ∃ data, recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w) = some data ∧
      ∀ v, log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v =
        log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w →
        Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v a p o ∧
        certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v a p o data := by
  have ok : Extracted l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o :=
    Classical.byContradiction fun h => outside ⟨a,p,o,accept,h⟩
  obtain ⟨data,h⟩ := complete l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o accept ok
  refine ⟨data,h,?_⟩
  intro v eq
  let c := WhirAuxFinish.verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  have truth : Agrees (shared v) (log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w) := by
    rw [← eq]
    exact (OracleProgram.run_replay c).truthful _
  have same := congrArg Prod.fst ((OracleProgram.run_replay c).replay (shared w) (shared v) truth)
  have hv := (WhirAuxFinish.preserves l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v).1
  have hw := (WhirAuxFinish.preserves l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).1
  have av : Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v a p o :=
    hv.symm.trans (same.trans (hw.trans accept))
  exact ⟨av,valid l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v a p o av data (by rw [eq,h])⟩

def missed : Set World :=
  {w | ∃ a p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o ∧
    recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (log l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w) = none}

theorem missed_eq :
    missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc =
      failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  ext w
  constructor
  · rintro ⟨a,p,o,accept,no⟩
    refine ⟨a,p,o,accept,fun ok => ?_⟩
    obtain ⟨data,h⟩ := complete l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o accept ok
    rw [no] at h
    contradiction
  · rintro ⟨a,p,o,accept,bad⟩
    refine ⟨a,p,o,accept,?_⟩
    by_contra yes
    obtain ⟨data,h⟩ := Option.ne_none_iff_exists'.mp yes
    exact bad ((exists_iff l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o).mp
      ⟨data,valid l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o accept data h⟩)

theorem risk (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^140)
    (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    law (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤ 1 / 2^80 := by
  rw [missed_eq]
  exact WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hn fl fr

theorem risk_u64 (hq : budget ≤ 2^46) (hn : n < 2^64)
    (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    law (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤ 1 / 2^80 :=
  risk l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc hq
    (WhirCausalVerifier.ledger_u64 hq hn) fl fr

end
end FormalProof4FHE.HasteBoots.WhirLogWitness
