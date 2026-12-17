module
public import FormalProof4FHE.HasteBoots.WhirHonestParentRegistry

@[expose] public section
/-! Classical random-oracle game for a single adaptive PBS submission. The verifier decodes its own public data. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentGame
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestStreamProfile (Profile)
open WhirHonestParentRegistry (Entry data rule matchAt binding)
open WhirHonestParentKernel (run)
open WhirHonestParentPrice (bound)
open WhirHonestParentReplay (resume respond reached same)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestStreamTruth (canonical)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Result)
open WhirForkExecution (Check)
open WhirRepresentative (step)
open WhirSharedMachine (history)
noncomputable section

variable {r : Profile} (read : Parent → Option (Entry r)) (fuel : ℕ)
    (p : Program (Parent × Wire r.k))

def verify (a : Parent) (v : Wire r.k) : Check (Result r.k) :=
  let _ := r.nz
  match read a with
  | none => .pure none
  | some e => respond r.pow18 r.d (data e) bound fuel a v

def accepted (a : Parent) (v : Wire r.k) (w : World) :=
  ∃ z, (history (step r.k) (2^46) (verify read fuel a v) w).1 = .inr (some z)

def correct (a : Parent) := ∃ e, read a = some e ∧
  e.request.claim.output = WhirPbsRelation.result e.request.claim ∧ canonical e.request.claim

def forged : Set World := {w | cost p w ≤ 2^45 ∧
  let t := value p w
  accepted read fuel t.1 t.2 w ∧ ¬ correct read t.1}

def init := OracleProgram.bind p fun t => .pure (some t)

theorem decoded (a : Parent) (v : Wire r.k) (w : World) (ok : accepted read fuel a v w) :
    ∃ e, read a = some e := by
  obtain ⟨z,h⟩ := ok
  rw [WhirPrefixCongruence.done] at h
  unfold verify at h
  cases eq : read a with
  | none => rw [eq] at h; cases h.2
  | some e => exact ⟨e,rfl⟩

theorem transfer (fallback : Entry r) (w : World) (le : cost p w ≤ 2^45)
    (ok : accepted read fuel (value p w).1 (value p w).2 w) :
    let _ := r.nz
    ∃ v o, (history (step r.k) bound
      (run r.pow18 r.d (rule read fallback) bound fuel (init p)) w).1 =
        .inr (some ((value p w).1,v,o)) := by
  let _ := r.nz
  obtain ⟨e,he⟩ := decoded read fuel _ _ w ok
  obtain ⟨⟨a,v,o⟩,h⟩ := ok
  rw [WhirPrefixCongruence.done] at h
  unfold verify at h
  rw [he] at h
  have eq := reached r.pow18 r.d (data e) bound fuel (value p w).1 (value p w).2 w (a,v,o) h.2
  change a = _ at eq
  subst a
  refine ⟨v,o,?_⟩
  rw [WhirPrefixCongruence.done,WhirHonestParentReplay.split]
  change cost (OracleProgram.bind _ _) w ≤ bound ∧ value (OracleProgram.bind _ _) w = _
  unfold init
  rw [charge,charge,result,result,result]
  have pure : value (OracleProgram.Program.pure (some (value p w))) w = some (value p w) := rfl
  have free : cost (OracleProgram.Program.pure (some (value p w))) w = 0 := rfl
  rw [pure,free,Nat.add_zero]
  let t := respond r.pow18 r.d (rule read fallback) bound fuel (value p w).1 (value p w).2
  change cost p w + cost t w ≤ bound ∧ value t w = some ((value p w).1,v,o)
  unfold t
  rw [same r.pow18 r.d _ (data e) bound fuel _ _ (matchAt read fallback _ e he)]
  exact ⟨(Nat.add_le_add le h.1).trans (by decide),h.2⟩

theorem sound (hn : r.n ≤ 2^94) : law (forged read fuel p) ≤ 1 / 2^80 := by
  let _ := r.nz
  rcases Set.eq_empty_or_nonempty (forged read fuel p) with empty|⟨w,_,ok,_⟩
  · rw [empty,measure_empty]
    exact zero_le
  obtain ⟨fallback,_⟩ := decoded read fuel _ _ w ok
  obtain ⟨e,se,he⟩ := WhirHonestParentKernel.machine r.pow18 r.d (rule read fallback)
    bound fuel (init p) (by decide)
  refine (measure_mono ?_).trans (se.trans (WhirHonestParentPrice.full r.pow18 r.n hn))
  rintro u ⟨le,hit,bad⟩
  by_contra out
  obtain ⟨v,o,h⟩ := transfer read fuel p fallback u le hit
  obtain ⟨d,hd⟩ := decoded read fuel _ _ u hit
  have valid := he u out (value p u).1 v o h
  have right := valid d.request.claim (by
    rw [(matchAt read fallback (value p u).1 d hd).2.1]
    exact (binding d (value p u).1).2)
  exact bad ⟨d,hd,right,WhirHonestStreamContactBase.canonical _ right⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestParentGame
