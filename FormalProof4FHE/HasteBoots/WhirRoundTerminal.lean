module
public import FormalProof4FHE.HasteBoots.WhirRoundRecovery
public import FormalProof4FHE.HasteBoots.WhirTicketReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundTerminal
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirProofRounds (Final commit finish draw Queries authenticate compareAll accumulate target)
open WhirForkExecution (Passed split next Check)
open WhirJointQueries (Seed Nonce seedPhase queryInput positions)
open WhirGoldFour (K)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache)
open WhirRoundBinding (Claim checked data)
open WhirRoundFold (root)
open WhirRoundExposure (indices)
open WhirSharedMachine (history seen)
open WhirMerkleCache (cache)
open scoped Classical
noncomputable section

/-- Recover the seed transcript without a nonce-width hint. -/
def decode (t : ℕ) (x : Input) :=
  if h : ∃ s : Seed, WhirAttemptKey.Valid s ∧ ∃ n, x = queryInput s n t
  then h.choose.2.input else []

theorem decoded (t : ℕ) (s : Seed) (n : Nonce) (h : WhirAttemptKey.Valid s) :
    decode t (queryInput s n t) = s.2.input := by
  have ok : ∃ r : Seed, WhirAttemptKey.Valid r ∧ ∃ m, queryInput s n t = queryInput r m t :=
    ⟨s,h,n,rfl⟩
  rw [decode,dite_eq_left ok]
  obtain ⟨m,eq⟩ := ok.choose_spec.2
  exact (WhirAttemptKey.query ok.choose_spec.1 h eq.symm).2.1

def key (t : ℕ) (tr : Transcript) (p : Final) (u : World) :=
  queryInput (seedPhase (commit p tr) u).run.1 p.nonce t

theorem polynomial (t : ℕ) (tr : Transcript) (p : Final) (u : World) :
    WhirTicketReplay.polynomial (decode t (key t tr p u)) = target p := by
  rw [key,decoded _ _ _ (WhirAttemptKey.valid _ _)]
  exact WhirTicketReplay.coefficients tr u p

theorem read (t : ℕ) (pos : 0 < t) {tr : Transcript} {n : Nonce} {g b : ℕ}
    {u : World} {log : List Observation} {a : Queries}
    (ok : Passed u log (draw tr n g b t) a) :
    log.any (WhirSharedMachine.exposed (queryInput a.seed n t)) = true := by
  obtain ⟨s,_,rest⟩ := split ok
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,rest⟩ := WhirProofProgram.ensured u rest
  obtain ⟨v,hv,ret⟩ := split rest
  obtain rfl := WhirForkExecution.returned ret
  let x := queryInput s n t
  have mem : Observation.output x 0 (bytes u x 0 (t*8)) ∈ log :=
    hv.2.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  apply List.any_eq_true.mpr
  exact ⟨_,mem,by simp [WhirSharedMachine.exposed,x,bytes,pos]⟩

structure Context where
  ctx : Digest
  tree : Digest
  alpha : Fin 1 → K

def claim (c : Context) (f : ℕ → K) : Claim 3 :=
  ⟨.extension 3 c.ctx c.tree,c.alpha,f⟩

def program (t : ℕ) (c : Context) (tr : Transcript) (p : Final) (g : ℕ)
    (weight : ℕ → K) (sigma : K) : Check Unit :=
  next (draw (commit p tr) p.nonce g 13 t) fun a =>
  next (authenticate c.ctx c.tree 3 13 a.unique p.opening) fun _ =>
  next (WhirProofProgram.each (compareAll p (root 3) c.alpha a.unique) a.unique) fun _ =>
    WhirProofProgram.ensure (accumulate p weight 64 = sigma) (.pure (some ()))

theorem original (c : Context) (tr : Transcript) (p : Final) (g : ℕ)
    (weight : ℕ → K) (sigma : K) :
    program 34 c tr p g weight sigma =
      finish tr p c.ctx c.tree g (root 3) c.alpha weight sigma := rfl

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)

theorem checks {u : World} {c : Context} {tr : Transcript} {p : Final} {t g : ℕ}
    {weight : ℕ → K} {sigma : K} (pos : 0 < t)
    (ok : Passed u (history step q start u).2 (program t c tr p g weight sigma) ()) :
    seen step (key t tr p u) q start u = true ∧
    checked (claim c (target p)) (cache step start q u) (indices 13 t (key t tr p u) u) := by
  obtain ⟨a,drawOk,rest⟩ := split ok
  obtain ⟨_,authOk,rest⟩ := split rest
  obtain ⟨_,points,_⟩ := split rest
  obtain ⟨seed,_,_,order,_⟩ := WhirProofRounds.drawn drawOk
  rw [key,← seed,WhirRoundExposure.positions,← order]
  refine ⟨read t pos drawOk,?_⟩
  let v := WhirProofRounds.values p.opening a.unique
  let response := fun l : Fin (2^13) =>
    WhirCosetFold.fold (WhirCosetEvaluation.inverses (root 3) 1 l) 1
      (fun k => WhirMultiProof.extValue (v l.val k)) c.alpha
  refine ⟨response,⟨v,p.opening.path,WhirProofRounds.auth step start q u authOk,rfl⟩,?_⟩
  intro j hj
  obtain ⟨l,rfl,h⟩ := WhirProofRounds.compared points j hj
  exact ⟨l,rfl,h⟩

open WhirRoundProximity (recorded recovered limit)
open WhirStoppedCache (frozenCache)
open WhirRoundRecovery (risk rate)

variable (reader : Input → Cache → Context) (replay : WhirRoundProximity.Replay 3)

def restore (t : ℕ) (x : Input) (old : Cache) :=
  claim (reader x old) (WhirTicketReplay.polynomial (decode t x))

def sound (t : ℕ) (u : World) :=
  ∀ (tr : Transcript) (p : Final) (g : ℕ) (weight : ℕ → K) (sigma : K),
    let x := key t tr p u
    let c := reader x (frozenCache step start q x u)
    let y := data (claim c (target p)) (cache step start q u)
    Passed u (history step q start u).2 (program t c tr p g weight sigma) () →
    recorded 3 y replay step start q u → recovered 3 y

theorem bound (t : ℕ) (pos : 0 < t) :
    law {u | ¬ sound step start q reader replay t u} ≤ risk q (fun _ => t) 3 := by
  obtain ⟨exc,sz,ok⟩ := WhirRoundProximity.recover 3 replay step start q
  have query := WhirRoundCertificate.boundAt step start q (fun _ _ => []) 3
    (restore reader t) (limit 3) t (rate (fun _ => t) 3) le_rfl
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add sz query))
  intro u fail
  by_contra avoid
  apply fail
  intro tr p g weight sigma x c y passed draws
  obtain ⟨seenKey,proof⟩ := checks step start q pos passed
  have valid : WhirRoundCertificate.validAt step start q (fun _ _ => []) 3
      (restore reader t) (limit 3) t u :=
    Classical.byContradiction fun no => avoid (.inr no)
  have cert := valid x (.inl seenKey)
  dsimp only [restore] at cert
  rw [show WhirTicketReplay.polynomial (decode t x) = target p from polynomial t tr p u] at cert
  apply ok u (fun bad => avoid (.inl bad)) y draws
  rw [← WhirRoundRecovery.cutoff_eq]
  exact ((cert.2 proof).2.1)

theorem numeric (hq : q ≤ 2^46) (t n : ℕ) (pos : 0 < t)
    (h : WhirRoundRecovery.price (fun _ => t) 3 ≤ 1 / 2^n) :
    law {u | ¬ sound step start q reader replay t u} ≤ 1 / 2^n := by
  refine (bound step start q reader replay t pos).trans
    ((WhirRoundRecovery.monotone q _ _ hq).trans ?_)
  rw [← ENNReal.toReal_le_toReal (WhirRoundRecovery.finite _ _) (by finiteness),
    WhirRoundRecovery.real_price]
  have r := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at r
  simpa using r

theorem current (hq : q ≤ 2^46) :
    law {u | ¬ sound step start q reader replay 34 u} ≤ 1 / 2^71 :=
  numeric step start q reader replay hq _ _ (by decide) (by decide +kernel)

theorem strengthened (hq : q ≤ 2^46) :
    law {u | ¬ sound step start q reader replay 51 u} ≤ 1 / 2^130 :=
  numeric step start q reader replay hq _ _ (by decide) (by decide +kernel)

end
end FormalProof4FHE.HasteBoots.WhirRoundTerminal
