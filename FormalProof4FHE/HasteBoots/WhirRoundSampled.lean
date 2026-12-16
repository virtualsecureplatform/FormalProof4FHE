module
public import FormalProof4FHE.HasteBoots.WhirHonestRankedQueries
public import FormalProof4FHE.HasteBoots.WhirRoundHistory

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundSampled
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (history)
open WhirStoppedCache (frozenCache)
open WhirMerkleCache (cache)
open WhirMultiProof (Cache)
open WhirRoundCascade (Fixed)
open WhirRoundHistory (decode rewind queryPost exposed query_eq rewind_eq)
open WhirForkExecution (Passed)
open WhirProofLoop (execute Record post challenges)
open WhirPublicRounds (Poly)
open WhirProofRounds (exchange Message Reply)
open WhirJointQueries (queryInput)
open WhirRoundFold (bits lanesLog passing)
open WhirRoundBinding (Source Claim checked data)
open WhirRoundCertificate (cost)
open WhirRoundProximity (minimum)
open WhirRoundRecovery (rate)
open scoped Classical
noncomputable section

abbrev Target := Input → Cache → ℕ → K

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
    (pr : Digest) (i : Fin 4) (t : ℕ) (target : Target)

def reader (source : Input → Cache → Source i) (x : Input) (old : Cache) : Claim i :=
  let xs := queryPost pr i.val t x
  ⟨source (rewind pr i.val (lanesLog i) 0 xs) old,
    decode pr i.val (lanesLog i) 0 xs old,target x old⟩

def enough (P : World → Input → Source i → Prop) (u : World) :=
  ∀ (fuel g : ℕ) (msg : Fin (lanesLog i) → Poly) pre sigma (out : Record (lanesLog i))
    (m : Message) (reply : Reply) s,
    let log := (history step q start u).2
    let x := queryInput reply.queries.seed m.nonce t
    let a := Claim.mk s (challenges out) (target x (frozenCache step start q x u))
    let y := data a (cache step start q u)
    Passed u log (execute pr i.val fuel (lanesLog i) msg 0 pre sigma) out →
    Passed u log (exchange pr i.val fuel (bits i) t g m (post (lanesLog i) out pre)) reply →
    P u pre s → checked a (cache step start q u) reply.queries.unique →
      minimum i ≤ (passing i y).card

def risk (r : ENNReal) := r + ((lanesLog i : ENNReal) * WhirCacheAgreement.risk q +
  ((q+1 : ℕ) : ENNReal) * (cost q + rate (fun _ => t) i))

def rankedRisk (m : ℕ) (r : ENNReal) := r + ((lanesLog i : ENNReal) * WhirCacheAgreement.risk q +
  WhirHonestRankedQueries.price q i t m)

theorem ranked (m : ℕ) {read : Input → Cache → Source i} {P : World → Input → Source i → Prop}
    {r : ENNReal} (fixed : Fixed step start q read P r) (pos : 0 < t) :
    law {u | WhirHonestRankedQueries.count step start q t u ≤ m ∧
      ¬ enough step start q pr i t target P u} ≤ rankedRisk q i t m r := by
  let after := queryPost pr i.val t
  obtain ⟨e,se,source⟩ := fixed (fun x => rewind pr i.val (lanesLog i) 0 (after x))
  obtain ⟨d,sd,alpha⟩ := WhirRoundHistory.fixed pr i.val step start q (lanesLog i) 0 after
  have sample := WhirHonestRankedQueries.bound step start q i t (reader pr i t target read) m
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add se ((measure_union_le _ _).trans (add_le_add sd sample))))
  rintro u ⟨cap,failure⟩
  by_contra outside
  apply failure
  intro fuel g msg pre sigma out m reply s log x a y run ex init check
  obtain ⟨seen,order⟩ := exposed pr i.val pos ex
  have back : after x = post (lanesLog i) out pre := query_eq pr i.val ex
  have src := source u (fun h => outside (.inl h)) x seen
  rw [back,rewind_eq pr i.val run] at src
  have draws := alpha u (fun h => outside (.inr (.inl h))) x seen (challenges out)
    ⟨fuel,msg,pre,sigma,out,run,back,rfl⟩
  have valid : WhirHonestRankedQueries.valid step start q i t (reader pr i t target read) u :=
    Classical.byContradiction fun no => outside (.inr (.inr ⟨cap,no⟩))
  have cert := valid x (WhirHonestRankedQueries.matches_input t _ _) seen
  have eq : reader pr i t target read x (frozenCache step start q x u) = a := by
    dsimp only [reader,a]
    dsimp only [after] at draws back
    rw [draws,back,rewind_eq pr i.val run,src s init]
  dsimp only at cert
  change WhirRoundExposure.indices (bits i) t x u = reply.queries.unique at order
  rw [eq,order] at cert
  exact cert check

theorem bound {read : Input → Cache → Source i} {P : World → Input → Source i → Prop}
    {r : ENNReal} (fixed : Fixed step start q read P r) (pos : 0 < t) :
    law {u | ¬ enough step start q pr i t target P u} ≤ risk q i t r := by
  refine (measure_mono ?_).trans (ranked step start q pr i t target (q+1) fixed pos)
  exact fun u h => ⟨(WhirHonestRankedQueries.count_le step start q t u).trans (Nat.le_succ _),h⟩

end
end FormalProof4FHE.HasteBoots.WhirRoundSampled
