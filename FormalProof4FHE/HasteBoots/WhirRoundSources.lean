module
public import FormalProof4FHE.HasteBoots.WhirRoundCascade

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundSources
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K two)
open WhirRoundBinding (Source Claim word data)
open WhirRoundFold (bits lanesLog degreeLog root passing dimensions half)
open WhirRoundProximity (certificate full geometry threshold minimum recovered sample_eq)
open WhirRoundCascade (Fixed cascade budget)
open WhirRoundCertificate (cost guard breach locate)
open WhirSharedMachine (history)
open WhirMerkleCache (cache)
open WhirFoldTransfer (vertices)
open WhirCosetEvaluation (domain inverses)
open WhirProofLoop (execute Record challenges)
open WhirPublicRounds (Poly)
open WhirForkExecution (Passed)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    (q : ℕ) (i : Fin 4)

def binding (n : ℕ) := ((n+1 : ℕ) : ENNReal) * cost n

def cube (s : Source i) (c : Cache) :=
  vertices (inverses (root i) (lanesLog i)) (word s c)

theorem fixed {read : Input → Cache → Source i} {P : World → Input → Source i → Prop}
    {r : ENNReal} (h : Fixed step start q read P r) :
    Fixed step start q (fun pre c => cube i (read pre c) c)
      (fun u pre f => ∃ s, P u pre s ∧ f = cube i s (cache step start q u))
      (r + binding q) := by
  intro pick
  obtain ⟨e,se,ok⟩ := h pick
  let reader : Input → Cache → Claim i := fun x old => ⟨read (pick x) old,fun _ => 0,fun _ => 0⟩
  let out : WhirRoundExposure.Pick S A Input := fun _ _ => []
  let d := breach step start q out i reader
  refine ⟨e ∪ ⋃ j, d j,(measure_union_le _ _).trans (add_le_add se
    ((measure_iUnion_fintype_le law d).trans ?_)),?_⟩
  · simpa only [binding,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun j _ => guard step start q out i reader j)
  rintro u outside x hx _ ⟨s,hs,rfl⟩
  obtain ⟨j,hj,_,eq⟩ := locate step start q out x u (.inl hx)
  have safe : u ∉ d j := fun a => outside (.inr (Set.mem_iUnion.mpr ⟨j,a⟩))
  have same := ok u (fun a => outside (.inl a)) x hx s hs
  simp only [d,breach,Set.mem_ofPred_eq,hj,eq,reader,same,not_not] at safe
  dsimp only
  rw [same,cube,cube,WhirRoundBinding.same s
    (WhirCacheAgreement.extends_final step start q x u) safe]

def risk (r : ENNReal) := budget q ((q : ENNReal) * (1 / 2^189)) (lanesLog i) (r + binding q)

/-- The target may be selected after all folds. No replay plan or fold
witness is required beyond the successful verifier execution. -/
theorem recover (pr : Digest) {read : Input → Cache → Source i}
    {P : World → Input → Source i → Prop} {r : ENNReal} (source : Fixed step start q read P r) :
    ∃ exc : Set World, law exc ≤ risk q i r ∧
      ∀ u ∉ exc, ∀ (fuel : ℕ) (msg : Fin (lanesLog i) → Poly) pre sigma
        (out : Record (lanesLog i)) s (target : ℕ → K),
        let y := data (Claim.mk s (challenges out) target) (cache step start q u)
        Passed u (history step q start u).2 (execute pr i.val fuel (lanesLog i) msg 0 pre sigma) out →
        P u pre s → minimum i ≤ (passing i y).card → recovered i y := by
  obtain ⟨agr,c,check,eq⟩ := certificate i
  have line := WhirOrdinary.gold_line c _ (full i) check.1 check.2.1 check.2.2.1 check.2.2.2
  rw [eq] at line
  have lo := (geometry i).2.1
  have pos : 0 < threshold i := lt_of_lt_of_le (by positivity) lo
  have small := WhirCosetEvaluation.injective two (dimensions i).2.1 (dimensions i).1 (half i)
  have compressed := WhirFoldTransfer.compressed (dimensions i).2.1 (half i) (full i)
    small (WhirFoldTransfer.needed lo) ((WhirFoldTransfer.blocks_iff pos).mp le_rfl) line
  obtain ⟨e,se,ok⟩ := cascade step start q pr i.val compressed 0 (fixed step start q i source)
    (WhirFoldTransfer.rate_bound q (geometry i).1)
  refine ⟨e,se,?_⟩
  intro u outside fuel msg pre sigma out s target y run init many
  have clean := ok u outside fuel msg pre sigma out _ run ⟨s,init,rfl⟩
  have h := WhirFoldTransfer.extract two (dimensions i).2.1 (dimensions i).1 (half i)
    (WhirFoldTransfer.needed lo) y.blocks y.challenge clean y.target
    (by rw [sample_eq]; exact many)
  obtain ⟨a,yes,ag⟩ := h
  rw [sample_eq] at ag
  exact ⟨(WhirFoldTransfer.blocks_iff pos).mp many,a,yes,ag,
    fun b hb => WhirRoundProximity.unique i y many a b ag hb⟩

end
end FormalProof4FHE.HasteBoots.WhirRoundSources
