module
public import FormalProof4FHE.HasteBoots.WhirJointPairs
public import FormalProof4FHE.HasteBoots.WhirStageWeights

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLedgerCandidates
open WhirGoldFour (K)
open WhirOtp WhirAuxLinear WhirStageWeights
open WhirBetaCandidates (Table Same book member)
open WhirCandidateLedger (Slot)
open WhirCacheAgreement (All Commitments oldAt)
open WhirOodBinding (Config)
open WhirEtaTransfer (Frame)
open WhirEtaBase (Extraction)
open WhirMultiProof (Cache)
open WhirBatchBridge (Data packet table Mask)
open WhirSharedMachine (shared history)
open WhirPriorScalars (Request Ready View rate)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

abbrev Pair := Slot × Slot

/-- The arbitrary inverse outside the base field is never used for
the extracted witnesses. Every slot is charged before selection. -/
def memory (t : Table) (j : Fin 4) (i : Slot) : Memory :=
  fun l => Function.invFun (algebraMap Goldilocks K)
    (WhirBooleanRows.decode 15 ((book t j).slot i).coeff l)

theorem covers {t : Table} {f : Frame} (h : Same t f) (e : Extraction f) (j : Fin 4) :
    ∃ i, memory t j i = e.base j := by
  obtain ⟨i,hi⟩ := (book t j).covers _ (member h e j)
  refine ⟨i,?_⟩
  funext l
  rw [memory,hi,← e.rows]
  exact Function.leftInverse_invFun (algebraMap Goldilocks K).injective _

theorem paired {t : Table} {f : Frame} (h : Same t f) (e : Extraction f) :
    ∃ i : Pair, memory t 0 i.1 = e.base 0 ∧ memory t 3 i.2 = e.base 3 := by
  obtain ⟨i,hi⟩ := covers h e 0
  obtain ⟨j,hj⟩ := covers h e 3
  exact ⟨(i,j),hi,hj⟩

def anyTest {I F : Type} (test : I → F → Prop) (z : F) := ∃ i, test i z

theorem sum_tests {I F : Type} [Fintype I] [Fintype F] (test : I → F → Prop) (k size : ℕ) (sizeEq : Fintype.card I = size)
    (small : ∀ i, (univ.filter (test i)).card ≤ k) :
    (univ.filter (anyTest test)).card ≤ size * k := by
  let e := fun i => univ.filter (test i)
  have sub : univ.filter (anyTest test) ⊆ univ.biUnion e := by
    intro z hz
    obtain ⟨i,hi⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,smul_eq_mul,card_univ,sizeEq] using sum_le_sum (s := univ) (fun i _ => small i)

open WhirJointPairs (pairs decode)

abbrev anyPair (j : Fin 4) (t : Table) (test : Memory → Memory → K → Prop) :=
  anyTest (fun r : ↥(pairs j t) => test (decode r.val.1) (decode r.val.2))

theorem pair_card (r : ℕ) : Fintype.card (Fin (2^r) × Fin (2^r)) = 2^(r+r) := by
  rw [Fintype.card_prod,Fintype.card_fin,pow_add]

theorem pair_count (j : Fin 4) (t : Table) (test : Memory → Memory → K → Prop) (k : ℕ)
    (small : ∀ a c, (univ.filter (test a c)).card ≤ k) :
    (univ.filter (anyPair j t test)).card ≤ 2^33 * k := by
  refine (sum_tests (fun r : ↥(pairs j t) => test (decode r.val.1) (decode r.val.2))
    k (pairs j t).card (Fintype.card_coe _) (fun r => small _ _)).trans ?_
  exact Nat.mul_le_mul_right k (WhirJointPairs.size j t)

theorem exclude {t : Table} {f : Frame} (h : Same t f) (e : Extraction f)
    {test : Memory → Memory → K → Prop} {z : K} (clean : ¬ anyPair 3 t test z) :
    ¬ test (e.base 0) (e.base 3) z := by
  obtain ⟨r,hr,ha,hg⟩ := WhirJointPairs.covers 3 e h.domain (h.words 0) (h.words 3)
  intro yes
  exact clean ⟨⟨r,hr⟩,by change test (decode r.1) (decode r.2) z; rw [ha,hg]; exact yes⟩

variable {g n r : ℕ}

def lin (b : Book n) (a c : Memory) := trap (b.bind a c).coefficients
def fold (b : Book n) (t : End) (z : K) (a c : Memory) :=
  foldBad (b.bind a c) (t.bind a c) z

theorem consistent (b : Book n) (t : End) (o : Other) (z y : K) (mem : Fin 4 → Memory)
    (valid : Valid b t) (nz : t.rho ≠ 0)
    (matrix : (opened b t o z y mem).actual = (opened b t o z y mem).sent)
    (linOk : ¬ lin b (mem 0) (mem 3) z)
    (foldOk : ¬ fold b t z (mem 0) (mem 3) y) :
    (t.bind (mem 0) (mem 3)).Consistent ∧
      ∀ i, (b.equations i).value (mem 0) (mem 3) = 0 := by
  have h := WhirAuxLinear.extract (b.bind (mem 0) (mem 3)) (t.bind (mem 0) (mem 3)) (opened b t o z y mem) z y 0 nz (bound b t o z y mem valid)
    (by intro i; rw [matrix]) linOk foldOk (fun h => h.2 matrix)
  exact ⟨h.1,h.2.1⟩

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (profile : Digest) (cfg : Config 15 2 13 106 g)

def cost (q k : ℕ) := rate q (2^33*k) + 4 * WhirCacheAgreement.risk q

theorem charge (tag : Input) (plan : Fin r → Request) (commits : Input → Commitments)
    (test : Input → View r → Memory → Memory → K → Prop) (k : ℕ)
    (small : ∀ p v a c, (univ.filter (test p v a c)).card ≤ k) :
    ∃ exc : Set World, law exc ≤ cost q k ∧ ∀ u ∉ exc, ∀ pre post z,
      WhirGamma.completed profile tag pre post z (shared u) (history step q start u).2 →
      ∀ v, Ready profile pre plan u v →
      ∀ old, All (commits pre) old (WhirMerkleCache.cache step start q u) →
      ∀ (a : Data) b (m : Mask) (e : Extraction ((packet (commits pre) old a b m).frame cfg)),
        ¬ test pre v (e.base 0) (e.base 3) z := by
  let tab := fun pre old => table cfg (commits pre) old ⟨0,0⟩
  obtain ⟨e,sz,h⟩ := WhirStoppedCache.charge step start q profile tag plan
    (fun pre old v => anyPair 3 (tab pre old) (test pre v)) (2^33*k)
    (fun pre old v => pair_count 3 _ _ _ (small pre v))
  obtain ⟨f,sf,hf⟩ := WhirCacheAgreement.four step start q profile tag commits
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add sz sf),?_⟩
  intro u out pre post z done v ready old protectedOld a b m ext
  have top := hf u (fun x => out (.inr x)) pre post z done
  have eq : Same (tab pre (oldAt step start q profile tag pre u)) ((packet (commits pre) old a b m).frame cfg) := by
    have original := WhirBatchBridge.same cfg top protectedOld a b m
    exact ⟨original.domain,original.words⟩
  exact exclude eq ext (h u (fun x => out (.inl x)) pre post z done v ready)

end
end FormalProof4FHE.HasteBoots.WhirLedgerCandidates
