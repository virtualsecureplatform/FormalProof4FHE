module
public import FormalProof4FHE.HasteBoots.WhirEtaBase

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirBetaCandidates
open WhirGoldFour (K)
open WhirEtaBase WhirEtaTransfer WhirEtaCounting
open WhirCandidateLedger (Candidate Candidates Slot)
open WhirAuxLinear (combine trap count Cross)
open WhirBooleanRows (weight decode)
open WhirPriorScalars (View Request Ready rate)
open WhirMultiProof (Cache)
open WhirSharedMachine (history shared)
open WhirAuxBatch (betaTag)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

/-- Each row has a separate list. The comparison uses a union over the
four lists, even when a witness is chosen after seeing beta and eta. -/
structure Table where
  xs : Fin (2^17) → K
  distinct : Function.Injective xs
  words : Fin 4 → Fin (2^17) → K
  weights : Fin 4 → ℕ → K
  sent : Fin 4 → Fin 4 → K

def book (t : Table) (u : Fin 4) : Candidates :=
  WhirCandidateLedger.fromCertificate (a := 17) (β := 0) (k := 2^15)
    (agr := LiftWhirAndGkr.round7AgreementUpper 2) (by exact initial)
    (by decide +kernel) (by decide) t.xs (t.words u) t.distinct

def actual (t : Table) (p : Candidate) := fun i => weight 15 (t.weights i) p
abbrev Index := Fin 4 × Slot
def gap (t : Table) (i : Index) := actual t ((book t i.1).slot i.2) - t.sent i.1
def anyTrap {F I : Type} [Field F] (a : I → Fin 4 → F) (z : F) := ∃ i, trap (a i) z
abbrev bad (t : Table) := anyTrap (gap t)

theorem traps {F I : Type} [Field F] [Fintype F] [Fintype I] (a : I → Fin 4 → F) :
    (univ.filter (anyTrap a)).card ≤ Fintype.card I * 3 := by
  let e := fun i => univ.filter (trap (a i))
  have sub : univ.filter (anyTrap a) ⊆ univ.biUnion e := by
    intro z hz
    obtain ⟨i,hi⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,smul_eq_mul,card_univ] using
    sum_le_sum (s := univ) (fun i _ => count (a i))

theorem bound (t : Table) : (univ.filter (bad t)).card ≤ 4 * 2^36 * 3 := by
  have h := traps (I := Index) (gap t)
  rw [show Fintype.card Index = 4 * 2^36 by simp [Index,Slot]] at h
  exact h

theorem different {F : Type} [Field F] (a b : Fin 4 → F) (z : F)
    (same : combine a z = combine b z) (ne : a ≠ b) : trap (a-b) z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨?_,i,sub_ne_zero.mpr hi⟩
  simp only [combine,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero]
  exact same

theorem separate {t : Table} {z : K} (clean : ¬ bad t z)
    (u : Fin 4) (p : Candidate) (h : (book t u).accepts p)
    (same : combine (actual t p) z = combine (t.sent u) z) :
    actual t p = t.sent u := by
  obtain ⟨i,rfl⟩ := (book t u).covers p h
  by_contra ne
  exact clean ⟨(u,i),different _ _ _ same ne⟩

structure Same (t : Table) (f : Frame) : Prop where
  domain : t.xs = f.xs
  words : ∀ u : Fin 4, t.words u = f.words u.castSucc

theorem member {t : Table} {f : Frame} (eq : Same t f) (e : Extraction f) (u : Fin 4) :
    (book t u).accepts (e.polys u.castSucc) := by
  refine ⟨e.deg _,univ.filter (fun i => ∀ j, (e.polys j).eval (f.xs i) = f.words j i),e.many,?_⟩
  intro j hj
  rw [eq.domain,eq.words]
  exact (mem_filter.mp hj).2 u.castSucc

theorem row_eq (d : ℕ) (a : Fin 4 → ℕ → NativeFields.Goldilocks)
    (p : Candidate) (t : Table) (u : Fin 4)
    (h : ∀ i, algebraMap NativeFields.Goldilocks K (a u i) = decode d p.coeff i) :
    (matrix d a t.weights t.sent).actual u = fun j => weight d (t.weights j) p := by
  funext j
  change (∑ i : Fin (2^d), a u i.val • t.weights j i.val) =
    WhirBooleanRows.dot d (decode d p.coeff) (t.weights j)
  rw [WhirBooleanRows.dot,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Algebra.smul_def,h]

theorem matrix_eq {f : Frame} (e : Extraction f) (t : Table) (u : Fin 4) :
    (cross e t.weights t.sent).actual u = actual t (e.polys u.castSucc) := by
  unfold cross actual
  exact row_eq 15 e.base (e.polys u.castSucc) t u (e.rows u)

theorem verified {t : Table} {f : Frame} (eq : Same t f) (e : Extraction f)
    {z : K} (clean : ¬ bad t z) (ok : WhirAuxBatch.Opened (cross e t.weights t.sent) z) :
    (cross e t.weights t.sent).actual = t.sent := by
  funext u
  have h := WhirAuxBatch.opened_checked ok u
  rw [matrix_eq e t u] at h ⊢
  exact separate clean u _ (member eq e u) h

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {r : ℕ} (profile : Digest) (plan : Fin r → Request) (table : Input → Cache → View r → Table)

def snapshot (pre : Input) (v : View r) (u : World) :=
  table pre (WhirStoppedCache.frozenCache step start q
    (WhirRowSearch.streamKey profile betaTag pre) u) v

theorem numeric : rate q (4 * 2^36 * 3) ≤ (q : ENNReal) * (1 / 2^215) := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  unfold rate
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^215 : ENNReal),
    ← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast (show (4 * 2^36 * 3)*2^215 ≤ WhirParameters.goldExt4Size by decide +kernel)

theorem charged :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^215) ∧
      ∀ u ∉ exc, ∀ pre post z,
        WhirGamma.completed profile betaTag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready profile pre plan u v →
          let t := snapshot step start q profile table pre v u
          ∀ f, Same t f → ∀ e : Extraction f,
            WhirAuxBatch.Opened (cross e t.weights t.sent) z →
            (cross e t.weights t.sent).actual = t.sent := by
  obtain ⟨e,sz,h⟩ := WhirStoppedCache.charge step start q profile betaTag plan
    (fun pre c v => bad (table pre c v)) (4 * 2^36 * 3) (fun pre c v => bound (table pre c v))
  refine ⟨e,sz.trans (numeric q),?_⟩
  intro u out pre post z done v ready t f eq witness ok
  exact verified eq witness (h u out pre post z done v ready) ok


end
end FormalProof4FHE.HasteBoots.WhirBetaCandidates
