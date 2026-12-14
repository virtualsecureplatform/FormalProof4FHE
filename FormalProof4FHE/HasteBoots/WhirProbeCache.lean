module
public import FormalProof4FHE.HasteBoots.WhirCacheTrial

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeCache
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirJointQueries (Log)
open WhirSharedMachine (history)
open WhirMerkleCache (cache cache_eq prefix_seen)
open WhirMultiProof (Cache Safe targets extWord)
open WhirShortCache (restrict)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q t : ℕ) (choose : Log (S ⊕ R) → Digest)

/-- Complete the observed seed bytes from the digests already in the cache. -/
def complete (h : Log (S ⊕ R)) (old : Cache) : Log (S ⊕ R) :=
  let keys := (WhirCompletion.keys h.2).filter (fun x => decide (WhirCompletion.eligible t x))
  let reveal := fun x => Observation.output x 0 ((List.ofFn ((old x).getD 0)).take 32)
  (h.1,keys.map reveal ++ h.2)

theorem complete_eq (i : ℕ) (u : World) :
    complete t (history step i start u) (cache step start i u) =
      WhirCompletion.full step start i t u := by
  unfold complete WhirCompletion.full WhirCompletion.extra
  dsimp only
  congr 2
  apply List.map_congr_left
  intro x hx
  have seen := (WhirCompletion.mem_keys _ _).mp (List.mem_filter.mp hx).1
  have eq : cache step start i u x = some (block u x 0 64) :=
    (cache_eq _ _ _ _ _ _).mpr ⟨seen,rfl⟩
  rw [eq]
  exact congrArg (Observation.output x 0) (WhirAttemptReceipt.take_bytes u x (by decide : 32 ≤ 64))

def cost (q : ℕ) := ((q+1 : ℕ) : ENNReal) * (q * ((max q (2^16) : ℕ) / (2 : ENNReal)^512))

def Matches (old final : Cache) (root : Digest) (b : ℕ) :=
  ∀ ctx round k, k ≤ 4 → extWord ctx round old root b k = extWord ctx round final root b k

theorem match_of_safe (i : Fin (q+1)) (u : World) (root : Digest) (b : ℕ)
    (safe : Safe (cache step start i u) (cache step start q u) root b) :
    Matches (restrict (cache step start i u)) (cache step start q u) root b := by
  have le : WhirCacheAgreement.Extends (cache step start i u) (cache step start q u) := by
    intro x d h
    rw [cache_eq] at h ⊢
    exact ⟨prefix_seen step start (Nat.le_of_lt_succ i.isLt) u x h.1,h.2⟩
  intro ctx round k hk
  rw [WhirShortCache.read _ _ _ _ _ _ hk]
  funext j l
  unfold extWord
  rw [WhirCacheAgreement.word_same _ _ le safe j.val j.isLt]

theorem protect (b : ℕ) (hb : b ≤ 15) :
    ∃ exc : Set World, law exc ≤ cost q ∧
      ∀ u ∉ exc, ∀ i : Fin (q+1), Matches (restrict (cache step start i u))
        (cache step start q u) (choose (WhirCompletion.full step start i t u)) b := by
  let risk (i : Fin (q+1)) := {u | ¬ Safe (cache step start i u) (cache step start q u)
    (choose (WhirCompletion.full step start i t u)) b}
  have each (i : Fin (q+1)) : law (risk i) ≤
      (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
    let pick := fun h old => targets old (choose (complete t h old)) b
    have le := Nat.le_of_lt_succ i.isLt
    have cap (u) : (WhirMerkleCache.chosen step start i pick u).card ≤ 2^16 := by
      exact (WhirMultiProof.target_bound _ _ _).trans ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hb)))
    refine (measure_mono ?_).trans ((WhirMerkleCache.bound step start i pick q _ le cap).trans ?_)
    · intro u h
      simp only [WhirMerkleCache.chosen,pick,complete_eq]
      exact Classical.byContradiction fun no => h ⟨fun c => no (.inl c),fun a => no (.inr a)⟩
    · gcongr
  refine ⟨⋃ i, risk i,(measure_iUnion_fintype_le law _).trans ?_,?_⟩
  · simpa only [cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ => each i
  intro u out i
  exact match_of_safe step start q i u _ _ (Classical.byContradiction fun h =>
    out (Set.mem_iUnion.mpr ⟨i,h⟩))

open WhirFoldTransfer (Attempt valid covered sample)
open WhirJointQueries (queryInput budget)
open WhirGoldFour (K)

variable {b k n : ℕ} (root : Fin n → Log (S ⊕ R) → Digest) (depth : Fin n → ℕ)
    (pick : Cache → Fin (q+1) → Log (S ⊕ R) → Attempt b k)

/-- Selectors may inspect any scalar replay fields. Their dependence on
the cache must factor through the roots recoverable before the probe. -/
def Local :=
  ∀ (old final : Cache) (i : Fin (q+1)) (h : Log (S ⊕ R)),
    (∀ j, Matches old final (root j (h.1,WhirCompletion.strip h.2)) (depth j)) →
    pick old i h = pick final i h

theorem uniform (small : ∀ j, depth j ≤ 15) (locality : Local q root depth pick)
    (fits : b ≤ 64) (w : K) (d g A : ℕ) :
    ∃ exc : Set World, law exc ≤ (n : ENNReal) * cost q + ((q+1 : ℕ) : ENNReal) *
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) ∧
      ∀ u ∉ exc, ∀ a : Attempt b k,
        728 < (queryInput a.seed a.nonce t).length →
        covered step start q (pick (cache step start q u)) t a u →
        valid w d t g a u → A ≤ (sample w d a.word a.alpha a.target).card * 2^k := by
  choose e sz ok using fun j => protect step start q t (root j) (depth j) (small j)
  let bad := fun i => {u | ∀ᶠ m in Filter.atTop,
    u ∈ WhirCacheTrial.event step start q pick w d t g A i m}
  refine ⟨(⋃ j, e j) ∪ (⋃ i, bad i),(measure_union_le _ _).trans
    (add_le_add ((measure_iUnion_fintype_le law e).trans ?_)
      ((measure_iUnion_fintype_le law bad).trans ?_)),?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun j _ => sz j
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ => WhirCacheTrial.trial step start q pick w d t g A i fits
  intro u out a long cover pass
  by_contra miss
  obtain ⟨i,free,stop⟩ := WhirFoldTransfer.first step start q t a u
  apply out
  right
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  filter_upwards [cover i free stop] with m eq
  have same := locality (restrict (cache step start i u)) (cache step start q u)
    i (WhirCompletion.ticket step start i t m u) (by
      intro j
      simp only [WhirCompletion.ticket,WhirCompletion.strip_pool]
      exact ok j u (fun h => out (.inl (Set.mem_iUnion.mpr ⟨j,h⟩))) i)
  simp only [WhirCacheTrial.event,Set.mem_ofPred_eq,same,eq]
  exact ⟨long,free,WhirFoldTransfer.hit pass miss⟩

end
end FormalProof4FHE.HasteBoots.WhirProbeCache
