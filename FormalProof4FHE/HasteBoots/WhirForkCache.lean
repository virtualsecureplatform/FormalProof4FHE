module
public import FormalProof4FHE.HasteBoots.WhirAuxFork

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirForkCache
open WhirAuxFork (Parent child Observed lookup)
open WhirGoldFour (K)
open WhirCacheAgreement (All Commitments oldAt Protected)
open WhirMerkleCache (cache protectedSet protected_card)
open WhirSharedMachine (shared history first)
open WhirRowSearch (streamKey)
open WhirMultiProof (Cache)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

variable (pr ctx : Digest)

def commits (a : Parent) : Commitments :=
  let roots := a.fields.2.2.2
  ⟨ctx,![roots.1,roots.2.1,roots.2.2.1,roots.2.2.2]⟩

def fallback : Parent := ⟨[],by simp,default⟩
def select (x : Input) (old : Cache) := (lookup pr old x).getD fallback

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

def budget (q : ℕ) := WhirSeedOrder.risk q + WhirSeedOrder.risk q + 4 * WhirCacheAgreement.risk q

def Bound (w : World) :=
  ∀ a, Observed pr a w step start q →
  ∀ pre tag post z, (child pr a w).input <+: pre →
    WhirGamma.completed pr tag pre post z (shared w) (history step q start w).2 →
    let old := oldAt step start q pr tag pre w
    select pr pre old = a ∧ All (commits ctx a) old (cache step start q w)

/-- A single protection bound covers all challenge labels and all observed parents. -/
theorem sound :
    ∃ exc : Set World, law exc ≤ budget q ∧ ∀ w ∉ exc, Bound pr ctx step start q w := by
  let choose := fun h old => commits ctx (select pr ((first step h).getD []) old)
  let bad (j : Fin 4) (i : Fin q) := {w |
    let old := cache step start i w
    let c := choose (history step i start w) old
    ¬ Protected old (cache step start q w) c.ctx (c.roots j) 15}
  have each (j : Fin 4) : law (⋃ i, bad j i) ≤ WhirCacheAgreement.risk q := by
    refine (measure_iUnion_fintype_le law _).trans ?_
    have one (i : Fin q) : law (bad j i) ≤
        (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
      refine (measure_mono ?_).trans ((WhirMerkleCache.bound step start i
        (fun h old => protectedSet (choose h old).ctx ((choose h old).roots j) 15 old)
        q (max q (2^16)) i.isLt.le
        (fun _ => (protected_card _ _ _ _).trans (le_max_right _ _))).trans ?_)
      · intro w h
        by_contra no
        exact h ⟨fun c => no (.inl c),fun c => no (.inr c)⟩
      rw [max_eq_right (i.isLt.le.trans (le_max_left q (2^16)))]
    simpa only [WhirCacheAgreement.risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => one i)
  obtain ⟨e,sz,parent⟩ := WhirAuxFork.sound pr step start q
  refine ⟨e ∪ ⋃ j, ⋃ i, bad j i,(measure_union_le _ _).trans
    (add_le_add sz ((measure_iUnion_fintype_le law _).trans ?_)),?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (s := univ) (fun j _ => each j)
  intro w out a obs pre tag post z pref done old
  obtain ⟨more,rfl⟩ := pref
  let pre := (child pr a w).input ++ more
  have found : select pr pre old = a := by
    have h : lookup pr old pre = some a := parent w (fun h => out (.inl h)) a obs more tag post z done
    rw [select,h,Option.getD_some]
  refine ⟨found,WhirCacheAgreement.extends_final step start q _ w,?_⟩
  intro j
  let x := streamKey pr tag pre
  let stop := fun (_ : ℕ) h => first step h = some x
  obtain ⟨k,hk⟩ := WhirSharedMachine.first_observation step x q start w
    (WhirGamma.completed_observed step start pr q done).1
  obtain ⟨lt,hit⟩ := WhirCacheAgreement.cut_hit step start q stop w k hk
  let i : Fin q := ⟨WhirMerkleCache.cut step start stop q w,lt⟩
  change first step (history step i start w) = some x at hit
  have same : select pr x old = a := by
    obtain ⟨rest,eq⟩ := WhirAuxFork.child_header pr a w
    have r : WhirAuxFork.read pr x = WhirAuxFork.read pr pre := by
      unfold x pre
      rw [WhirAuxFork.prefix_key,eq,List.append_assoc,List.append_assoc,
        WhirAuxFork.quoted,List.append_assoc,WhirAuxFork.quoted]
    unfold select lookup at found ⊢
    rwa [r]
  by_contra no
  apply out
  exact .inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,by
    change ¬ Protected old (cache step start q w) _ ((choose (history step i start w) old).roots j) 15
    unfold choose
    rw [hit,Option.getD_some,same]
    exact no⟩⟩)

theorem numeric (hq : q ≤ 2^128) :
    budget q ≤ (q : ENNReal) * (1 / 2^254) + q * (1 / 2^254) := by
  have small : WhirSeedOrder.risk q ≤ WhirCacheAgreement.risk q := by
    unfold WhirSeedOrder.risk WhirCacheAgreement.risk
    apply mul_le_mul_of_nonneg_left _ bot_le
    by_cases h : q = 0
    · simp [h]
    have le : (1 : ENNReal) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have big : (q : ENNReal) ≤ (max q (2^16) : ℕ) := by exact_mod_cast le_max_left q (2^16)
    exact (ENNReal.div_le_div_right big _).trans (le_mul_of_one_le_left bot_le le)
  have four := WhirCacheAgreement.numeric q hq
  refine add_le_add ((add_le_add small small).trans (le_trans ?_ four)) four
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) bot_le

end
end FormalProof4FHE.HasteBoots.WhirForkCache
