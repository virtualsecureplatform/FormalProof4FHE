module
public import FormalProof4FHE.HasteBoots.WhirStoppedCache
public import FormalProof4FHE.HasteBoots.WhirAuthenticatedChain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCacheAgreement
open WhirMerkleCache WhirStoppedCache WhirMultiProof WhirSharedMachine
open WhirAuthenticatedChain (Snapshot)
open WhirRowSearch (streamKey)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript OracleMachine MeasureTheory Finset
open scoped Classical
noncomputable section

def Extends (old final : Cache) := ∀ x d, old x = some d → final x = some d

variable {old final : Cache} {root : Digest} {depth : ℕ}

theorem resolve_same {P : Type} (enc : P → Input) (fallback : P) (le : Extends old final)
    (safe : Safe old final root depth) {d : Digest} (mem : d ∈ targets old root depth) :
    resolve old enc fallback d = resolve final enc fallback d := by
  have e : (fun x => old (enc x) = some d) = (fun x => final (enc x) = some d) := by
    funext x
    exact propext ⟨le _ _,fun h => Classical.byContradiction fun no => safe.stable ⟨_,_,mem,h,no⟩⟩
  let choose := fun (f : P → Prop) => if h : ∃ x, f x then h.choose else fallback
  exact congrArg choose e

theorem frozen_same (le : Extends old final) (safe : Safe old final root depth)
    (h i : ℕ) (dh : h ≤ depth) (lt : i < 2^h) :
    frozen old root depth h i = frozen final root depth h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ] at lt
    have l : i/2 < 2^h := by omega
    rw [frozen,frozen,resolve_same _ _ le safe (target_mem (by omega : h ≤ depth) l),
      ih _ (by omega) l]

theorem word_same {P : Type} (enc : ℕ → P → Input) (fallback : P)
    (le : Extends old final) (safe : Safe old final root depth) (i : ℕ) (lt : i < 2^depth) :
    word enc fallback old root depth i = word enc fallback final root depth i := by
  rw [word,word,resolve_same _ _ le safe (target_mem (le_refl depth) lt),
    frozen_same le safe _ i le_rfl lt]

def Protected (old final : Cache) (ctx commit : Digest) (depth : ℕ) :=
  ¬ Collision old ∧ ¬ Adds old final (protectedSet ctx commit depth old)

theorem descriptor {ctx commit : Digest} (le : Extends old final)
    (h : Protected old final ctx commit depth) :
    metadata ctx old commit = metadata ctx final commit ∧
      Safe old final (metadata ctx old commit).tree depth := by
  have top : Safe old final commit 0 := by
    refine ⟨h.1,?_⟩
    rintro ⟨x,d,hd,hf,ho⟩
    have he : d = commit := by simpa [targets,frozen] using hd
    exact h.2 ⟨x,d,Finset.mem_insert.mpr (.inl he),hf,ho⟩
  refine ⟨resolve_same _ _ le top (target_mem (h := 0) (i := 0) le_rfl (by decide)),h.1,?_⟩
  rintro ⟨x,d,hd,hf,ho⟩
  exact h.2 ⟨x,d,Finset.mem_insert.mpr (.inr hd),hf,ho⟩

variable {S A : Type} (step : S → Command S A) (start : S) (q : ℕ)

theorem extends_final (key : Input) (u : World) :
    Extends (frozenCache step start q key u) (cache step start q u) := by
  intro x d hx
  unfold frozenCache before at hx
  rw [cache_eq] at hx ⊢
  exact ⟨prefix_seen step start (cut_le step start _ q u) u x hx.1,hx.2⟩

variable (profile : Digest) (tag : Input)
def oldAt (pre : Input) (u : World) :=
  frozenCache step start q (streamKey profile tag pre) u

theorem cut_hit (stop : ℕ → ((S ⊕ A) × List Observation) → Prop) (u : World)
    (j : Fin q) (hit : stop j (history step j start u)) :
    let i := cut step start stop q u
    i < q ∧ stop i (history step i start u) := by
  have lt : cut step start stop q u < q :=
    lt_of_le_of_lt (Nat.find_min' (exists_cut step start stop q u) (.inr hit)) j.isLt
  exact ⟨lt,(Nat.find_spec (exists_cut step start stop q u)).resolve_left lt.ne⟩

theorem probe_prefix (pre : Input) (u : World)
    (seenKey : seen step (streamKey profile tag pre) q start u = true) :
    ∃ i : Fin q, WhirRowReplay.select profile tag step (history step i start u) = pre ∧
      oldAt step start q profile tag pre u = cache step start i u := by
  let x := streamKey profile tag pre
  let stop := fun (_ : ℕ) h => first step h = some x
  let i := cut step start stop q u
  obtain ⟨j,hit⟩ := first_observation step _ q start u seenKey
  obtain ⟨lt,found⟩ := cut_hit step start q stop u j hit
  change first step (history step i start u) = some x at found
  refine ⟨⟨i,lt⟩,?_,rfl⟩
  change WhirRowReplay.select profile tag step (history step i start u) = pre
  rw [WhirRowReplay.select,found,Option.getD_some]
  exact Function.leftInverse_invFun (WhirRowSearch.injective profile tag) pre

def risk (q : ℕ) := (q : ENNReal) * ((q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512))

theorem protect (ctx commit : Input → Digest) :
    ∃ exc : Set World, law exc ≤ risk q ∧ ∀ u ∉ exc, ∀ pre post z,
      WhirGamma.completed profile tag pre post z (shared u) (history step q start u).2 →
      Protected (oldAt step start q profile tag pre u) (cache step start q u)
        (ctx pre) (commit pre) 15 := by
  let choose := WhirRowReplay.select profile tag step
  let e (i : Fin q) := {u | let pre := choose (history step i start u);
                          ¬ Protected (cache step start i u) (cache step start q u) (ctx pre) (commit pre) 15}
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have each (i : Fin q) : law (e i) ≤ (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
      refine (measure_mono ?_).trans ((WhirMerkleCache.bound step start i
        (fun h => protectedSet (ctx (choose h)) (commit (choose h)) 15) q (max q (2^16)) i.isLt.le
        (fun _ => (protected_card _ _ _ _).trans (le_max_right _ _))).trans ?_)
      · intro u h
        by_contra no
        exact h ⟨fun c => no (.inl c),fun c => no (.inr c)⟩
      rw [max_eq_right (i.isLt.le.trans (le_max_left q (2^16)))]
    simpa only [risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => each i)
  intro u out pre post z done
  obtain ⟨i,hp,eq⟩ := probe_prefix step start q profile tag pre u
    (WhirGamma.completed_observed step start profile q done).1
  by_contra h
  apply out
  apply Set.mem_iUnion.mpr
  refine ⟨i,?_⟩
  simp only [e,choose,Set.mem_ofPred_eq,hp,← eq]
  exact h


structure Commitments where
  ctx : Digest
  roots : Fin 4 → Digest

def All (c : Commitments) (old final : Cache) :=
  Extends old final ∧ ∀ i, Protected old final c.ctx (c.roots i) 15

theorem four (commits : Input → Commitments) :
    ∃ exc : Set World, law exc ≤ 4 * risk q ∧ ∀ u ∉ exc, ∀ pre post z,
      WhirGamma.completed profile tag pre post z (shared u) (history step q start u).2 →
      All (commits pre) (oldAt step start q profile tag pre u) (cache step start q u) := by
  choose e sz ok using fun i => protect step start q profile tag (fun a => (commits a).ctx)
    (fun a => (commits a).roots i)
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (s := univ) (fun i _ => sz i)
  intro u out pre post z done
  exact ⟨extends_final step start q _ u,
    fun i => ok i u (fun h => out (Set.mem_iUnion.mpr ⟨i,h⟩)) pre post z done⟩

theorem numeric (le : q ≤ 2^128) : 4 * risk q ≤ (q : ENNReal) * (1 / 2^254) := by
  have hm : max q (2^16) ≤ 2^128 := max_le le (by decide +kernel)
  have hd : ((max q (2^16) : ℕ) : ENNReal) ≤ 2^128 := by exact_mod_cast hm
  have he : (q : ENNReal) ≤ 2^128 := by exact_mod_cast le
  unfold risk
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul he (ENNReal.div_le_div_right hd _) bot_le bot_le) bot_le).trans ?_
  apply le_of_eq
  rw [← mul_div_assoc,← mul_div_assoc,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness)]
  rw [show (4 : ENNReal) = 2^2 by norm_num,← pow_add,← pow_add,← pow_add,mul_one]


end
end FormalProof4FHE.HasteBoots.WhirCacheAgreement
