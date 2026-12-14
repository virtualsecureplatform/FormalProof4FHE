module
public import FormalProof4FHE.HasteBoots.WhirDecodedReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirKeyCache
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Safe extWord)
open WhirSharedMachine (first history seen)
open WhirMerkleCache (cache protectedSet protected_card)
open WhirStoppedCache (frozenCache)
open WhirCacheAgreement (risk All Protected Extends)
open WhirForkCache (commits select)
open WhirAuxFork (read)
open WhirSharedPath (Instance sourceWord)
open WhirGoldFour (K)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

/-- Freeze on first contact, including a partial read, regardless of the key domain. -/
theorem locate (x : Input) (u : World) (hit : seen step x q start u = true) :
    ∃ i : Fin q, first step (history step i start u) = some x ∧
      frozenCache step start q x u = cache step start i u := by
  obtain ⟨j,hj⟩ := WhirSharedMachine.first_observation step x q start u hit
  let stop := fun (_ : ℕ) h => first step h = some x
  obtain ⟨lt,h⟩ := WhirCacheAgreement.cut_hit step start q stop u j hj
  exact ⟨⟨_,lt⟩,h,rfl⟩

theorem protect (choose : Input → Digest) (d : ℕ) (le : d ≤ 15) :
    ∃ exc : Set World, law exc ≤ risk q ∧
      ∀ u ∉ exc, ∀ x, seen step x q start u = true →
        Safe (frozenCache step start q x u) (cache step start q u) (choose x) d := by
  let e (i : Fin q) := {u | ¬ Safe (cache step start i u) (cache step start q u)
    (choose ((first step (history step i start u)).getD [])) d}
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have each (i : Fin q) : law (e i) ≤ (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
      refine (WhirMerkleCache.safety step start i q d i.isLt.le
        (fun h _ => choose ((first step h).getD []))).trans ?_
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply ENNReal.div_le_div_right
      have h : (2:ℕ)^(d+1)-1 ≤ 2^16 :=
        (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast max_le_max i.isLt.le h
    simpa only [risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => each i)
  intro u out x hx
  obtain ⟨i,hi,eq⟩ := locate step start q x u hx
  rw [eq]
  by_contra bad
  apply out
  exact Set.mem_iUnion.mpr ⟨i,by simpa only [e,Set.mem_ofPred_eq,hi,Option.getD_some] using bad⟩

variable (pr ctx : Digest)

theorem parent_same {x : Input} {c f : Cache} (le : Extends c f)
    (safe : Safe c f (read pr x) 0) : select pr x c = select pr x f := by
  have eq : WhirSeedOrder.recover c (read pr x) = WhirSeedOrder.recover f (read pr x) :=
    WhirCacheAgreement.resolve_same id [] le safe
      (WhirMultiProof.target_mem (h := 0) (i := 0) le_rfl (by decide))
  unfold select WhirAuxFork.lookup
  rw [eq]

theorem parents :
    ∃ exc : Set World, law exc ≤ 4 * risk q ∧
      ∀ u ∉ exc, ∀ x, seen step x q start u = true →
        let old := frozenCache step start q x u
        All (commits ctx (select pr x old)) old (cache step start q u) := by
  let choose := fun h old => commits ctx (select pr ((first step h).getD []) old)
  let bad (j : Fin 4) (i : Fin q) := {w |
    let old := cache step start i w
    let c := choose (history step i start w) old
    ¬ Protected old (cache step start q w) c.ctx (c.roots j) 15}
  have each (j : Fin 4) : law (⋃ i, bad j i) ≤ risk q := by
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
    simpa only [risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => one i)
  refine ⟨⋃ j, ⋃ i, bad j i,(measure_iUnion_fintype_le law _).trans ?_,?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (s := univ) (fun j _ => each j)
  intro u out x hx old
  refine ⟨WhirCacheAgreement.extends_final step start q x u,?_⟩
  intro j
  obtain ⟨i,hi,eq⟩ := locate step start q x u hx
  by_contra no
  apply out
  refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  simpa only [bad,Set.mem_ofPred_eq,choose,hi,Option.getD_some,old,eq] using no

theorem extension {c f : Cache} {root : Digest} {b : ℕ} (le : Extends c f)
    (safe : Safe c f root b) (round k : ℕ) :
    extWord ctx round c root b k = extWord ctx round f root b k := by
  funext i j
  unfold extWord
  rw [WhirCacheAgreement.word_same _ _ le safe i.val i.isLt]

/-- The selectors are fixed functions of the raw key. They do not see the answer. -/
structure Selectors where
  mask : Input → Digest
  first : Input → Digest
  second : Input → Digest
  third : Input → Digest

variable (d : Selectors)

structure Agree (x : Input) (c f : Cache) : Prop where
  parent : select pr x c = select pr x f
  base : ∀ i : Instance, i.commitments = commits ctx (select pr x f) →
    i.maskRoot = d.mask x → ∀ eta : K, sourceWord i c eta = sourceWord i f eta
  first : extWord ctx 1 c (d.first x) 13 3 = extWord ctx 1 f (d.first x) 13 3
  second : extWord ctx 2 c (d.second x) 12 3 = extWord ctx 2 f (d.second x) 12 3
  third : extWord ctx 3 c (d.third x) 13 1 = extWord ctx 3 f (d.third x) 13 1

theorem simultaneous :
    ∃ exc : Set World, law exc ≤ 9 * risk q ∧
      ∀ u ∉ exc, ∀ x, seen step x q start u = true →
        Agree pr ctx d x (frozenCache step start q x u) (cache step start q u) := by
  obtain ⟨a,sa,ha⟩ := parents step start q pr ctx
  obtain ⟨b,sb,hb⟩ := protect step start q (read pr) 0 (by decide)
  obtain ⟨c,sc,hc⟩ := protect step start q d.mask 15 (by decide)
  obtain ⟨e,se,he⟩ := protect step start q d.first 13 (by decide)
  obtain ⟨f,sf,hf⟩ := protect step start q d.second 12 (by decide)
  obtain ⟨g,sg,hg⟩ := protect step start q d.third 13 (by decide)
  refine ⟨a ∪ (b ∪ (c ∪ (e ∪ (f ∪ g)))),?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add sa ((measure_union_le _ _).trans
      (add_le_add sb ((measure_union_le _ _).trans (add_le_add sc
        ((measure_union_le _ _).trans (add_le_add se ((measure_union_le _ _).trans
          (add_le_add sf sg))))))))).trans ?_)
    exact le_of_eq (by ring)
  intro u out x hx
  simp only [Set.mem_union,not_or] at out
  obtain ⟨na,nb,nc,ne,nf,ng⟩ := out
  have h := ha u na x hx
  have sel := parent_same pr h.1 (hb u nb x hx)
  refine ⟨sel,?_,extension ctx h.1 (he u ne x hx) _ _,
    extension ctx h.1 (hf u nf x hx) _ _,extension ctx h.1 (hg u ng x hx) _ _⟩
  intro i cm root eta
  apply WhirDigestReads.mixed_eq
  apply WhirDigestReads.stable
  · rw [cm,← sel]
    exact h
  · rw [root]
    exact hc u nc x hx

theorem numeric (hq : q ≤ 2^46) : 9 * risk q ≤ 1 / 2^370 := by
  have hm : max q (2^16) ≤ 2^46 := max_le hq (by decide +kernel)
  have hd : ((max q (2^16) : ℕ) : ENNReal) ≤ 2^46 := by exact_mod_cast hm
  have he : (q : ENNReal) ≤ 2^46 := by exact_mod_cast hq
  unfold risk
  have nine : (9 : ENNReal) ≤ 2^4 := by norm_num
  refine (mul_le_mul nine (mul_le_mul he (mul_le_mul he
    (ENNReal.div_le_div_right hd _) bot_le bot_le) bot_le bot_le) bot_le bot_le).trans ?_
  apply le_of_eq
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness),
    ← pow_add,← pow_add,← pow_add,← pow_add,mul_one]

open WhirProofLoop (Word)
open WhirAuxFork (Parent)
open WhirPriorScalars (View Request Ready rate)
open WhirRowSearch (streamKey)
open WhirSharedMachine (shared)

structure Decoded where
  parent : Parent
  base : K → Word 15 2
  first : Word 13 3
  second : Word 12 3
  third : Word 13 1

def decode (x : Input) (c : Cache) : Decoded :=
  let a := select pr x c
  let i : Instance := ⟨commits ctx a,fun _ => ⟨0,0,0⟩,0,d.mask x,0⟩
  ⟨a,sourceWord i c,extWord ctx 1 c (d.first x) 13 3,
    extWord ctx 2 c (d.second x) 12 3,extWord ctx 3 c (d.third x) 13 1⟩

theorem same {x : Input} {c f : Cache} (h : Agree pr ctx d x c f) :
    decode pr ctx d x c = decode pr ctx d x f := by
  unfold decode
  simp only [h.parent,h.first,h.second,h.third]
  exact congrArg (fun b => Decoded.mk (select pr x f) b _ _ _)
    (funext (h.base ⟨commits ctx (select pr x f),fun _ => ⟨0,0,0⟩,0,d.mask x,0⟩ rfl rfl))

def Stable (w : World) := ∀ x, seen step x q start w = true →
  decode pr ctx d x (frozenCache step start q x w) = decode pr ctx d x (cache step start q w)

theorem stability (hq : q ≤ 2^46) :
    law {w | ¬ Stable step start q pr ctx d w} ≤ 1 / 2^370 := by
  obtain ⟨e,sz,ok⟩ := simultaneous step start q pr ctx d
  refine (measure_mono ?_).trans (sz.trans (numeric q hq))
  exact fun w bad => Classical.byContradiction fun out =>
    bad (fun x hx => same pr ctx d (ok w out x hx))

/-- Charge predicates of the final decoded words against fresh scalar samples.
Stability is common to every tag and plan, so it is paid only once. -/
theorem charge {r : ℕ} (tag : Input) (plan : Fin r → Request)
    (bad : Input → Decoded → View r → K → Prop)
    (E : ℕ) (small : ∀ pre c v, (univ.filter (bad pre c v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ rate q E ∧
      ∀ u ∉ exc, Stable step start q pr ctx d u → ∀ pre post z,
        WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2 →
        ∀ v, Ready pr pre plan u v →
          ¬ bad pre (decode pr ctx d (streamKey pr tag pre) (cache step start q u)) v z := by
  obtain ⟨exc,sz,ok⟩ := WhirStoppedCache.charge step start q pr tag plan
    (fun pre c => bad pre (decode pr ctx d (streamKey pr tag pre) c)) E
    (fun pre _ v => small pre _ v)
  refine ⟨exc,sz,?_⟩
  intro u out stable pre post z done v ready
  rw [← stable _ (WhirGamma.completed_observed step start pr q done).1]
  exact ok u out pre post z done v ready

end
end FormalProof4FHE.HasteBoots.WhirKeyCache
