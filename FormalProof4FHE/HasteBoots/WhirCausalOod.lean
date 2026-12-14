module
public import FormalProof4FHE.HasteBoots.WhirKeyCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalOod
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOodBinding (Root Config clash pointTag select polynomial)
open WhirCandidateLedger (Candidate)
open WhirMultiProof (Cache extWord)
open WhirSharedMachine (shared history)
open WhirMerkleCache (cache)
open WhirCacheAgreement (risk)
open WhirPriorScalars (rate)
open WhirRowSearch (streamKey)
open WhirRootReader (digest)
open WhirCosetEvaluation (domain)
open LiftWhirAndGkr (bjListSize)
open scoped Classical
noncomputable section

variable {b k d t g : ℕ}

/-- Keep the actual domain width when enumerating candidates. -/
theorem count (r : Root d) (s : Finset Candidate) (h : ∀ p ∈ s, r.book.accepts p) :
    s.card ≤ bjListSize r.b r.k := by
  have small : WhirTaylor.small r.cert := by
    have n : 2^(r.b+r.k) ≤ (2:ℕ)^20 := Nat.pow_le_pow_right (by decide) r.width
    have cap := (WhirClassicalRounds.numeric r.cert).1.1.trans
      (WhirClassicalRounds.numeric r.cert).1.2.1
    unfold WhirTaylor.small NativeFields.goldilocksModulus
    omega
  refine WhirTaylor.gold_list r.cert r.limit small (domain r.w (r.b+r.k)) r.flat ?_ s h
  simpa using WhirCosetEvaluation.injective (b := r.b+r.k) (k := 0)
    (w := r.w) WhirGoldFour.two (by have := r.width; omega) r.pos r.half

def cap (b k d : ℕ) := bjListSize b k * bjListSize b k * (2^d-1)

theorem collision (r : Root d) : (univ.filter (clash d r.book)).card ≤ cap r.b r.k d := by
  let s := (univ.image r.book.slot).filter r.book.accepts
  have hit (p : Candidate) (h : r.book.accepts p) : p ∈ s := by
    obtain ⟨i,rfl⟩ := r.book.covers p h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),h⟩
  have le := count r s (fun _ hp => (mem_filter.mp hp).2)
  refine (WhirOodBinding.collision_count d r.book.accepts (fun i : ↥s => i.val)
    (fun p h => ⟨⟨p,hit p h⟩,rfl⟩)).trans ?_
  rw [Fintype.card_prod,Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul le le)

def Unique (r : Root d) (z : K) :=
  ∀ a, r.near a → ∀ y, WhirCosetEvaluation.value d a z = y →
    select d r.book z y = polynomial d a

theorem binds {r : Root d} {z : K} (ok : ¬ clash d r.book z) : Unique r z := by
  intro a near y eq
  exact WhirOodBinding.select_eq ok
    ⟨WhirOodBinding.listed _ _ near,WhirOodBinding.degree _ _,
      (WhirOodBinding.value_eq (WhirOodBinding.degree d a)
        (WhirOodBinding.represents_poly d a) z).symm.trans eq⟩

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (round : ℕ) (cfg : Config b k d t g)

def root (c : Cache) (xs : Input) := cfg.src (extWord ctx (round+1) c (digest xs) b k)

def Bound (u : World) :=
  ∀ xs post z, WhirGamma.completed pr pointTag xs post z (shared u) (history step q start u).2 →
    Unique (root ctx round cfg (cache step start q u) xs) z

/-- Charge the point against the final extension word even when the
first request to its scalar stream occurs before the verifier starts. -/
theorem unique (width : b ≤ 15) :
    ∃ exc : Set World, law exc ≤ risk q + rate q (cap b k (d+k)) ∧
      ∀ u ∉ exc, Bound step start q pr ctx round cfg u := by
  let find := fun x => digest (Function.invFun (streamKey pr pointTag) x)
  obtain ⟨e,se,he⟩ := WhirKeyCache.protect step start q find b width
  obtain ⟨f,sf,hf⟩ := WhirStoppedCache.charge step start q pr pointTag
    (Fin.elim0 : Fin 0 → WhirPriorScalars.Request)
    (fun xs c _ => clash (d+k) (root ctx round cfg c xs).book)
    (cap b k (d+k)) (fun xs c _ => collision (root ctx round cfg c xs))
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro u out xs post z done
  have safe := he u (fun h => out (.inl h)) _
    (WhirGamma.completed_observed step start pr q done).1
  simp only [find,Function.leftInverse_invFun (WhirRowSearch.injective pr pointTag) xs] at safe
  have same := WhirKeyCache.extension ctx
    (WhirCacheAgreement.extends_final step start q _ u) safe (round+1) k
  unfold root
  rw [← same]
  exact binds (hf u (fun h => out (.inr h)) xs post z done Fin.elim0 (fun i => Fin.elim0 i))

def loss (q : ℕ) :=
  (risk q + rate q (cap 13 3 13)) +
  ((risk q + rate q (cap 12 3 10)) + (risk q + rate q (cap 13 1 7)))

theorem numeric (hq : q ≤ 2^46) : loss q ≤ 1 / 2^132 := by
  let n := cap 13 3 13 + (cap 12 3 10 + cap 13 1 7)
  have size : 2^46 * n * 2^134 ≤ 3 * WhirParameters.goldExt4Size := by
    unfold n cap bjListSize WhirParameters.goldExt4Size
    decide +kernel
  have rates : rate q n ≤ 3 / 2^134 := by
    unfold rate
    have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
    rw [← mul_div_assoc,ENNReal.div_le_iff (by positivity) (by finiteness),
      mul_comm (3 / 2^134 : ENNReal),← mul_div_assoc,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),
      mul_comm (WhirParameters.goldExt4Size : ENNReal)]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hq)).trans size
  have add (a b : ℕ) : rate q (a+b) = rate q a + rate q b := by
    rw [rate,rate,rate,Nat.cast_add,ENNReal.add_div,mul_add]
  have cacheLoss : 3 * risk q ≤ 1 / 2^134 :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3 : ENNReal) ≤ 9) bot_le).trans
      ((WhirKeyCache.numeric q hq).trans (ENNReal.div_le_div_left
        (pow_le_pow_right₀ (by norm_num : (1 : ENNReal) ≤ 2) (by decide : 134 ≤ 370)) _))
  have eq : loss q = 3 * risk q + rate q n := by
    unfold loss n
    rw [add,add]
    ring
  rw [eq]
  refine (add_le_add cacheLoss rates).trans ?_
  rw [← ENNReal.add_div]
  apply le_of_eq
  rw [ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness),
    show (1+3 : ENNReal) = 2^2 by norm_num,← pow_add,mul_one]

open WhirProofLoop (Stage Output roundProgram Proof)
open WhirForkExecution (Passed Check split returned sampled)
open WhirOodBinding (Edge Auxiliary)
open WhirSharedSumcheck (State)
open WhirContinuation (Trace)

variable {u : World} {fuel : ℕ}

theorem round_ok {j B D T : ℕ} {edge : Edge S R q B j D T g}
    {s : State K} {pre : Input} {p : Stage j} {out : Output j} {opening : List ℕ → Check Unit}
    (h : Bound step start q edge.profile ctx round cfg u)
    (ok : Passed u (history step q start u).2
      (roundProgram round fuel q edge s pre p opening) out) :
    Unique (cfg.src (extWord ctx (round+1) (cache step start q u) p.msg.nextRoot b k))
      out.reply.z := by
  obtain ⟨xs,_,rest⟩ := split ok
  obtain ⟨rep,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨pt,hp,rest⟩ := split ex
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have found := h _ _ _ (sampled edge.profile fuel hp)
  rw [root,WhirRootReader.digest_eq] at found
  exact found

variable (aux : Auxiliary S R q g)

def Checks (c : Cache) (p : Proof) (tr : Trace) :=
  Unique (aux.second.src (extWord ctx 1 c p.initial.msg.nextRoot 13 3)) tr.first.reply.z ∧
  Unique (aux.third.src (extWord ctx 2 c p.second.msg.nextRoot 12 3)) tr.second.reply.z ∧
  Unique (aux.last.src (extWord ctx 3 c p.third.msg.nextRoot 13 1)) tr.third.reply.z

/-- All three checks use the actual final cache of the machine. No reader,
timing, query-order or cross-world agreement premise is required. -/
theorem continuation :
    ∃ exc : Set World, law exc ≤ loss q ∧ ∀ w ∉ exc,
      ∀ fuel i data beta eta pre p tab tr,
        Passed w (history step q start w).2
          (WhirContinuation.program aux fuel i data beta eta pre p tab) tr →
        Checks q ctx aux (cache step start q w) p tr := by
  obtain ⟨e,se,he⟩ := unique step start q aux.first.profile ctx 0 aux.second.toConfig (by decide)
  obtain ⟨f,sf,hf⟩ := unique step start q aux.second.profile ctx 1 aux.third.toConfig (by decide)
  obtain ⟨g,sg,hg⟩ := unique step start q aux.third.profile ctx 2 aux.last (by decide)
  refine ⟨e ∪ (f ∪ g),(measure_union_le _ _).trans
    (add_le_add se ((measure_union_le _ _).trans (add_le_add sf sg))),?_⟩
  intro w out fuel i data beta eta pre p tab tr ok
  obtain ⟨x,hx,rest⟩ := split ok
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  exact ⟨round_ok step start q ctx 0 _ (he w (fun h => out (.inl h))) hx,
    round_ok step start q ctx 1 _ (hf w (fun h => out (.inr (.inl h)))) hy,
    round_ok step start q ctx 2 _ (hg w (fun h => out (.inr (.inr h)))) hz⟩

end
end FormalProof4FHE.HasteBoots.WhirCausalOod
