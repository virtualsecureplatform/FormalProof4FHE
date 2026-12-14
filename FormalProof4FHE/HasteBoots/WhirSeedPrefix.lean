module
public import FormalProof4FHE.HasteBoots.WhirAttemptReceipt

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSeedPrefix
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMerkleCache (prior prior_card prior_mem hit charge onset past stable cache_eq prefix_seen)
open WhirSharedMachine (history seen first)
open WhirJointQueries (powInput seedPhase Nonce)
open WhirAttemptReceipt (Match Available Current take_bytes)
open scoped Classical
noncomputable section

def pad (k : ℕ) (xs : Input) (tail : Fin (64-k) → Byte) : Digest :=
  fun j => if lt : j.val < k then xs[j.val]?.getD 0 else tail ⟨j.val-k,by omega⟩

def expand (k : ℕ) (s : Finset Input) :=
  s.biUnion fun xs => univ.image (pad k xs)

theorem includes {k : ℕ} {s : Finset Input} {u : World} {x : Input}
    (mem : bytes u x 0 k ∈ s) : block u x 0 64 ∈ expand k s := by
  refine mem_biUnion.mpr ⟨_,mem,mem_image.mpr ⟨block u x k (64-k),mem_univ _,?_⟩⟩
  funext j
  unfold pad
  split
  next lt => simp [bytes,lt,block]
  next ge =>
    simp only [block,zero_add]
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt ge)]

theorem size (k : ℕ) (s : Finset Input) : (expand k s).card ≤ s.card * 256^(64-k) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ s, 256^(64-k) := by
      apply sum_le_sum
      intro xs _
      exact card_image_le.trans (by simp [Byte])
    _ = _ := by simp

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q k : ℕ)

def predictions (i : ℕ) (u : World) :=
  (range (i+1)).image fun j =>
    (WhirAttemptKey.decode 0 (WhirFirstTouch.input step (history step j start u).1)).1

def earlier (i : ℕ) (u : World) :=
  (prior step start i u).image (fun d => (List.ofFn d).take k)

def risk (q k : ℕ) := (q : ENNReal) * (q / (2 : ENNReal)^(8*k))

theorem bounded (hk : k ≤ 64) (targets : Fin q → World → Finset Input)
    (cap : ∀ i u, (targets i u).card ≤ q)
    (fixed : ∀ (i : Fin q) u v, (past step start i v).run = (past step start i u).run →
      targets i v = targets i u) :
    law (⋃ i : Fin q, hit step start i (fun u => expand k (targets i u))) ≤ risk q k := by
  refine (measure_iUnion_fintype_le law _).trans ?_
  have each (i : Fin q) : law (hit step start i (fun u => expand k (targets i u))) ≤
      (q : ENNReal) / 2^(8*k) := by
    refine (charge step start i (q*256^(64-k)) _ (fun u =>
      (size k _).trans (Nat.mul_le_mul_right _ (cap i u))) (fun u v eq =>
        congrArg (expand k) (fixed i u v eq))).trans ?_
    apply le_of_eq
    rw [Nat.cast_mul,Nat.cast_pow,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness),mul_comm (2^(8*k) : ENNReal),mul_comm (2^512 : ENNReal),mul_assoc]
    congr 1
    rw [show ((256 : ℕ) : ENNReal) = 2^8 by norm_num,← pow_mul,← pow_add]
    congr 1
    omega
  simpa only [risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => each i)

def guess := ⋃ i : Fin q, hit step start i (fun u => expand 32 (predictions step start i u))
def clash := ⋃ i : Fin q, hit step start i (fun u => expand k (earlier step start k i u))

theorem prediction : law (guess step start q) ≤ risk q 32 := by
  apply bounded step start q 32 (by decide) (fun i => predictions step start i)
  · intro i u
    exact card_image_le.trans ((card_range _).le.trans i.isLt)
  · intro i u v eq
    apply image_congr
    intro j hj
    dsimp only
    rw [(stable step start (Nat.le_of_lt_succ (mem_range.mp hj)) u v eq).1]

theorem collision (hk : k ≤ 64) : law (clash step start q k) ≤ risk q k := by
  apply bounded step start q k hk (fun i => earlier step start k i)
  · intro i u
    exact card_image_le.trans ((prior_card step start i u).trans i.isLt.le)
  · intro i u v eq
    have same : prior step start i v = prior step start i u := by
      ext d
      rw [prior_mem,prior_mem,(stable step start (le_refl i.val) u v eq).2]
    rw [earlier,earlier,same]

variable {u : World} {x y : Input}

theorem distinct (hk : k ≤ 64) (safe : u ∉ clash step start q k)
    (hx : seen step x q start u = true) (hy : seen step y q start u = true)
    (same : bytes u x 0 k = bytes u y 0 k) : x = y := by
  obtain ⟨i,hx,hx',fx⟩ := onset step start q u x hx
  obtain ⟨j,hy,hy',fy⟩ := onset step start q u y hy
  have impossible {a b : Input} {r : Fin q}
      (new : seen step a r start u = false)
      (key : first step (history step r start u) = some a)
      (old : seen step b r start u = true)
      (eq : bytes u a 0 k = bytes u b 0 k) : False := by
    apply safe
    refine Set.mem_iUnion.mpr ⟨r,a,new,key,includes (x := a) (u := u) ?_⟩
    rw [eq]
    refine mem_image.mpr ⟨block u b 0 64,(prior_mem _ _ _ _ _).mpr
      ⟨b,(cache_eq _ _ _ _ _ _).mpr ⟨old,rfl⟩⟩,?_⟩
    exact take_bytes u b hk
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact (impossible hy fy (prefix_seen step start lt u x hx') same.symm).elim
  · rw [eq,fy] at fx
    exact Option.some.inj fx.symm
  · exact (impossible hx fx (prefix_seen step start gt u y hy') same).elim

def key (tr : Transcript) := requestInput tr (utf8 "WHIR PoW seed v1") 32

theorem earlier_seed {i : ℕ} {tr : Transcript} {n : Nonce} (safe : u ∉ guess step start q)
    (hit : seen step (key tr) q start u = true)
    (pow : WhirFirstTouch.input step (history step i start u).1 =
      powInput (seedPhase tr u).run.1 n) :
    seen step (key tr) i start u = true := by
  obtain ⟨j,fresh,after,asked⟩ := onset step start q u _ hit
  by_cases le : j.val < i
  · exact prefix_seen step start le u _ after
  apply False.elim
  apply safe
  refine Set.mem_iUnion.mpr ⟨j,key tr,fresh,asked,includes (x := key tr) (u := u) ?_⟩
  refine mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt le)),?_⟩
  rw [WhirAttemptKey.decoded (WhirAttemptKey.valid tr u) (n := n) (Or.inl pow)]
  rfl

def Covered (log : List Observation) (x : Input) (k : ℕ) :=
  ∀ j : Fin k, (.inl (x,j.val) : Coordinate) ∈
    ObservationReplay.footprint (log.map WhirSharedMachine.view)

theorem covered_match (hk : k ≤ 32) {tr : Transcript} {i : ℕ}
    (mem : seen step (key tr) i start u = true)
    (h : Covered (history step i start u).2 (key tr) k) :
    Match (history step i start u).2 (seedPhase tr u).run.1.1 k (key tr) := by
  refine ⟨mem,?_⟩
  intro v hv
  change bytes v (key tr) 0 k = (bytes u (key tr) 0 32).take k
  rw [take_bytes u _ hk]
  apply congrArg List.ofFn
  funext j
  exact ObservationReplay.same_of_agrees u v _ (WhirMerkleCache.truthful_view step start i u)
    hv _ (by simpa only [Nat.zero_add] using h j)

theorem identified (hk : k ≤ 32) (safe : u ∉ clash step start q k)
    {tr : Transcript} {i t : ℕ} (le : i ≤ q)
    (mem : seen step (key tr) i start u = true)
    (h : Covered (history step i start u).2 (key tr) k ∨ WhirCompletion.eligible t (key tr)) :
    WhirAttemptReceipt.Known (WhirCompletion.full step start i t u).2 (seedPhase tr u).run.1 := by
  let l := (history step i start u).2
  let extra := WhirCompletion.extra t u l
  have truth : ObservationReplay.Agrees u ((extra ++ l).map WhirSharedMachine.view) := by
    rw [List.map_append]
    refine (ObservationReplay.agrees_append _ _ _).mpr
      ⟨?_,WhirMerkleCache.truthful_view step start i u⟩
    intro o ho
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    simp [WhirSharedMachine.view,WhirCompletion.reveal,ObservationReplay.Matches,bytes]
  have m : Match (extra ++ l) (seedPhase tr u).run.1.1 k (key tr) := by
    refine ⟨by rw [List.any_append,show l.any (WhirSharedMachine.exposed (key tr)) = true from mem,Bool.or_true],?_⟩
    intro v hv
    rw [List.map_append,ObservationReplay.agrees_append] at hv
    rcases h with old|eligible
    · exact (covered_match step start k hk mem old).2 v hv.2
    have hx : WhirCompletion.reveal u (key tr) ∈ extra :=
      List.mem_map.mpr ⟨_,List.mem_filter.mpr
        ⟨(WhirCompletion.mem_keys _ _).mpr mem,decide_eq_true eligible⟩,rfl⟩
    have e := hv.1 _ (List.mem_map_of_mem hx)
    change bytes v (key tr) 0 (bytes u (key tr) 0 32).length = bytes u (key tr) 0 32 at e
    have len : (bytes u (key tr) 0 32).length = 32 := List.length_ofFn
    rw [len] at e
    exact (take_bytes v _ hk).symm.trans (congrArg (List.take k) e)
  refine Or.inr (Or.inr ⟨k,?_,key tr,m,?_,rfl⟩)
  · rw [(WhirAttemptKey.valid tr u).1]
    exact hk
  intro y alt
  have earlier : seen step y i start u = true := by
    obtain ⟨o,ho,hit⟩ := List.any_eq_true.mp alt.1
    rcases List.mem_append.mp ho with added|old
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp added
      simp [WhirCompletion.reveal,WhirSharedMachine.exposed,bytes] at hit
      subst y
      exact (WhirCompletion.mem_keys _ _).mp (List.mem_filter.mp hx).1
    exact List.any_eq_true.mpr ⟨o,old,hit⟩
  exact distinct step start q k (hk.trans (by decide)) safe
    (prefix_seen step start le u y earlier) (prefix_seen step start le u _ mem)
    ((alt.2 u truth).trans (m.2 u truth).symm)

def bad := guess step start q ∪ clash step start q k

theorem bound (hk : k ≤ 32) :
    law (bad step start q k) ≤ risk q 32 + risk q k :=
  (measure_union_le _ _).trans (add_le_add (prediction step start q)
    (collision step start q k (hk.trans (by decide))))

theorem available (hk : k ≤ 32) (safe : u ∉ bad step start q k)
    {tr : Transcript} {n : Nonce} {t : ℕ}
    (hit : seen step (key tr) q start u = true)
    (domain : WhirCompletion.eligible t (key tr)) :
    Available step start q t (seedPhase tr u).run.1 n u := by
  intro i _ _ pow
  obtain ⟨ng,nc⟩ := not_or.mp safe
  have mem := earlier_seed step start q (i := i) ng hit pow
  exact identified step start q k hk nc (Nat.le_of_lt_succ i.isLt) mem
    (Or.inr domain)

theorem full {l : List Observation} {r : Input} (mem : Observation.output x 0 r ∈ l)
    (len : k ≤ r.length) : Covered l x k := by
  intro j
  refine mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem mem),?_⟩
  exact mem_image.mpr ⟨j.val,mem_range.mpr (j.isLt.trans_le len),by simp⟩

theorem hash {l : List Observation} {d : Digest}
    (mem : Observation.hash x (List.ofFn d) ∈ l) (hk : k ≤ 64) : Covered l x k := by
  intro j
  refine mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem mem),?_⟩
  exact mem_image.mpr ⟨j.val,mem_range.mpr (by simpa using j.isLt.trans_le hk),by simp⟩

theorem numeric {b r : ℕ} (hq : q ≤ 2^b) (hk : k ≤ 32) (bits : 2*b+1+r ≤ 8*k) :
    risk q 32 + risk q k ≤ 1 / 2^r := by
  have he : (q : ENNReal) ≤ 2^b := by exact_mod_cast hq
  have one (j : ℕ) (le : k ≤ j) :
      risk q j ≤ (2^b : ENNReal) * (2^b / 2^(8*k)) := by
    refine mul_le_mul he ((ENNReal.div_le_div_right he _).trans ?_) bot_le bot_le
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 8 le)) _
  refine (add_le_add (one 32 hk) (one k le_rfl)).trans ?_
  rw [← two_mul,← mul_div_assoc,← mul_div_assoc,ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^r : ENNReal),
    ← mul_div_assoc,mul_one,ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  simp only [← pow_add,← pow_succ']
  apply pow_le_pow_right₀ (by norm_num)
  omega

theorem partial28 (hq : q ≤ 2^46) :
    risk q 32 + risk q 28 ≤ 1 / 2^131 :=
  numeric q 28 hq (by decide) (by decide)

theorem full32 (hq : q ≤ 2^46) :
    risk q 32 + risk q 32 ≤ 1 / 2^163 :=
  numeric q 32 hq (by decide) (by decide)

end
end FormalProof4FHE.HasteBoots.WhirSeedPrefix
