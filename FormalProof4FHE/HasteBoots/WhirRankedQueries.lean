module
public import FormalProof4FHE.HasteBoots.WhirProofLoop

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRankedQueries
open NativeIndexRequest (distinct distinct_sorted distinct_nodup mem_distinct)
abbrev Entry := ℕ × ℕ

structure State where
  unique : List ℕ
  rank : ℕ → ℕ

def push (xs : List ℕ) (x : ℕ) :=
  if xs.getLast? = some x then xs else xs ++ [x]

def record (s : State) (entry : Entry) : State :=
  let xs := push s.unique entry.1
  ⟨xs,fun i => if i = entry.2 then xs.length - 1 else s.rank i⟩

def scan (es : List Entry) := es.foldl record ⟨[],fun _ => 0⟩

theorem insert (xs : List ℕ) (x : ℕ) (ord : xs.Pairwise (· < ·))
    (upper : ∀ a ∈ xs, a ≤ x) :
    (push xs x).Pairwise (· < ·) ∧
    (push xs x).getLast? = some x ∧
    (∀ a, a ∈ push xs x ↔ a ∈ xs ∨ a = x) ∧
    ∀ i a : ℕ, xs[i]? = some a → (push xs x)[i]? = some a := by
  unfold push
  split
  next same =>
    obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp same
    exact ⟨ord,same,by simp,by simp⟩
  next different =>
    have lt : ∀ a ∈ xs, a < x := by
      induction xs using List.reverseRecOn with
      | nil => simp
      | append_singleton ys y _ =>
        have hy := upper y (by simp)
        have ne : y ≠ x := by simpa using different
        intro a ha
        rcases List.mem_append.mp ha with h|h
        · exact lt_trans ((List.pairwise_append.mp ord).2.2 a h y (by simp)) (by omega)
        · simp at h
          omega
    refine ⟨List.pairwise_append.mpr ⟨ord,by simp,?_⟩,List.getLast?_concat,by simp,?_⟩
    · simpa using lt
    · intro i a h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
      exact h

theorem invariant (es : List Entry) (sort : es.Pairwise (fun a b => a.1 ≤ b.1))
    (unique : (es.map Prod.snd).Nodup) :
    (scan es).unique.Pairwise (· < ·) ∧
    (∀ x, x ∈ (scan es).unique ↔ x ∈ es.map Prod.fst) ∧
    ∀ e ∈ es, (scan es).unique[(scan es).rank e.2]? = some e.1 := by
  induction es using List.reverseRecOn with
  | nil => simp [scan]
  | append_singleton es e ih =>
    obtain ⟨ord,_,cross⟩ := List.pairwise_append.mp sort
    simp only [List.map_append,List.map_singleton,List.nodup_append] at unique
    obtain ⟨strict,mem,hit⟩ := ih ord unique.1
    have le (x) (hx : x ∈ (scan es).unique) : x ≤ e.1 := by
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp ((mem x).mp hx)
      exact cross a h e (by simp)
    obtain ⟨valid,last,added,kept⟩ := insert _ _ strict le
    rw [show scan (es ++ [e]) = record (scan es) e by simp [scan]]
    refine ⟨valid,?_,?_⟩
    · intro x
      simp only [record,added,mem,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · have ne : a.2 ≠ e.2 := unique.2.2 _ (List.mem_map.mpr ⟨a,h,rfl⟩) _ (List.mem_singleton_self _)
        simp only [record,ne,ite_false]
        exact kept _ _ (hit a h)
      · obtain rfl := List.mem_singleton.mp h
        simp only [record,ite_true]
        rwa [← List.getLast?_eq_getElem?]

def Correct (draws : List ℕ) (s : State) :=
  s.unique = draws.mergeSort.dedup ∧
  ∀ i : Fin draws.length, s.unique[s.rank i]? = some draws[i]

/-- Applies to any sorting implementation returning a permutation
ordered by block. The order among equal blocks is immaterial. -/
theorem sorted (draws : List ℕ) (es : List Entry)
    (perm : es.Perm draws.zipIdx) (ord : es.Pairwise (fun a b => a.1 ≤ b.1)) :
    Correct draws (scan es) := by
  have nd : (es.map Prod.snd).Nodup :=
    (perm.map Prod.snd).nodup_iff.mpr (by simp [List.nodup_range'])
  obtain ⟨strict,mem,hit⟩ := invariant es ord nd
  have eq : (scan es).unique.Perm (distinct draws) := by
    apply (List.perm_ext_iff_of_nodup (strict.imp (fun h => Nat.ne_of_lt h))
      (distinct_nodup draws)).mpr
    intro x
    rw [mem,(perm.map Prod.fst).mem_iff,List.zipIdx_map_fst,mem_distinct]
  constructor
  · rw [← NativeIndexRequest.distinct_eq_mergeSort]
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      (strict.imp (fun h => Nat.le_of_lt h)) (distinct_sorted draws) eq
  · intro i
    apply hit (draws[i],i.val)
    rw [perm.mem_iff,List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem i.isLt

def pack (e : Entry) := (e.1 <<< 8) ||| e.2
def unpack (x : ℕ) : Entry := (x >>> 8, x &&& (2^8-1))

theorem compact (e : Entry) (width : e.1 < 2^24) (count : e.2 < 256) :
    pack e < 2^32 ∧ unpack (pack e) = e := by
  rcases e with ⟨x,i⟩
  rw [pack,← Nat.shiftLeft_add_eq_or_of_lt (i := 8) count,Nat.shiftLeft_eq]
  simp only [unpack,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Prod.mk.injEq]
  omega

theorem packed (draws : List ℕ) (keys : List ℕ)
    (small : draws.length ≤ 256) (width : ∀ x ∈ draws, x < 2^24)
    (perm : keys.Perm (draws.zipIdx.map pack)) (ord : keys.Pairwise (· ≤ ·)) :
    (∀ x ∈ keys, x < 2^32) ∧ Correct draws (scan (keys.map unpack)) := by
  have fit (e : Entry) (h : e ∈ draws.zipIdx) : pack e < 2^32 ∧ unpack (pack e) = e := by
    have hit := List.mem_zipIdx_iff_getElem?.mp h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    exact compact e (width _ (List.mem_iff_getElem?.mpr ⟨_,hit⟩)) (lt.trans_le small)
  constructor
  · intro x hx
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
    exact (fit e h).1
  apply sorted
  · have eq : (draws.zipIdx.map pack).map unpack = draws.zipIdx := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) (fun e h => (fit e h).2)).trans (List.map_id _)
    exact (perm.map unpack).trans (List.Perm.of_eq eq)
  · rw [List.pairwise_map]
    simp only [unpack,Nat.shiftRight_eq_div_pow]
    exact ord.imp fun h => Nat.div_le_div_right h

variable {draws : List ℕ} {s : State}

theorem rank (ok : Correct draws s) (i : Fin draws.length) :
    s.rank i < s.unique.length ∧ s.unique.idxOf draws[i] = s.rank i := by
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp (ok.2 i)
  have nd : s.unique.Nodup := by rw [ok.1]; exact List.nodup_dedup _
  exact ⟨lt,by rw [← h,nd.idxOf_getElem]⟩

/-- Gathering from the folded leaves in draw order keeps duplicate
draws in the same places, including their distinct gamma powers. -/
theorem gather {A : Type} (ok : Correct draws s) (f : ℕ → A) :
    List.ofFn (fun i : Fin draws.length => (s.unique.map f)[s.rank i]?) =
      draws.map (fun x => some (f x)) := by
  simp only [List.getElem?_map,ok.2,Option.map_some]
  exact List.ext_getElem (by simp) (by intros; simp)

open InputIndexedOracle NativeTranscript
open WhirForkExecution (Passed)
open WhirGroupSlots (Info Table)
open WhirCacheAgreement (Commitments)
open NativeRootMessage (Digest)
open WhirProofRounds (Opening Queries values authenticate)
open WhirProofProgram (Base base)
variable {w : World} {log : List Observation}

theorem rows (ok : Correct draws s) {d : Info} {c : Commitments} {root : Digest}
    {t : Table} {b : Base} (pass : Passed w log (base d c root t s.unique b) ())
    (i : Fin draws.length) :
    (∀ r, (b.rows r)[s.rank i]? = some (b.blocks s.unique r draws[i])) ∧
      b.masks[s.rank i]? = some (b.mask s.unique draws[i]) := by
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp (ok.2 i)
  have got := WhirProofProgram.positions w pass ⟨s.rank i,lt⟩
  simpa only [h] using got

theorem extension (ok : Correct draws s) {ctx root : Digest} {round b k : ℕ}
    {op : Opening k} (pass : Passed w log (authenticate ctx root round b s.unique op) ())
    (i : Fin draws.length) :
    op.blocks[s.rank i]? = some (values op s.unique draws[i]) := by
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp (ok.2 i)
  have got := WhirProofRounds.position w pass ⟨s.rank i,lt⟩
  simpa only [h] using got

theorem profile {tr : Transcript} {nonce : WhirJointQueries.Nonce} {g bits num : ℕ}
    {a : Queries} (pass : Passed w log (WhirProofRounds.draw tr nonce g bits num) a)
    (width : bits ≤ 24) (count : num ≤ 256) :
    a.ordered.length ≤ 256 ∧ ∀ x ∈ a.ordered, x < 2^24 := by
  rw [(WhirProofRounds.drawn pass).2.2.2.1,WhirJointQueries.positions_eq]
  constructor
  · simpa using count
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact j.isLt.trans_le (Nat.pow_le_pow_right (by decide) width)

def key32 (e : Entry) : BitVec 32 :=
  (BitVec.ofNat 32 e.1 <<< 8) ||| BitVec.ofNat 32 e.2

def decode32 (k : BitVec 32) : Entry :=
  ((k >>> 8).toNat,(k &&& 255).toNat)

theorem key_eq (e : Entry) (width : e.1 < 2^24) (count : e.2 < 256) :
    (key32 e).toNat = pack e := by
  rw [key32,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show e.1 < 2^32 by omega),Nat.mod_eq_of_lt (show e.2 < 2^32 by omega),
    Nat.mod_eq_of_lt (show e.1 <<< 8 < 2^32 by rw [Nat.shiftLeft_eq]; omega)]
  rfl

theorem decode_eq (k : BitVec 32) : decode32 k = unpack k.toNat := by
  rw [decode32,BitVec.toNat_ushiftRight,BitVec.toNat_and]
  rfl

theorem compact_sort (xs : List ℕ) (keys : List (BitVec 32))
    (small : xs.length ≤ 256) (width : ∀ x ∈ xs, x < 2^24)
    (perm : keys.Perm (xs.zipIdx.map key32))
    (ord : keys.Pairwise (fun a b => a.toNat ≤ b.toNat)) :
    Correct xs (scan (keys.map decode32)) := by
  have same : (xs.zipIdx.map key32).map BitVec.toNat = xs.zipIdx.map pack := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    have hit := List.mem_zipIdx_iff_getElem?.mp he
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    exact key_eq e (width _ (List.mem_iff_getElem?.mpr ⟨_,hit⟩)) (lt.trans_le small)
  have result := (packed xs (keys.map BitVec.toNat) small width
    ((perm.map BitVec.toNat).trans (List.Perm.of_eq same)) (List.pairwise_map.mpr ord)).2
  rwa [List.map_map,show unpack ∘ BitVec.toNat = decode32 from funext fun k => (decode_eq k).symm] at result

def orderBy {A : Type} (f : A → ℕ) (xs : List A) :=
  xs.mergeSort (fun a b => decide (f a ≤ f b))

theorem ordered {A : Type} (f : A → ℕ) (xs : List A) :
    (orderBy f xs).Pairwise (fun a b => f a ≤ f b) := by
  simpa only [orderBy,decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
      (by intro a b c h k; simp only [decide_eq_true_eq] at h k ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) xs

/-- A concrete sort for each branch. The proofs above also cover
any unstable sort satisfying the same order and permutation laws. -/
def ranked (xs : List ℕ) :=
  if xs.length ≤ 256 ∧ ∀ x ∈ xs, x < 2^24 then
    scan ((orderBy BitVec.toNat (xs.zipIdx.map key32)).map decode32)
  else scan (orderBy Prod.fst xs.zipIdx)

theorem correct (xs : List ℕ) : Correct xs (ranked xs) := by
  unfold ranked
  split
  next h => exact compact_sort xs _ h.1 h.2 (List.mergeSort_perm _ _) (ordered _ _)
  next => exact sorted xs _ (List.mergeSort_perm _ _) (ordered _ _)

open WhirProofRounds (Message Reply exchange)
open WhirGoldFour (K)
open WhirProofLoop (indexAt update)
noncomputable section

def leaf (b : ℕ) (x : ℕ) : Fin (2^b) := ⟨x % 2^b,Nat.mod_lt _ (by positivity)⟩

def fetch {b : ℕ} (reply : Reply) (response : Fin (2^b) → K) (i : ℕ) :=
  let s := ranked reply.queries.ordered
  (s.unique.map (fun x => response (leaf b x)))[s.rank i]?

variable {pr : Digest} {round fuel b t g : ℕ} {msg : Message} {pre : Input} {reply : Reply}

/-- Every successful WHIR exchange supplies an actual folded value
at every rank, including repeated draws. -/
theorem found (pass : Passed w log (exchange pr round fuel b t g msg pre) reply)
    (response : Fin (2^b) → K) (i : Fin t) :
    fetch reply response i = some (response (indexAt b t reply.queries.ordered i)) := by
  obtain ⟨_,_,rest⟩ := WhirForkExecution.split pass
  obtain ⟨queries,hq,rest⟩ := WhirForkExecution.split rest
  obtain ⟨_,_,ret⟩ := WhirForkExecution.split rest
  have he : queries = reply.queries := congrArg Reply.queries (WhirForkExecution.returned ret)
  have order := (WhirProofRounds.drawn hq).2.2.2.1
  rw [he,WhirJointQueries.positions_eq] at order
  have len : i.val < reply.queries.ordered.length := by rw [order]; simp
  have hit := (correct reply.queries.ordered).2 ⟨i.val,len⟩
  simp only [fetch,List.getElem?_map,hit,Option.map_some,indexAt,List.getElem?_eq_getElem len,
    Option.getD_some,leaf]
  rfl

def rankedUpdate (omega : K) (b k d t : ℕ) (msg : Message) (reply : Reply)
    (response : Fin (2^b) → K) (e : WhirSharedSumcheck.State K) : WhirSharedSumcheck.Shift :=
  let loc := indexAt b t reply.queries.ordered
  ⟨d,t+1,Fin.cons reply.z (fun i => WhirCosetEvaluation.domain (omega^(2^k)) b (loc i)),
   Fin.cons (WhirMultiProof.extValue msg.ood) (fun i : Fin t => (fetch reply response i).getD 0),e⟩

theorem shift (pass : Passed w log (exchange pr round fuel b t g msg pre) reply)
    (omega : K) (k d : ℕ) (response : Fin (2^b) → K) (e : WhirSharedSumcheck.State K) :
    rankedUpdate omega b k d t msg reply response e = update omega b k d t msg reply response e := by
  simp only [rankedUpdate,update,found pass,Option.getD_some]

end
end FormalProof4FHE.HasteBoots.WhirRankedQueries
