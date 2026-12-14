module
public import FormalProof4FHE.HasteBoots.WhirOodBinding

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMultiProof
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open TranscriptFrame (littleEndian)

abbrev Cache := Input → Option Digest
abbrev Entry := ℕ × Digest
abbrev Pair := Digest × Digest
abbrev Group := ℕ × Pair

def node (level index : ℕ) (p : Pair) : Input :=
  [1,⟨level%256,by omega⟩] ++ littleEndian 4 index ++ NativeRootMessage.payload [p.1,p.2]

theorem node_length (level index : ℕ) (p : Pair) : (node level index p).length = 134 := by
  simp [node,NativeRootMessage.payload_length,TranscriptFrame.littleEndian_length]

theorem node_inj (level index : ℕ) : Function.Injective (node level index) := by
  intro p q h
  unfold node at h
  have eq := NativeRootMessage.payload_injective (List.append_cancel_left h)
  simp only [List.cons.injEq] at eq
  exact Prod.ext eq.1 eq.2.1

def single (x : Entry) (sib : Digest) : Group :=
  (x.1/2,if x.1%2 = 0 then (x.2,sib) else (sib,x.2))


/-- A level consumes a sibling from the auxiliary stream exactly when
the right neighbor is not paired with the current even index. -/
def group : List Entry → List Digest → Option (List Group × List Digest)
  | [], aux => some ([],aux)
  | [_], [] => none
  | [x], s::ss => some ([single x s],ss)
  | x::y::xs, aux =>
    if x.1%2 = 0 ∧ y.1 = x.1+1 then
      (group xs aux).map fun r => ((x.1/2,x.2,y.2)::r.1,r.2)
    else match aux with
      | [] => none
      | s::ss => (group (y::xs) ss).map fun r => (single x s::r.1,r.2)

def child (p : Pair) (i : ℕ) := if i%2 = 0 then p.1 else p.2

theorem single_child (x : Entry) (s : Digest) :
    child (single x s).2 x.1 = x.2 := by
  unfold single child
  split <;> simp_all

theorem grouped {xs : List Entry} {aux rest : List Digest} {gs : List Group}
    (ok : group xs aux = some (gs,rest)) :
    ∀ x ∈ xs, ∃ p : Pair, (x.1/2,p) ∈ gs ∧ child p x.1 = x.2 := by
  induction xs,aux using group.induct generalizing gs rest with
  | case1 => simp
  | case2 => simp [group] at ok
  | case3 x s ss =>
    simp only [group,Option.some.injEq,Prod.mk.injEq] at ok
    rw [← ok.1]
    intro z hz
    rw [List.mem_singleton] at hz
    subst z
    exact ⟨_,List.mem_singleton_self _,single_child x s⟩
  | case4 x y xs aux pair ih =>
    rw [group.eq_def] at ok
    obtain ⟨⟨tail,left⟩,run⟩ := Option.ne_none_iff_exists'.mp (show group xs aux ≠ none by
      intro h
      simp [pair,h] at ok)
    simp [pair,run] at ok
    rw [← ok.1]
    rintro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨_,List.mem_cons_self,by simp [child,pair.1]⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · obtain ⟨even,next⟩ := pair
      refine ⟨(x.2,z.2),?_,?_⟩
      · rw [show z.1/2 = x.1/2 by omega]
        exact List.mem_cons_self
      · simp [child,show z.1%2 ≠ 0 by omega]
    obtain ⟨p,mem,h⟩ := ih run z hz
    exact ⟨p,List.mem_cons_of_mem _ mem,h⟩
  | case5 x y xs ne =>
    simp [group,ne] at ok
  | case6 x y xs ne s ss ih =>
    rw [group,ite_eq_right ne] at ok
    simp only [Option.map_eq_some_iff] at ok
    obtain ⟨⟨tail,left⟩,run,eq⟩ := ok
    cases eq
    intro z hz
    rcases List.mem_cons.mp hz with h|hz
    · subst z
      exact ⟨_,List.mem_cons_self,single_child x s⟩
    obtain ⟨p,mem,h⟩ := ih run z hz
    exact ⟨p,List.mem_cons_of_mem _ mem,h⟩


def parents (cache : Cache) (level : ℕ) : List Group → Option (List Entry)
  | [] => some []
  | (i,p)::gs => do
    let d ← cache (node level i p)
    let tail ← parents cache level gs
    return (i,d)::tail

theorem parent_mem {cache : Cache} {level : ℕ} {gs : List Group} {ys : List Entry}
    (ok : parents cache level gs = some ys) :
    ∀ g ∈ gs, ∃ d, cache (node level g.1 g.2) = some d ∧ (g.1,d) ∈ ys := by
  induction gs generalizing ys with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨i,p⟩ := g
    cases h : cache (node level i p) with
    | none => simp [parents,h] at ok
    | some d =>
      cases ht : parents cache level gs with
      | none => simp [parents,h,ht] at ok
      | some tail =>
        simp [parents,h,ht] at ok
        rw [← ok]
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨d,h,List.mem_cons_self⟩
        obtain ⟨e,he,mem⟩ := ih ht z hz
        exact ⟨e,he,List.mem_cons_of_mem _ mem⟩


def run (cache : Cache) (root : Digest) : ℕ → ℕ → List Entry → List Digest → Bool
  | 0, _, xs, aux => decide (aux = [] ∧ xs = [(0,root)])
  | h+1, l, xs, aux =>
    match group xs aux with
    | none => false
    | some (gs,rest) =>
      match parents cache (l+1) gs with
      | none => false
      | some ys => run cache root h (l+1) ys rest

def check (cache : Cache) (root : Digest) (depth : ℕ) (indices : List ℕ)
    (leaves aux : List Digest) : Bool :=
  decide (depth ≤ 32 ∧ indices ≠ [] ∧ indices.length = leaves.length ∧
    indices.Pairwise (· < ·) ∧ ∀ i ∈ indices, i < 2^depth) &&
    run cache root depth 0 (indices.zip leaves) aux


noncomputable section
open scoped Classical
open Finset

/-- Resolve only preimages present when the commitment was fixed. -/
def resolve {P : Type} (old : Cache) (encode : P → Input) (fallback : P) (label : Digest) :=
  if h : ∃ p, old (encode p) = some label then h.choose else fallback

def frozen (old : Cache) (root : Digest) (depth : ℕ) : ℕ → ℕ → Digest
  | 0, _ => root
  | h+1, i =>
    let parent := frozen old root depth h (i/2)
    child (resolve old (node (depth-h) (i/2)) (0,0) parent) i

def targets (old : Cache) (root : Digest) (depth : ℕ) :=
  (range (depth+1)).biUnion fun h => (range (2^h)).image (frozen old root depth h)

theorem target_mem {old : Cache} {root : Digest} {depth h i : ℕ} (le : h ≤ depth)
    (lt : i < 2^h) : frozen old root depth h i ∈ targets old root depth :=
  mem_biUnion.mpr ⟨h,mem_range.mpr (by omega),mem_image.mpr ⟨i,mem_range.mpr lt,rfl⟩⟩

theorem target_bound (old : Cache) (root : Digest) (depth : ℕ) :
    (targets old root depth).card ≤ 2^(depth+1)-1 := by
  have sum (n : ℕ) : ∑ i ∈ range n, 2^i = (2:ℕ)^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ]
      have : 0 < 2^n := by positivity
      omega
  unfold targets
  refine card_biUnion_le.trans ?_
  rw [← sum]
  exact sum_le_sum fun i _ => card_image_le.trans (le_of_eq (card_range _))

def Collision (old : Cache) :=
  ∃ x y d, x ≠ y ∧ old x = some d ∧ old y = some d

def Adds (old final : Cache) (t : Finset Digest) :=
  ∃ x d, d ∈ t ∧ final x = some d ∧ old x ≠ some d

structure Safe (old final : Cache) (root : Digest) (depth : ℕ) : Prop where
  unique : ¬ Collision old
  stable : ¬ Adds old final (targets old root depth)

variable {old final : Cache} {root : Digest} {depth : ℕ}

theorem resolve_eq {P : Type} (safe : Safe old final root depth)
    {encode : P → Input} (inj : Function.Injective encode) (fallback p : P)
    {d : Digest} (mem : d ∈ targets old root depth) (query : final (encode p) = some d) :
    resolve old encode fallback d = p := by
  have prev : old (encode p) = some d := by
    by_contra bad
    exact safe.stable ⟨_,_,mem,query,bad⟩
  have h : ∃ v, old (encode v) = some d := ⟨p,prev⟩
  rw [resolve,dite_eq_left h]
  apply inj
  by_contra ne
  exact safe.unique ⟨_,_,_,ne,h.choose_spec,prev⟩

theorem descend (safe : Safe old final root depth) {h l : ℕ} {xs : List Entry}
    {aux : List Digest} (total : h+l = depth) (accepted : run final root h l xs aux = true) :
    ∀ x ∈ xs, x.1 < 2^h → frozen old root depth h x.1 = x.2 := by
  induction h generalizing l xs aux with
  | zero =>
    simp only [run,decide_eq_true_eq] at accepted
    rw [accepted.2]
    intro x hx _
    rw [List.mem_singleton] at hx
    rw [hx]
    rfl
  | succ h ih =>
    rw [run] at accepted
    split at accepted
    · contradiction
    next gs rest grouped_ok =>
      split at accepted
      · contradiction
      next ys hashed =>
        intro x hx lt
        obtain ⟨p,mem,side⟩ := grouped grouped_ok x hx
        obtain ⟨d,query,parent⟩ := parent_mem hashed _ mem
        have idx : x.1/2 < 2^h := by rw [pow_succ] at lt; omega
        have prev := ih (by omega) accepted _ parent idx
        have target := target_mem (old := old) (root := root) (depth := depth) (by omega) idx
        rw [prev] at target
        rw [frozen,prev,show depth-h = l+1 by omega,
          resolve_eq safe (node_inj _ _) _ p target query,side]


variable {P : Type} (encode : ℕ → P → Input) (opened : ℕ → P)

def hashLeaves (cache : Cache) : List ℕ → Option (List Digest)
  | [] => some []
  | i::is => do
    let d ← cache (encode i (opened i))
    let tail ← hashLeaves cache is
    return d::tail

theorem hashed {indices : List ℕ} {leaves : List Digest}
    (h : hashLeaves encode opened final indices = some leaves) :
    ∀ i ∈ indices, ∃ d, final (encode i (opened i)) = some d ∧ (i,d) ∈ indices.zip leaves := by
  induction indices generalizing leaves with
  | nil => simp
  | cons i is ih =>
    cases eq : final (encode i (opened i)) with
    | none => simp [hashLeaves,eq] at h
    | some d =>
      cases ht : hashLeaves encode opened final is with
      | none => simp [hashLeaves,eq,ht] at h
      | some tail =>
        simp [hashLeaves,eq,ht] at h
        rw [← h,List.zip_cons_cons]
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact ⟨d,eq,List.mem_cons_self⟩
        obtain ⟨e,he,mem⟩ := ih ht j hj
        exact ⟨e,he,List.mem_cons_of_mem _ mem⟩

def word (fallback : P) (old : Cache) (root : Digest) (depth : ℕ) (i : ℕ) :=
  resolve old (encode i) fallback (frozen old root depth depth i)

def Verified (final : Cache) (root : Digest) (depth : ℕ) (indices : List ℕ)
    (aux : List Digest) :=
  ∃ leaves, hashLeaves encode opened final indices = some leaves ∧
    check final root depth indices leaves aux = true

theorem binding {indices : List ℕ} {aux : List Digest} (fallback : P)
    (inj : ∀ i, Function.Injective (encode i)) (safe : Safe old final root depth)
    (ok : Verified encode opened final root depth indices aux) :
    ∀ i ∈ indices, word encode fallback old root depth i = opened i := by
  obtain ⟨leaves,hl,hc⟩ := ok
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  intro i hi
  have lt := hc.1.2.2.2.2 i hi
  obtain ⟨d,hd,mem⟩ := hashed encode opened hl i hi
  have label : frozen old root depth depth i = d :=
    descend safe (by omega) hc.2 _ mem lt
  have h := target_mem (old := old) (root := root) (depth := depth) (le_refl depth) lt
  rw [word,label]
  rw [label] at h
  exact resolve_eq safe (inj i) fallback _ h hd

theorem failure {indices : List ℕ} {aux : List Digest} (fallback : P)
    (inj : ∀ i, Function.Injective (encode i))
    (ok : Verified encode opened final root depth indices aux)
    (diff : ∃ i ∈ indices, word encode fallback old root depth i ≠ opened i) :
    Collision old ∨ Adds old final (targets old root depth) := by
  obtain ⟨i,hi,ne⟩ := diff
  by_contra! h
  exact ne (binding encode opened fallback inj ⟨h.1,h.2⟩ ok i hi)


open TranscriptFrame (littleEndian_length fromLittleEndian fromLittleEndian_littleEndian)
open NativeTranscript (utf8)

abbrev Raw := Fin (2^64)
abbrev Quartic := Fin 4 → Raw

def raw (x : Raw) := littleEndian 8 x.val

theorem raw_inj : Function.Injective raw := by
  intro x y h
  have hd := congrArg fromLittleEndian h
  unfold raw at hd
  rw [fromLittleEndian_littleEndian _ _ x.isLt,fromLittleEndian_littleEndian _ _ y.isLt] at hd
  exact Fin.ext hd

def array {n : ℕ} (f : P → Input) (v : Fin n → P) := (List.ofFn v).flatMap f

theorem array_len {n m : ℕ} (f : P → Input) (len : ∀ x, (f x).length = m) (v : Fin n → P) :
    (array f v).length = n*m := by
  induction n with
  | zero => simp [array]
  | succ n ih =>
    unfold array
    rw [List.ofFn_succ,List.flatMap_cons,List.length_append,len,Nat.succ_mul,add_comm]
    exact congrArg (· + m) (ih (Fin.tail v))

theorem array_inj {n m : ℕ} {f : P → Input} (len : ∀ x, (f x).length = m)
    (inj : Function.Injective f) : Function.Injective (array (n := n) f) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro v u eq
    unfold array at eq
    rw [List.ofFn_succ,List.ofFn_succ,List.flatMap_cons,List.flatMap_cons] at eq
    obtain ⟨h,t⟩ := List.append_inj eq ((len _).trans (len _).symm)
    have same : Fin.tail v = Fin.tail u := ih t
    rw [← Fin.cons_self_tail v,← Fin.cons_self_tail u,same,inj h]

theorem raw_len (x : Raw) : (raw x).length = 8 := littleEndian_length _ _

def quartic (x : Quartic) := littleEndian 8 4 ++ array raw x

theorem quartic_inj : Function.Injective quartic :=
  fun _ _ h => array_inj raw_len raw_inj (List.append_cancel_left h)

theorem quartic_len (x : Quartic) : (quartic x).length = 40 := by
  rw [quartic,List.length_append,littleEndian_length,array_len _ raw_len]

/-- The fixed-width tuple prefix used for both WHB1 and WHE1. -/
def header (tag : Input) (ctx : Digest) (round index n : ℕ) :=
  tag ++ List.ofFn ctx ++ littleEndian 4 round ++ littleEndian 8 index ++ littleEndian 8 n

def ext (ctx : Digest) (round index : ℕ) {n : ℕ} (v : Fin n → Quartic) :=
  header (utf8 "WHE1") ctx round index n ++ array quartic v

theorem ext_inj (ctx : Digest) (round index n : ℕ) :
    Function.Injective (ext ctx round index (n := n)) :=
  fun _ _ h => array_inj quartic_len quartic_inj (List.append_cancel_left h)

/-- The number of blocks and their width are fixed by the opening
shape. Group leaves serialize one flattened slice in member order. -/
def plain (ctx : Digest) (index : ℕ) {m n : ℕ} (v : Fin m → Fin n → Raw) :=
  let prefixBytes := if m = 1 then header (utf8 "WHB1") ctx 0 index n
    else utf8 "WHG1" ++ List.ofFn ctx ++ littleEndian 8 index ++ littleEndian 8 (m*n)
  prefixBytes ++ array (array raw) v

theorem plain_inj (ctx : Digest) (index m n : ℕ) :
    Function.Injective (plain ctx index (m := m) (n := n)) :=
  fun _ _ h => array_inj (array_len raw raw_len) (array_inj raw_len raw_inj)
    (List.append_cancel_left h)


open WhirGoldFour (K basis)
open WhirCosetFold (Block)
open WhirCosetEvaluation (inverses domain fold_mix)
open WhirAuxLinear (combine)
open NativeFields (Goldilocks)
open InputIndexedOracle (World)
open WhirJointQueries (positions)

def baseValue (x : Raw) := (x.val : Goldilocks)
def extValue (x : Quartic) := basis.equivFun.symm (fun j => baseValue (x j))

variable {b k t g d r : ℕ} {ctx : Digest}

def extWord (ctx : Digest) (round : ℕ) (old : Cache) (root : Digest) (b k : ℕ)
    (i : Fin (2^b)) : Block K k :=
  fun j => extValue (word (fun index => ext ctx round index (n := 2^k))
    0 old root b i.val j)

theorem ext_binding {round : ℕ} {blocks : ℕ → Fin (2^k) → Quartic}
    {indices : List ℕ} {aux : List Digest} (safe : Safe old final root b)
    (ok : Verified (fun i => ext ctx round i) blocks final root b indices aux)
    (i : Fin (2^b)) (mem : i.val ∈ indices) :
    extWord ctx round old root b k i = fun j => extValue (blocks i.val j) := by
  have same := binding _ blocks 0 (fun i => ext_inj _ _ i _) safe ok _ mem
  unfold extWord
  rw [same]

structure GroupProof (m k : ℕ) where
  old : Cache
  root : Digest
  blocks : ℕ → Fin m → Fin (2^k) → Raw
  aux : List Digest

def GroupProof.accepted {m : ℕ} (p : GroupProof m k) (ctx : Digest)
    (final : Cache) (b : ℕ) (indices : List ℕ) :=
  Safe p.old final p.root b ∧
    Verified (fun i => plain ctx i) p.blocks final p.root b indices p.aux

def GroupProof.data {m : ℕ} (p : GroupProof m k) (ctx : Digest) (b : ℕ) (index : ℕ) :=
  word (fun i => plain ctx i (m := m) (n := 2^k)) 0 p.old p.root b index

theorem grouped_binding {m : ℕ} {p : GroupProof m k} {indices : List ℕ}
    (ok : p.accepted ctx final b indices) {i : ℕ} (mem : i ∈ indices) :
    p.data ctx b i = p.blocks i :=
  binding _ _ 0 (fun j => plain_inj _ j _ _) ok.1 ok.2 i mem

structure BaseProof (k : ℕ) where
  members : ℕ
  slot : Fin members
  proof : GroupProof members k

def rows (base : Fin 4 → BaseProof k) (mask : GroupProof 4 k) (ctx : Digest)
    (b : ℕ) (i : Fin (2^b)) (j : Fin (2^k)) : Fin 5 → K :=
  Fin.snoc (fun u => algebraMap Goldilocks K
    (baseValue ((base u).proof.data ctx b i.val (base u).slot j)))
    (extValue (fun l => mask.data ctx b i.val l j))

def openedRows (base : Fin 4 → BaseProof k) (mask : GroupProof 4 k)
    (i : ℕ) (j : Fin (2^k)) : Fin 5 → K :=
  Fin.snoc (fun u => algebraMap Goldilocks K
    (baseValue ((base u).proof.blocks i (base u).slot j)))
    (extValue (fun l => mask.blocks i l j))

def mixed (base : Fin 4 → BaseProof k) (mask : GroupProof 4 k) (ctx : Digest) (eta : K)
    (i : Fin (2^b)) : Block K k := fun j => combine (rows base mask ctx b i j) eta

theorem mixed_fold {base : Fin 4 → BaseProof k} {mask : GroupProof 4 k}
    {indices : List ℕ} (baseOK : ∀ u, (base u).proof.accepted ctx final b indices)
    (maskOK : mask.accepted ctx final b indices)
    (eta w : K) (α : Fin k → K) (i : Fin (2^b)) (mem : i.val ∈ indices) :
    WhirCosetFold.fold (inverses w k i) k (mixed base mask ctx eta i) α =
    combine (fun u => WhirCosetFold.fold (inverses w k i) k
      (fun j => openedRows base mask i.val j u) α) eta := by
  have eq (j) : rows base mask ctx b i j = openedRows base mask i.val j := by
    have H := fun u => grouped_binding (baseOK u) mem
    simp only [rows,openedRows,H,grouped_binding maskOK mem]
  unfold mixed
  simp only [eq]
  exact fold_mix _ _ (fun u j => openedRows base mask i.val j u) _ _


open WhirOodBinding (Ticket Linked)
open WhirSharedSumcheck (Shift)
open WhirMachinePrefixes (powPass)
open WhirJointQueries (powInput)
open InputIndexedOracle (block)

def answers (w : K) (js : List ℕ) (c : Shift) (response : Fin (2^b) → K) :=
  ∀ j ∈ js, ∃ (l : Fin (2^b)) (i : Fin c.count), l.val = j ∧ i.val ≠ 0 ∧
    c.point i = domain (w^(2^k)) b l ∧ response l = c.value i

def startOK (u : World) (a : Ticket r b k) (g d : ℕ) (c : Shift) :=
  a.seed.1.length = 32 ∧
  powPass (2^(24-g)) (block u (powInput a.seed a.nonce) 0 64) ∧
  c.vars = d ∧ c.base.size = 2^c.vars ∧
  ∃ i : Fin c.count, i.val = 0 ∧ c.point i = a.z ∧ c.value i = a.y

theorem linked {w : K} {u : World} {a : Ticket r b k} {c : Shift}
    {response : Fin (2^b) → K}
    (init : startOK u a g d c)
    (hits : answers (k := k) w (positions a.seed a.nonce b t u).mergeSort.dedup c response)
    (agree : ∀ i : Fin (2^b), i.val ∈ (positions a.seed a.nonce b t u).mergeSort.dedup →
      WhirCosetFold.fold (inverses w k i) k (a.word i) a.alpha = response i) :
    Linked w t g d a u c := by
  obtain ⟨len,hp,vars,sz,zero⟩ := init
  refine ⟨len,hp,vars,sz,zero,?_⟩
  intro j hj
  obtain ⟨l,i,idx,nz,pt,val⟩ := hits j hj
  exact ⟨l,i,idx,nz,pt,(agree l (idx.symm ▸ hj)).trans val⟩

theorem base_linked {w eta : K} {u : World} {a : Ticket r b k} {c : Shift}
    {base : Fin 4 → BaseProof k} {mask : GroupProof 4 k}
    (init : startOK u a g d c)
    (frozenWord : a.word = mixed base mask ctx eta)
    (baseOK : ∀ i, (base i).proof.accepted ctx final b
      (positions a.seed a.nonce b t u).mergeSort.dedup)
    (maskOK : mask.accepted ctx final b (positions a.seed a.nonce b t u).mergeSort.dedup)
    (hits : answers (b := b) (k := k) w (positions a.seed a.nonce b t u).mergeSort.dedup c
      (fun l => combine (fun i => WhirCosetFold.fold (inverses w k l) k
        (fun j => openedRows base mask l.val j i) a.alpha) eta)) :
    Linked w t g d a u c := by
  apply linked init hits
  intro i hi
  rw [frozenWord]
  exact mixed_fold baseOK maskOK eta w a.alpha i hi

def ExtProof (ctx : Digest) (round : ℕ) (old final : Cache) (root : Digest)
    (b : ℕ) (blocks : ℕ → Fin (2^k) → Quartic) (js : List ℕ) (aux : List Digest) :=
  Safe old final root b ∧ Verified (fun i => ext ctx round i) blocks final root b js aux

theorem ext_linked {w : K} {u : World} {a : Ticket r b k} {c : Shift}
    {round : ℕ} {blocks : ℕ → Fin (2^k) → Quartic} {aux : List Digest}
    (init : startOK u a g d c)
    (frozenWord : a.word = extWord ctx round old root b k)
    (ok : ExtProof ctx round old final root b blocks
      (positions a.seed a.nonce b t u).mergeSort.dedup aux)
    (hits : answers (b := b) (k := k) w (positions a.seed a.nonce b t u).mergeSort.dedup c
      (fun l => WhirCosetFold.fold (inverses w k l) k
        (fun j => extValue (blocks l.val j)) a.alpha)) :
    Linked w t g d a u c := by
  apply linked init hits
  intro i hi
  rw [frozenWord,ext_binding ok.1 ok.2 i hi]

theorem ext_final {w : K} {u : World} {a : WhirFoldTransfer.Attempt b k}
    {round : ℕ} {blocks : ℕ → Fin (2^k) → Quartic} {aux : List Digest}
    (len : a.seed.1.length = 32)
    (hp : powPass (2^(24-g)) (block u (powInput a.seed a.nonce) 0 64))
    (frozenWord : a.word = extWord ctx round old root b k)
    (ok : ExtProof ctx round old final root b blocks
      (positions a.seed a.nonce b t u).mergeSort.dedup aux)
    (hits : ∀ j ∈ (positions a.seed a.nonce b t u).mergeSort.dedup, ∃ i : Fin (2^b),
      i.val = j ∧ WhirCosetFold.fold (inverses w k i) k
        (fun l => extValue (blocks j l)) a.alpha =
      WhirCosetEvaluation.powEval d a.target (domain (w^(2^k)) b i)) :
    WhirFoldTransfer.valid w d t g a u := by
  refine ⟨len,hp,?_⟩
  intro j hj
  obtain ⟨i,rfl,eq⟩ := hits j hj
  refine ⟨i,rfl,?_⟩
  rw [frozenWord,ext_binding ok.1 ok.2 i hj,eq,WhirCosetEvaluation.pow_eval]


theorem parent_source {gs : List Group} {l : ℕ}
    (h : parents final l gs = some [(0,root)]) :
    ∃ p, final (node l 0 p) = some root := by
  cases gs with
  | nil => simp [parents] at h
  | cons g gs =>
    obtain ⟨i,p⟩ := g
    obtain ⟨d,eq,mem⟩ := parent_mem h (i,p) List.mem_cons_self
    simp at mem
    obtain ⟨rfl,rfl⟩ := mem
    exact ⟨p,eq⟩

theorem root_query {l h : ℕ} {xs : List Entry} {aux : List Digest} (pos : 0 < h)
    (accepted : run final root h l xs aux = true) :
    ∃ p, final (node (l+h) 0 p) = some root := by
  induction h generalizing l xs aux with
  | zero => omega
  | succ h ih =>
    rw [run] at accepted
    split at accepted
    · contradiction
    next gs rest hg =>
      split at accepted
      · contradiction
      next ys hp =>
        by_cases e : h = 0
        · subst h
          simp only [run,decide_eq_true_eq] at accepted
          rw [accepted.2] at hp
          exact parent_source hp
        rw [show l+(h+1) = l+1+h by omega]
        exact ih (by omega) accepted

structure Descriptor where
  tree : Digest
  slot : Fin (2^32)
  count : Fin (2^32)

def boundTag := utf8 "HasteBoots WHIR group bound root v1"

def bound (ctx : Digest) (desc : Descriptor) :=
  littleEndian 8 boundTag.length ++ boundTag ++ List.ofFn ctx ++ List.ofFn desc.tree ++
    littleEndian 4 desc.slot.val ++ littleEndian 4 desc.count.val

theorem bound_length (ctx : Digest) (desc : Descriptor) : (bound ctx desc).length = 144 + boundTag.length := by
  simp [bound,List.length_append,littleEndian_length]; omega

theorem bound_inj (ctx : Digest) : Function.Injective (bound ctx) := by
  intro a b eq
  unfold bound at eq
  have inj (x y : Fin (2^32)) (h : littleEndian 4 x.val = littleEndian 4 y.val) : x = y := by
    have he := congrArg fromLittleEndian h
    rw [fromLittleEndian_littleEndian _ _ x.isLt,fromLittleEndian_littleEndian _ _ y.isLt] at he
    exact Fin.ext he
  obtain ⟨h,count⟩ := List.append_inj eq (by simp [littleEndian_length])
  obtain ⟨h,slot⟩ := List.append_inj h (by simp)
  have tree := List.ofFn_injective (List.append_cancel_left h)
  have slots := inj _ _ slot
  have counts := inj _ _ count
  cases a
  cases b
  congr

def standalone (d : Digest) : Descriptor := ⟨d,0,1⟩

def metadata (ctx : Digest) (old : Cache) (commit : Digest) :=
  resolve old (bound ctx) (standalone commit) commit

def BoundTo (ctx : Digest) (final : Cache) (commit : Digest) (desc : Descriptor) :=
  desc = standalone commit ∨ final (bound ctx desc) = some commit

theorem metadata_eq {commit : Digest} {desc : Descriptor}
    (safe : Safe old final commit 0) (pos : 0 < depth)
    (link : BoundTo ctx final commit desc) {xs : List Entry} {aux : List Digest}
    (ok : run final desc.tree depth 0 xs aux = true) :
    metadata ctx old commit = desc := by
  have mem : commit ∈ targets old commit 0 :=
    target_mem (h := 0) (i := 0) le_rfl (by decide)
  rcases link with rfl|h
  · have none : ¬ ∃ p, old (bound ctx p) = some commit := by
      rintro ⟨p,hp⟩
      obtain ⟨q,hq⟩ := root_query pos ok
      have known : old (node (0+depth) 0 q) = some commit := by
        by_contra ne
        exact safe.stable ⟨_,_,mem,hq,ne⟩
      have ne : bound ctx p ≠ node (0+depth) 0 q := by
        intro h
        have len := congrArg List.length h
        rw [bound_length,node_length] at len
        omega
      exact safe.unique ⟨_,_,_,ne,hp,known⟩
    rw [metadata,resolve,dite_eq_right none]
  · exact resolve_eq safe (bound_inj ctx) _ _ mem h


theorem bound_descriptor {commit : Digest} {desc : Descriptor}
    {indices : List ℕ} {aux : List Digest} (safe : Safe old final commit 0)
    (pos : 0 < depth) (link : BoundTo ctx final commit desc)
    (ok : Verified encode opened final desc.tree depth indices aux) :
    metadata ctx old commit = desc := by
  obtain ⟨leaves,_,hc⟩ := ok
  exact metadata_eq safe pos link (Bool.and_eq_true_iff.mp hc).2

end

/-- Depth-two check with a paired opening and a right child needing
an auxiliary left sibling. The fixture cache accepts only these nodes. -/
def fixture : Cache := fun x =>
  if x = node 1 0 (1,2) then some 5
  else if x = node 1 1 (3,4) then some 6
  else if x = node 2 0 (5,6) then some 7
  else none

theorem examples :
    check fixture 7 2 [0,1,3] [1,2,4] [3] = true ∧
    check fixture 7 2 [0,1,3] [1,2,4] [] = false ∧
    check fixture 7 2 [0,1,3] [1,2,4] [3,3] = false ∧
    check fixture 7 2 [0,1,3] [2,1,4] [3] = false ∧
    check fixture 7 2 [0,1,1] [1,2,2] [3] = false ∧
    check fixture 8 2 [0,1,3] [1,2,4] [3] = false := by
  decide +kernel

end FormalProof4FHE.HasteBoots.WhirMultiProof
