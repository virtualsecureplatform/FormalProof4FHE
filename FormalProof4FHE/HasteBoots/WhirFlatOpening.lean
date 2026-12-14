module
public import FormalProof4FHE.HasteBoots.WhirTableAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFlatOpening
open InputIndexedOracle (Input)
open WhirMultiProof (Raw)
open WhirTableSlots (Tables Valid count table)
open WhirLiftCache (Block)
open WhirVeilWire (blocks block)
open WhirTableBytes (flat)
noncomputable section

abbrev Values := List (List Raw)

variable (xs : Input) (r : ℕ) (v : Values)

/-- The number of columns is the number of *distinct* first-round
queries. Each physical row contributes exactly two lanes. -/
def Fits := v.length = (blocks xs).length ∧ ∀ ys ∈ v, ys.length = r*2

def atBlock (b : ℕ) := v[(blocks xs).idxOf b]?.getD []

def decode (b : ℕ) : Block r 1 :=
  fun i j => (atBlock xs v b)[i.val*2+j.val]?.getD 0

theorem position (h : Fits xs r v) (u : Fin (blocks xs).length) :
    v[u.val]? = some (atBlock xs v (block xs u).val) := by
  have lt : u.val < v.length := h.1.symm ▸ u.isLt
  have distinct : (blocks xs).Nodup := List.nodup_dedup _
  simp [atBlock,block,distinct.idxOf_getElem u,List.getElem?_eq_getElem lt]

theorem width (h : Fits xs r v) (b : ℕ) (mem : b ∈ blocks xs) :
    (atBlock xs v b).length = r*2 := by
  have lt : (blocks xs).idxOf b < v.length := by
    rw [h.1]
    exact List.idxOf_lt_length_of_mem mem
  rw [atBlock,List.getElem?_eq_getElem lt,Option.getD_some]
  exact h.2 _ (List.getElem_mem _)

theorem lanes (h : Fits xs r v) (b : ℕ) (mem : b ∈ blocks xs) :
    (List.ofFn (decode xs r v b)).flatMap List.ofFn = atBlock xs v b := by
  let f := fun i : Fin (r*2) => (atBlock xs v b)[i.val]?.getD 0
  have eq : List.ofFn f = atBlock xs v b := by
    apply List.ext_getElem
    · rw [List.length_ofFn,width xs r v h b mem]
    intro i hi hj
    rw [List.getElem_ofFn]
    simp only [f,List.getElem?_eq_getElem hj,Option.getD_some]
  rw [List.ofFn_mul] at eq
  rw [List.flatMap_def,List.map_ofFn]
  exact eq

variable {n cap : ℕ} (a : Tables n) (ok : Valid a cap) (vals : Fin n → Values)

def opened (i : Fin n) := decode xs (a.rows i) (vals i)

def joined (i : Fin n) (b : ℕ) :=
  (List.ofFn fun s : Fin (count a i) => atBlock xs (vals (table a ok i s)) b).flatten

theorem concatenated (sizes : ∀ i, Fits xs (a.rows i) (vals i))
    (i : Fin n) (b : ℕ) (mem : b ∈ blocks xs) :
    flat a ok (opened xs a vals) i b = joined xs a ok vals i b := by
  unfold flat joined opened
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext s
  exact lanes _ _ _ (sizes _) b mem

open WhirTableProof (bytes hashes representatives path Accepted)
open WhirTableSlots (order)
open WhirMultiProof (Cache Verified array raw)
open WhirLiftCache (column bound)
open NativeRootMessage (Digest)

theorem same_check {A B : Type} {enc : ℕ → A → Input} {other : ℕ → B → Input}
    {x : ℕ → A} {y : ℕ → B} (old : Cache) (tree : Digest) (proof : List Digest)
    (eq : ∀ j ∈ blocks xs, enc j (x j) = other j (y j)) :
    Verified enc x old tree 19 (blocks xs) proof ↔ Verified other y old tree 19 (blocks xs) proof := by
  unfold Verified
  rw [hashes old _ eq]

theorem mask_bytes (ctx : Digest) (h : Fits xs 4 v) (b : ℕ) (mem : b ∈ blocks xs) :
    bytes ctx b (atBlock xs v b) = column ctx b (decode xs 4 v b) := by
  rw [bytes,column,width xs 4 v h b mem,← lanes xs 4 v h b mem,List.flatMap_assoc]
  rfl

variable (paths : Fin (order a).length → List Digest)
    (mask : Values) (aux : List Digest) (old : Cache) (root : Digest)

/-- Exact column checks on lists of raw field words, before conversion
to fixed-width Lean functions. Multiproofs are indexed by group order. -/
def Checked :=
  (∀ i, Fits xs (a.rows i) (vals i)) ∧ Fits xs 4 mask ∧
  (∀ i, old (bound a.ctx (a.desc i)) = some (a.commit i)) ∧
  (∀ i ∈ representatives a, Verified (bytes a.ctx) (joined xs a ok vals i)
    old (a.desc i).tree 19 (blocks xs) (path a paths i)) ∧
  Verified (bytes a.ctx) (atBlock xs mask) old root 19 (blocks xs) aux

theorem checked_iff :
    Checked xs a ok vals paths mask aux old root ↔
      (∀ i, Fits xs (a.rows i) (vals i)) ∧ Fits xs 4 mask ∧
      WhirMainColumns.Checked (WhirTableRows.groups a ok)
        (WhirTableRows.columns a ok (opened xs a vals) paths (decode xs 4 mask) aux)
        old a.ctx root xs := by
  rw [← WhirTableProof.exact_check]
  unfold Checked Accepted
  apply and_congr_right
  intro sizes
  apply and_congr_right
  intro shape
  apply and_congr_right
  intro _
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    apply same_check
    intro b mem
    rw [concatenated xs a ok vals sizes i b mem]
  exact same_check xs _ _ _ (mask_bytes xs mask a.ctx shape)

open WhirGoldFour (K)
open WhirMultiProof (baseValue extValue)
open WhirPulled (lift)
open WhirTableRows (groups columns globalRow)
open WhirStageReader (Spec Message read pre)
open WhirMainStages (opening)

def lane (v : Values) (u i j : ℕ) := (v[u]?.getD [])[i*2+j]?.getD 0

def weighted (t : Fin (∑ i, a.rows i) → K) (u : Fin (blocks xs).length) (j : Fin 2) :=
  extValue (fun d => lane mask u.val d.val j.val) +
    ∑ i, ∑ l, t (globalRow a i l) * lift (baseValue (lane (vals i) u.val l.val j.val))

theorem lane_eq (h : Fits xs r v) (u : Fin (blocks xs).length) (i : Fin r) (j : Fin 2) :
    decode xs r v (block xs u).val i j = lane v u.val i.val j.val := by
  rw [lane,position xs r v h u,Option.getD_some]
  rfl

theorem weighted_eq (sizes : ∀ i, Fits xs (a.rows i) (vals i)) (shape : Fits xs 4 mask)
    (t : Fin (∑ i, a.rows i) → K) (u : Fin (blocks xs).length) (j : Fin 2) :
    WhirMainColumns.combined (groups a ok)
        (columns a ok (opened xs a vals) paths (decode xs 4 mask) aux) xs t u j =
      weighted xs a vals mask t u j := by
  rw [WhirTableRows.combined]
  unfold weighted
  dsimp only [opened]
  have eq (i) := lane_eq xs (a.rows i) (vals i) (sizes i) u
  simp only [eq,lane_eq xs 4 mask shape u]

theorem authenticated {p : ℕ} (pr : Digest) (spec : Spec p (∑ i, a.rows i)) (msg : Message spec)
    (unique : ¬ WhirMultiProof.Collision old)
    (checks : Checked xs a ok vals paths mask aux old root)
    (rows : (read spec pr (pre spec msg)).word = WhirLiftCache.words (groups a ok) 19 1 old)
    (init : (read spec pr (pre spec msg)).init.1 = WhirMainColumns.mask old a.ctx root)
    (u : Fin (blocks xs).length) (j : Fin 2) :
    weighted xs a vals mask msg.out.fold.xs u j =
      (opening spec msg pr).row.1 (WhirVeilWire.cell xs (WhirVeilWire.index xs u j)) := by
  obtain ⟨sizes,shape,verified⟩ := (checked_iff xs a ok vals paths mask aux old root).mp checks
  rw [← weighted_eq xs a ok vals paths mask aux sizes shape]
  exact WhirMainColumns.authenticated _ _ _ _ _ _ pr spec msg unique verified rows init u j

end
end FormalProof4FHE.HasteBoots.WhirFlatOpening
