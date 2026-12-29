module
public import FormalProof4FHE.HasteBoots.HayateDraws
public import FormalProof4FHE.HasteBoots.HayateSuffix
public import FormalProof4FHE.HasteBoots.HayateRustReplay

@[expose] public section
/-!
# Matching a native opening to the WHIR verifier

The only indices checked by a Merkle multiproof are the distinct positions.
The shift still uses the original, ordered draws. These identities use the
submitted openings, so they need no collision or immutability hypothesis.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAccess

open InputIndexedOracle (Input World block)
open HayateProfiles (Tape root)
open HayateGoldSix (K)
open HayateWhir (Frame Round)
open HayateWhirScript (Proof round)
open HayateBlocks (Access)
open HayateMultiproof (Opening)
open HayateFetch (indices advance compare)
open HayateSumcheck (Claim Bytes Messages challenges)
open HayateSumcheckScript (endpoints)
open HayateQuantumFold (firstBytes scalar)
open HayateCandidates (Row)
open NativeIndexRequest (typedDraws)
open WhirNoPowQueries (observeNoPow)
open WhirMultiProof (Cache)
open WhirCosetEvaluation (domain inverses value)
open WhirRankedQueries (leaf)
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {b k d t : Nat} {f : Frame b k d t} {cache : Cache} {a : Access b k}
    {raw : Bytes k} {c : Claim} {x : Input} {w : World} {v : Row}
    {ids : List Nat}

def page (w : World) (x : Input) : Tape := block w x 0 (576*8)

theorem query (x : Input) (w : World) (small : t ≤ 576) :
    firstBytes small (page w x) = observeNoPow x t w := by
  funext i
  change w (.inl (x,0 + i.val)) = w (.inl (x,i.val))
  rw [Nat.zero_add]

def ranked (b t : Nat) (w : World) (x : Input) :=
  ((List.ofFn (typedDraws b t (observeNoPow x t w))).map Fin.val).mergeSort.dedup

theorem sorted (f : Frame b k d t) (raw : Bytes k) (x : Input) (w : World) :
    indices (round f raw (page w x)) = ranked b t w x := by
  rw [HayateFetch.positions]
  simp only [HayateWhirScript.round,query]
  rfl

theorem ticket (f : Frame b k d t) (raw : Bytes k) (x : Input) (w : World) :
    (round f raw (page w x)).index = typedDraws b t (observeNoPow x t w) := by
  funext j
  unfold Round.index
  simp only [HayateWhirScript.round,query]

theorem read_raw (raw : Bytes k) (l : List Tape) :
    HayateDraws.take k (List.ofFn raw ++ l) = raw := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [List.ofFn_succ,List.cons_append,HayateDraws.take,List.headD_cons,List.tail_cons]
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    rw [Fin.cons_succ,ih]

theorem rest (raw : Bytes k) (l : List Tape) :
    (List.ofFn raw ++ l).drop k = l := by
  simp

theorem reply (r : Round b k d t) (a : Access b k) (j : Fin t) :
    HayateFetch.get r a j = some (HayateFetch.fold r a (r.index j).val) := by
  rw [HayateFetch.get,List.getElem?_map,HayateFetch.at_rank]
  rfl

def pending (b k : Nat) (z y : K) (idx : Fin t → Fin (2^b)) (response : Nat → K) :
    HayateShift.Points t where
  point := Fin.cons z (fun j => domain (root (b+k)^(2^k)) b (idx j))
  answer := Fin.cons y (fun j => response (idx j).val)

def Answer (a : Access b k) (raw : Bytes k) (i : Nat) :=
  WhirCosetFold.fold (inverses (root (b+k)) k (leaf b i)) k (a.opened i) (challenges raw)

theorem computed (f : Frame b k d t) (a : Access b k) (raw : Bytes k)
    (x : Input) (w : World) (z y : K) :
    HayateFetch.points (round f raw (page w x)) a z y =
      pending b k z y (typedDraws b t (observeNoPow x t w)) (Answer a raw) := by
  simp only [HayateFetch.points,pending,reply,Option.getD_some,ticket]
  rfl

/-- The response reconstructed from the checked leaves, without replacing
it by the frozen row. -/
def shift (a : Access b k) (c : Claim) (msg : Messages k) (raw : Bytes k)
    (d : Nat) (w : World) (x : Input) (t : Nat) (z : Tape) (y : K) (g : Tape) :=
  (pending b k (scalar z) y (typedDraws b t (observeNoPow x t w)) (Answer a raw)).shifted
    (HayateSumcheck.endClaim k c msg raw) d (scalar g)

theorem shifted (f : Frame b k d t) (a : Access b k) (c : Claim) (raw : Bytes k)
    (x : Input) (w : World) (z : Tape) (y : K) (g : Tape) :
    advance (round f raw (page w x)) a c z y g = shift a c f.msg raw d w x t z y g := by
  rw [advance,computed]
  rfl

variable {bs : List Bool} {p : Proof d bs} {z g : Tape} {y : K} {l : List Tape}

theorem next (word : a.frozen = f.word) (o : Opening p)
    (sorted_ids : ids = ranked b t w x) (check : a.check cache ids)
    (ok : endpoints k c f.msg raw)
    (tail : o.verify cache (shift a c f.msg raw d w x t z y g) l) :
    (Opening.next f y a word o).verify cache c (List.ofFn raw ++ z :: page w x :: g :: l) := by
  rw [Opening.verify,HayateDraws.folding,read_raw,rest]
  dsimp only [List.headD_cons,List.tail_cons]
  rw [sorted,shifted,← sorted_ids]
  exact ⟨check,ok,tail⟩

def Matches (a : Access b k) (raw : Bytes k) (v : Row) (d : Nat) (ids : List Nat) :=
  ∀ i : Fin (2^b), i.val ∈ ids →
    value d v (domain (root (b+k) ^ (2^k)) b i) =
      WhirCosetFold.fold (inverses (root (b+k)) k i) k (a.opened i.val) (challenges raw)

theorem compared (a : Access b k) (f : Frame b k d t)
    (sorted_ids : ids = ranked b t w x) (test : Matches a raw v d ids) :
    compare (round f raw (page w x)) a v := by
  intro i hi
  rw [sorted,← sorted_ids] at hi
  have lt : i < 2^b := by
    rw [sorted_ids,ranked,List.mem_dedup,List.mem_mergeSort] at hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.isLt
  have eq := test ⟨i,lt⟩ hi
  have leaf_eq : leaf b i = ⟨i,lt⟩ := Fin.ext (Nat.mod_eq_of_lt lt)
  rw [HayateFetch.fold,leaf_eq]
  exact eq

theorem last (word : a.frozen = f.word)
    (sorted_ids : ids = ranked b t w x) (check : a.check cache ids)
    (ok : endpoints k c f.msg raw) (test : Matches a raw v d ids)
    (target : (HayateSumcheck.endClaim k c f.msg raw).correct d v) :
    (Opening.last f v a word).verify cache c (List.ofFn raw ++ [page w x]) := by
  rw [Opening.verify,HayateDraws.folding,read_raw,rest]
  dsimp only [List.headD_cons]
  rw [sorted,← sorted_ids]
  exact ⟨check,ok,compared _ _ sorted_ids test,target⟩

theorem one (a : Access b 0) (raw : Bytes 0) :
    Answer a raw = fun j => a.opened j 0 := rfl

open HayateCallList (effective)
open HayateDomains (challenge)
open HayateFlow (Walk Cursor receipt identity)
open HayateRustReplay (structure_of_walk)
open HayateFieldRequest (address)
open NativeTranscript (requestInput)

/-- Every non-identity field draw and every query contributes once. The
equality is independent of whether two digests happened to be equal. -/
theorem count {xs : List Input} {cur : Cursor} (walk : Walk w xs cur) :
    (effective xs).length = cur.draws := by
  induction walk with
  | begin => rfl
  | hash _ _ no ih => simp [effective,List.filter_append,no] at ih ⊢; exact ih
  | append _ _ _ _ _ ih => exact ih
  | @bytes _ c h a n fit _ ordinary ih =>
    have yes : challenge (requestInput c.current a n) :=
      (HayateDomains.bytes (structure_of_walk h).current fit n).mpr ordinary
    simpa [effective,yes,HayateFlow.drawn] using ih
  | @field _ c h a n r fit _ _ _ ih =>
    have yes : challenge (address c.current a n) ↔ a ≠ identity :=
      HayateDomains.field (structure_of_walk h).current fit HayateCollector.prime n
    have no : ¬ challenge (receipt r) := HayateDomains.receipt r.phase.consumed
    by_cases eq : a = identity
    · have omit' := mt yes.mp (not_not.mpr eq)
      simp only [effective,List.filter_append,List.filter_cons,omit',no,decide_false,
        Bool.false_eq_true,↓reduceIte,List.filter_nil,List.append_nil,HayateFlow.drawn,ite_eq_left eq]
      exact ih
    · have keep := yes.mpr eq
      simp only [effective,List.filter_append,List.filter_cons,keep,no,decide_false,decide_true,
        Bool.false_eq_true,↓reduceIte,List.filter_nil,List.length_append,List.length_cons,
        List.length_nil,HayateFlow.drawn,ite_eq_right eq]
      exact congrArg (· + 1) ih
  | fork h a v fit len _ _ ih =>
    have no := HayateDomains.seed (structure_of_walk h).current fit len
    simpa [effective,no,HayateFlow.split] using ih
  | finish h _ _ _ ih =>
    have no := HayateDomains.finish (structure_of_walk h).current
    simpa [effective,no,HayateFlow.join] using ih
end
end FormalProof4FHE.HasteBoots.HayateRustAccess
