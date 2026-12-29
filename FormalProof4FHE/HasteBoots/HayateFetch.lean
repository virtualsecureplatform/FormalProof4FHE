module
public import FormalProof4FHE.HasteBoots.HayateBlocks
public import FormalProof4FHE.HasteBoots.WhirRankedQueries

@[expose] public section
/-!
# From deduplicated multiproofs to the ordered WHIR equations

The verifier checks one block per distinct position. Intermediate
rounds read the folded value at the rank of each original draw.
The terminal comparison iterates only over distinct positions.
Both sorting branches in the implementation satisfy the rank law.
-/
namespace FormalProof4FHE.HasteBoots.HayateFetch

open HayateGoldSix (K)
open HayateWhir (Round)
open HayateCandidates (Row)
open HayateProfiles (Tape root)
open HayateQuantumFold (firstBytes scalar)
open HayateSumcheck (Claim challenges)
open HayateShift (Points)
open HayateBlocks (Access)
open WhirCosetEvaluation (domain inverses value)
open WhirMultiProof (Cache)
open WhirRankedQueries (ranked correct leaf)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

variable {b k d t : ℕ} (r : Round b k d t) (a : Access b k) (final : Cache)

def draws := (List.ofFn r.index).map Fin.val
def sorted := ranked (draws r)
def indices := (sorted r).unique

theorem positions : indices r = HayateQuery.positions b (firstBytes r.fits r.query) :=
  (correct (draws r)).1

theorem nat_rank (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (ranked xs).unique[(ranked xs).rank i]? = some xs[i] :=
  (correct xs).2 ⟨i,hi⟩

theorem at_rank (j : Fin t) : (indices r)[(sorted r).rank j.val]? = some (r.index j).val := by
  have hi : j.val < (draws r).length := by simp only [draws,List.length_map,List.length_ofFn]; exact j.isLt
  have eq : (draws r)[j.val] = (r.index j).val := by
    simp only [draws,List.getElem_map,List.getElem_ofFn]
  exact (nat_rank _ _ hi).trans (congrArg some eq)

theorem member (j : Fin t) : (r.index j).val ∈ indices r :=
  List.mem_iff_getElem?.mpr ⟨_,at_rank r j⟩

theorem address (i : Fin (2^b)) : leaf b i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

def fold (i : ℕ) := WhirCosetFold.fold (inverses (root (b+k)) k (leaf b i)) k
  (a.opened i) (challenges r.raw)

def get (j : Fin t) := ((indices r).map (fold r a))[(sorted r).rank j.val]?

def points (z y : K) : Points t :=
  ⟨Fin.cons z (fun j => domain (root (b+k) ^ (2^k)) b (r.index j)),
    Fin.cons y (fun j => (get r a j).getD 0)⟩

def advance (c : Claim) (z : Tape) (y : K) (g : Tape) :=
  (points r a (scalar z) y).shifted (r.state c) d (scalar g)

def compare (target : Row) := ∀ i ∈ indices r,
  value d target (domain (root (b+k) ^ (2^k)) b (leaf b i)) = fold r a i

variable (word : a.frozen = r.word) (ok : a.check final (indices r)) (safe : ¬ a.loss final)
include word ok safe

theorem read (i : Fin (2^b)) (hi : i.val ∈ indices r) :
    fold r a i.val =
      WhirCosetFold.fold (inverses (root (b+k)) k i) k (r.word i) (challenges r.raw) := by
  rw [fold,address,← a.agree _ _ ok safe i hi,word]

theorem fetch (j : Fin t) :
    get r a j = some (WhirCosetFold.fold (inverses (root (b+k)) k (r.index j)) k
      (r.word (r.index j)) (challenges r.raw)) := by
  rw [get,List.getElem?_map,at_rank,Option.map_some,read _ _ _ word ok safe _ (member r j)]

theorem ordered (z y : K) : points r a z y = r.points z y := by
  have eq (j : Fin t) := fetch r a final word ok safe j
  simp only [points,Round.points,eq,Option.getD_some]

theorem next (c : Claim) (z : Tape) (y : K) (g : Tape) :
    advance r a c z y g = r.advance c z y g := by
  rw [advance,ordered _ _ _ word ok safe]
  rfl

theorem last (target : Row) (test : compare r a target) :
    HayateQuery.hits (r.mask target) (firstBytes r.fits r.query) := by
  apply (HayateQuery.hits_iff _ _).mpr
  intro j
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have eq := test _ (member r j)
  rw [address,read _ _ _ word ok safe _ (member r j)] at eq
  exact eq

theorem comparison (target : Row) :
    compare r a target ↔ HayateQuery.hits (r.mask target) (firstBytes r.fits r.query) := by
  refine ⟨last _ _ _ word ok safe target,?_⟩
  intro test i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (test i (by rwa [← positions r]))
  rw [address,read _ _ _ word ok safe _ hi]
  exact (Finset.mem_filter.mp hj).2

end
end FormalProof4FHE.HasteBoots.HayateFetch
