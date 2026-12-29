module
public import FormalProof4FHE.HasteBoots.HayateArchiveTapes

@[expose] public section
/-!
# The coset request at the recorded address

The WHIR transcript requests eight bytes for each draw in
one call, without appending an index-domain frame. The two
lists of positions below are the original ordered draws and the
ranked, deduplicated positions in the compact opening.
-/
namespace FormalProof4FHE.HasteBoots.HayateCosets

open InputIndexedOracle (Input World bytes block)
open NativeTranscript (Transcript)
open NativeIndexRequest (word ordered typedDraws)
open TranscriptFrame (fromLittleEndian)
open WhirNoPowQueries (noPowQueryInput noPowPositions)
open HayateWhir (Round)
open HayateFetch (draws indices)
open HayateProfiles (Tape)
open HayateQuantumFold (firstBytes)
open WhirRankedQueries (ranked)
open HayateByteDomain (D left)
open HayateArchive (book table)
open HayateXofReader (Verifier)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 22500

variable {b k d t n : ℕ} {S : Type} (s : Transcript) (w : World) (r : Round b k d t)

def mask (b : ℕ) (x : Input) :=
  ((BitVec.ofNat 64 (fromLittleEndian x)) &&& (BitVec.ofNat 64 (2^b-1))).toNat

theorem word64 (small : b < 64) (x : Input) (len : x.length = 8) :
    mask b x = word (2^b) x := by
  have h := TranscriptFrame.fromLittleEndian_lt x
  rw [len] at h
  have t : 2^b < (2:ℕ)^64 := Nat.pow_lt_pow_right (by decide) small
  have g : 2^b-1 < (2:ℕ)^64 := by omega
  unfold mask word
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show fromLittleEndian x < 2^64 from h), Nat.mod_eq_of_lt g]

def sample (b t : ℕ) (data : Input) :=
  (List.range t).map fun i => mask b ((data.drop (8*i)).take 8)

theorem as_ordered (small : b < 64) (data : Input) (len : data.length = t*8) :
    sample b t data = ordered (2^b) t data := by
  refine List.map_congr_left fun i hi => ?_
  exact word64 small _ (NativeIndexRequest.slice_length t data len ⟨i,List.mem_range.mp hi⟩)

theorem prefixBytes (eq : r.query = block w (noPowQueryInput s t) 0 (576*8)) :
    bytes w (noPowQueryInput s t) 0 (t*8) = List.ofFn (firstBytes r.fits r.query) := by
  rw [eq]
  rfl

theorem ordered_eq (eq : r.query = block w (noPowQueryInput s t) 0 (576*8)) :
    noPowPositions s b t w = draws r := by
  change ordered _ _ (bytes w (noPowQueryInput s t) 0 _) = _
  rw [prefixBytes s w r eq,NativeIndexRequest.ordered_ofFn]
  rfl

theorem exact (small : b < 64) (eq : r.query = block w (noPowQueryInput s t) 0 (576*8)) :
    let xs := sample b t (bytes w (noPowQueryInput s t) 0 (t*8))
    xs = draws r ∧ (ranked xs).unique = indices r ∧
      ∀ i : Fin t, (ranked xs).unique[(ranked xs).rank i.val]? = some (r.index i).val := by
  have len : (bytes w (noPowQueryInput s t) 0 (t*8)).length = t*8 := List.length_ofFn
  have e : sample b t (bytes w (noPowQueryInput s t) 0 (t*8)) = draws r :=
    (as_ordered small _ len).trans (ordered_eq s w r eq)
  dsimp only
  rw [e]
  exact ⟨rfl,rfl,HayateFetch.at_rank r⟩

theorem recorded (v : Verifier n S) (z : S) (j : ℕ) {x : D n}
    (queried : x ∈ HayateCalls.tape v w z j)
    (address : left n x = noPowQueryInput s t)
    (used : r.query = table (book v w z j) x) :
    r.query = block w (noPowQueryInput s t) 0 (576*8) := by
  rw [used,HayateArchive.read _ _ _ _ queried,HayateRetries.actual,address]

end
end FormalProof4FHE.HasteBoots.HayateCosets
