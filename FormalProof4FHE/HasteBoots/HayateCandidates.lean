module
public import FormalProof4FHE.HasteBoots.HayateOod
public import FormalProof4FHE.HasteBoots.HayateProfiles

@[expose] public section
/-!
# A certified list for each received word

A candidate is represented by its univariate polynomial. The Boolean
table is recovered in the little-endian order used in folding. A single
out-of-domain reply fixes the target for the preceding coset queries
outside the explicitly counted exceptional set.
-/
namespace FormalProof4FHE.HasteBoots.HayateCandidates

open HayateGoldSix (K)
open HayateFold HayateProfiles WhirCounting WhirCosetEvaluation
open WhirCosetFold (Block)
open WhirFoldTransfer (layout sample close)
open WhirBooleanRows (decode)
open WhirSharedSumcheck (folds)
open Polynomial Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {b k d : ℕ} {agr : ℚ}

abbrev Row := ℕ → K

def row (d : ℕ) (p : K[X]) : Row := decode d p.coeff
def polynomial (d : ℕ) (a : Row) : K[X] := WhirAuxLinear.poly (coeffs d a)

theorem degree (d : ℕ) (a : Row) : (polynomial d a).natDegree < 2^d := by
  have pos : 0 < 2^d := by positivity
  exact (WhirFoldTransfer.poly_degree pos _).trans_lt (by omega)

theorem recovered (d : ℕ) (a : Row) (i : ℕ) (hi : i < 2^d) :
    row d (polynomial d a) i = a i := by
  rw [← WhirBooleanRows.decode_encode d a i hi]
  apply WhirBooleanRows.decode_congr d _ _ hi
  intro j hj
  exact WhirAuxLinear.coeff (coeffs d a) ⟨j,hj⟩

theorem encoded (d : ℕ) (a : Row) (z : K) : (polynomial d a).eval z = value d a z := by
  rw [polynomial, WhirAuxLinear.evaluate, power_sum]

theorem evaluate (p : K[X]) (deg : p.natDegree < 2^d) (z : K) :
    value d (row d p) z = p.eval z :=
  WhirBooleanRows.deep_eval p deg z

theorem folds_same (xs : List K) {a a' : Row}
    (h : ∀ i < 2^(d+xs.length), a i = a' i) :
    ∀ i < 2^d, folds xs a i = folds xs a' i := by
  induction xs generalizing a a' with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    intro i hi
    rw [List.length_cons, ← Nat.add_assoc, pow_succ] at h
    unfold WhirSharedSumcheck.fold
    rw [h _ (by omega),h _ (by omega)]

structure Book (d : ℕ) where
  list : Finset K[X]
  length : list.card ≤ 2^35
  degree : ∀ p ∈ list, p.natDegree < 2^d

namespace Book
variable (s : Book d)

def clash := HayateOod.ambiguous (· ∈ s.list) (fun p z => p.eval z)

theorem clash_count : 2 * (univ.filter s.clash).card ≤ 2^d * (2^35)^2 := by
  apply HayateOod.pairs
  · intro t h
    exact (card_le_card (show t ⊆ s.list from fun x hx => h x hx)).trans s.length
  intro u v hu hv ne
  exact ⟨u,v,s.degree u hu,s.degree v hv,ne,fun _ e => e⟩

def select (z y : K) : K[X] :=
  if h : ∃ p ∈ s.list, p.eval z = y then h.choose else 0

theorem unique {p : K[X]} (hp : p ∈ s.list) {z y : K} (clean : ¬ s.clash z)
    (reply : p.eval z = y) : s.select z y = p := by
  have h : ∃ q ∈ s.list, q.eval z = y := ⟨p,hp,reply⟩
  rw [select,dite_eq_left h]
  by_contra ne
  exact clean ⟨h.choose,p,h.choose_spec.1,hp,ne,h.choose_spec.2.trans reply.symm⟩

def unionRisk {A Y : Type} (t : Finset A) (bad : A → Y → Prop) (z : Y) :=
  ∃ p ∈ t, bad p z

/-- One local event for all candidates. -/
def anyBad (bad : K[X] → K → Prop) := unionRisk s.list bad

theorem union_count {A Y : Type} [Fintype Y] (t : Finset A)
    (bad : A → Y → Prop) (m : ℕ)
    (h : ∀ p ∈ t, (univ.filter (bad p)).card ≤ m) :
    (univ.filter (unionRisk t bad)).card ≤ t.card * m := by
  have sub : (univ.filter (unionRisk t bad)) ⊆ t.biUnion (fun p => univ.filter (bad p)) := by
    intro z hz
    obtain ⟨p,hp,e⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum h).trans ?_))
  rw [sum_const, smul_eq_mul]

theorem anyBad_count (bad : K[X] → K → Prop) (m : ℕ)
    (h : ∀ p ∈ s.list, (univ.filter (bad p)).card ≤ m) :
    (univ.filter (s.anyBad bad)).card ≤ 2^35 * m :=
  (union_count s.list bad m h).trans (Nat.mul_le_mul_right _ s.length)

end Book

abbrev Word (b k : ℕ) := Fin (2^b) → Block K k

variable (p : Params b k d agr) (v : Word b k)

def flat (i : Fin (2^(b+k))) := v ((layout b k).symm i).1 ((layout b k).symm i).2

def near := Close (2^(d+k)) p.minHits (domain (root (b+k)) (b+k)) (flat v)

include p in
theorem distinct : Function.Injective (domain (root (b+k)) (b+k)) := by
  simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0) (w := root (b+k))
    HayateQuantumFold.two p.fits p.pos (half_root p.pos p.width)

theorem finite : ∃ s : Finset K[X], s.card ≤ 2^35 ∧ ∀ x, x ∈ s ↔ near p v x :=
  HayateOod.finite_book _ (p.check.list_bound _ _ (distinct p))

def source : Book (d+k) :=
  ⟨(finite p v).choose, (finite p v).choose_spec.1,
    fun q hq => (((finite p v).choose_spec.2 q).mp hq).1⟩

theorem mem_source (q : K[X]) : q ∈ (source p v).list ↔ near p v q :=
  (finite p v).choose_spec.2 q

theorem pull {α : Fin k → K} {target : Row}
    (h : close (root (b+k)) d p.minHits v α target) :
    ∃ q ∈ (source p v).list,
      ∀ i < 2^d, target i = folds (List.ofFn α) (row (d+k) q) i := by
  obtain ⟨a,eq,hits⟩ := h
  refine ⟨polynomial (d+k) a,(mem_source p v _).mpr ?_,?_⟩
  · refine ⟨degree _ _,_,hits,?_⟩
    intro i hi
    rw [encoded]
    exact (mem_filter.mp hi).2
  · intro i hi
    refine (eq i hi).trans (folds_same _ ?_ i hi)
    rw [List.length_ofFn]
    exact fun j hj => (recovered _ _ j hj).symm

end
end FormalProof4FHE.HasteBoots.HayateCandidates
