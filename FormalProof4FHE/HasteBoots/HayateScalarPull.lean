module
public import FormalProof4FHE.HasteBoots.HayateScalarWeights

@[expose] public section
/-!
# The scalar pullback inside a multi-query opening

Read the first eight answers at a row slot. All coefficients for
the other (possibly padded) queries are zero. The lookup stage
therefore realizes the scalar weight equation required by the registry
even if another stage uses many more queries.
-/
namespace FormalProof4FHE.HasteBoots.HayateScalarPull

open HayateGoldSix (K)
open HayateReadRows (Plan)
open HayatePullback (Pull project)
open HayateStagePrefix (Size)
open HayateDeferredBytes (Question)
open HayateDeferredOrder (Stage Stages)
open HayateDeferredWeights (coefficient)
open HayateScalarQuery (Broadcast)
open HayateOpening (weights)
open HayateDeferredPadding (covered)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {m q : ℕ}

def coeff (i : Fin (q*8)) : K := if h : i.val < 8 then project ⟨i.val,h⟩ else 0

def pull (q : ℕ) (slot : Fin m) : Pull m q 8 := ⟨slot,coeff⟩

def first (pos : 0 < q) (j : Fin 8) : Fin (q*8) := ⟨j.val,by omega⟩

theorem project_sum (pos : 0 < q) (f : Fin (q*8) → K) :
    ∑ i, coeff i * f i = ∑ j, project j * f (first pos j) := by
  symm
  have inj : Function.Injective (first pos) := fun i j e => Fin.ext (congrArg (@Fin.val (q*8)) e)
  refine Fintype.sum_of_injective (first pos) inj _ _ ?_ ?_
  · intro i outside
    have large : ¬ i.val < 8 := fun h => outside ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    rw [coeff,dite_eq_right large,zero_mul]
  intro j
  have inRange : (first pos j).val < 8 := j.isLt
  rw [coeff,dite_eq_left inRange]
  rfl

variable {r d : ℕ} {p : Plan r} {xs : List K} {a : Question}
variable (v : Stages p) (s : Fin v.length) (t : Fin (v.heights s))

theorem positive (h : v[s.val].queries[0]? = some a) : 0 < v.qmax :=
  (List.getElem?_eq_some_iff.mp h).choose.trans_le (covered v s)

theorem at_point (form : Broadcast a xs) (min : 4 ≤ d) (size : d ≤ xs.length)
    (query : v[s.val].queries[0]? = some a) (plain : v[s.val].transform = false) :
    (pull v.qmax (v.slot s t)).matchesAt (v.request d) (xs.take d) := by
  intro i hi
  have len : (xs.take d).length = d := by simp [size]
  rw [len] at hi
  change ∑ j : Fin (v.qmax*8), coeff j * (v.request d).weights j
    ((v.request d).stage (v.slot s t)) i = _
  rw [(v.address d s t).1,project_sum (positive v s query)]
  refine Eq.trans ?_ (HayatePullback.projection (weights (xs.take d) i))
  refine Finset.sum_congr rfl fun j _ => congrArg (project j * ·) ?_
  change v[s.val].weight d j.val i = _
  have h := v[s.val].weight_slot d 0 j a query
  rw [Nat.zero_mul,Nat.zero_add,plain] at h
  rw [h,HayateScalarWeights.low form min size _ _ hi]

theorem value (d : ℕ) (pos : 0 < v.qmax) :
    (pull v.qmax (v.slot s t)).value (v.request d) =
      ∑ j : Fin 8, project j * v[s.val].value t j.val := by
  change ∑ i : Fin (v.qmax*8), coeff i * (v.request d).claims (v.slot s t) i = _
  refine (project_sum pos (fun i => (v.request d).claims (v.slot s t) i)).trans ?_
  refine Finset.sum_congr rfl fun i _ => congrArg (project i * ·) ?_
  exact v.claim d s t (first pos i)

end
end FormalProof4FHE.HasteBoots.HayateScalarPull
