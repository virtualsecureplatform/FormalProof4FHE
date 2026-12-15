module
public import FormalProof4FHE.HasteBoots.WhirHonestCounts
public import FormalProof4FHE.HasteBoots.WhirHonestColumns

@[expose] public section
/-! A masked multiplicity row for the actual registered tables.
On duplicate entries, use the first matching index. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLookup
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data req)
open WhirLiftSource (Tables)
open WhirLookupLayout (Req Rep unique rep heights assignment)
open WhirHonestColumns (source denominator)
open WhirHonestRepetitions (group request assigned)
open WhirHonestCounts (Fits memory atIndex)
open WhirTopFraction (Row registration)
open WhirGkrTree (leaf ratio)
open MatrixFold (Cube)
open scoped Classical
noncomputable section

variable {s : Setup} {n m : ℕ} (c : Chain s n m) (d : Data s) (t : Tables d)

def active (r : Req s.keys) (u : Cube (s.layers+1)) :=
  (FlatMatrixFold.index _ u).val < d.logical r

def Member := ∀ r u, active d r u → source d t r u ∈ (s.keys.get r).table

def pick (r : Req s.keys) (u : Cube (s.layers+1)) :=
  (s.keys.get r).table.idxOf (source d t r u)

theorem fits (h : Member d t) : Fits s.keys (active d) (pick d t) := by
  intro r u hu
  rw [heights,WhirLookupLayout.matched]
  exact List.idxOf_lt_length_of_mem (h r u hu)

def mult (a tail : Memory) := memory s.keys (active d) (pick d t) a tail s.off

abbrev Group (s : Setup) := Fin (WhirLookupLayout.count s.keys)

def inverse (g : Group s) (j : Fin (heights s.keys (group s.keys g))) :=
  let yz := c.stage.draws g
  (WhirLookupWeights.row yz.1 1 yz.2 (((unique s.keys).get (group s.keys g)).table.get j))⁻¹

def term (g : Group s) (r : Req s.keys) :=
  ∑ u, if active d r u then atIndex s.keys (group s.keys g) (inverse c g) (pick d t r u) else 0

theorem read (h : Member d t) (i : Row s) (u : Cube (s.layers+1)) (hu : active d (req i) u) :
    let g := assignment s.keys i
    atIndex s.keys (group s.keys g) (inverse c g) (pick d t (req i) u) =
      (leaf c d t i 1 u)⁻¹ := by
  let g := assignment s.keys i
  have eq : (unique s.keys).get (group s.keys g) = s.keys.get (req i) := by
    rw [show group s.keys g = rep s.keys (req i) from assigned s.keys i,
      WhirLookupLayout.matched]
  have lt : pick d t (req i) u < heights s.keys (group s.keys g) := by
    rw [heights,eq]
    exact List.idxOf_lt_length_of_mem (h _ _ hu)
  have atRow : ((unique s.keys).get (group s.keys g)).table.get
      ⟨pick d t (req i) u,lt⟩ = source d t (req i) u := by
    have aux (l : List (List NativeFields.Goldilocks)) (e : l = (s.keys.get (req i)).table)
        (b : pick d t (req i) u < l.length) :
        l.get ⟨pick d t (req i) u,b⟩ = source d t (req i) u := by
      subst l
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (h _ _ hu))
    exact aux _ (congrArg (·.table) eq) lt
  dsimp only
  rw [atIndex,dite_eq_left lt,inverse]
  exact congrArg Inv.inv ((congrArg
    (WhirLookupWeights.row (c.stage.draws g).1 1 (c.stage.draws g).2) atRow).trans
      (denominator d t c i u))

theorem ratios (h : Member d t) (i : Row s) :
    ratio (leaf c d t) i = term c d t (assignment s.keys i) (req i) := by
  unfold ratio term
  apply Finset.sum_congr rfl
  intro u _
  unfold active
  change (if (FlatMatrixFold.index _ u).val < d.logical (req i) then (1 : K) else 0) / leaf c d t i 1 u = _
  split
  next hu => rw [one_div,read c d t h i u hu]
  next => rw [zero_div]

theorem counted (a tail : Memory) (g : Group s) (h : Member d t) :
    WhirMultiplicity.rhs (registration s c.stage.top c.stage.draws c.stage.delta) a
      (mult d t a tail) g =
    ∑ r, if rep s.keys r = group s.keys g then term c d t g r else 0 := by
  refine Eq.trans ?_ (WhirHonestCounts.weighted s.keys (active d) (pick d t)
    (group s.keys g) (inverse c g) (fits d t h))
  unfold WhirMultiplicity.rhs
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun x : NativeFields.Goldilocks => x • inverse c g j)
    (WhirHonestCounts.cell s.keys (active d) (pick d t) a tail s.off (group s.keys g) j)

theorem grouped (a tail : Memory) (g : Group s) (h : Member d t) :
    WhirMultiplicity.rhs (registration s c.stage.top c.stage.draws c.stage.delta) a
      (mult d t a tail) g =
    ∑ i : Row s, if assignment s.keys i = g then ratio (leaf c d t) i else 0 := by
  rw [counted c d t a tail g h,← WhirHonestRepetitions.regroup s.keys g (term c d t g)]
  apply Finset.sum_congr rfl
  intro i _
  split
  next eq =>
    rw [ratios c d t h i,eq]
    rfl
  next => rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestLookup
