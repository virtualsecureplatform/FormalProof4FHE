module
public import FormalProof4FHE.HasteBoots.WhirGkrTerminal

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLiftSource
open NativeFields (Goldilocks)
open WhirPulled (Lane Vector Source clear base lift)
open WhirAuxBuilder (Linear add scale total value read_add read_scale read_total)
open WhirOtp (Memory)
open MatrixFold (Cube foldFirst foldAll weight)
open Matrix
noncomputable section

variable {p n m u : ℕ}
abbrev Mat (p : ℕ) := Matrix (Lane p) (Lane p) Goldilocks
abbrev Pairs (p : ℕ) := List (Bool → Mat p)

def bottom : (d : ℕ) → (xs : Pairs p) → (Cube xs.length → Vector p) →
    Cube (xs.drop d).length → Vector p
  | 0, _, t => t
  | _+1, [], t => t
  | d+1, pair :: tail, t => bottom d tail (foldFirst pair t)

theorem cut (d : ℕ) (xs : Pairs p) (t : Cube xs.length → Vector p) :
    foldAll xs t = foldAll (xs.drop d) (bottom d xs t) := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    cases xs with
    | nil => rfl
    | cons pair tail => exact ih tail (foldFirst pair t)

variable (xs : Pairs p) (addr : Cube xs.length → Option (Fin u))

def expand (t : Fin u → Vector p) (i : Cube xs.length) : Vector p :=
  match addr i with
  | none => 0
  | some j => t j

def physical (j : Fin u) : Mat p :=
  ∑ i, if addr i = some j then weight xs i else 0

theorem merged (t : Fin u → Vector p) :
    foldAll xs (expand xs addr t) = ∑ j, physical xs addr j *ᵥ t j := by
  rw [MatrixFold.foldAll_eq_weightedEvaluation,MatrixFold.weightedEvaluation]
  simp only [physical,Matrix.sum_mulVec]
  rw [Finset.sum_comm (f := fun j i => (if addr i = some j then weight xs i else 0) *ᵥ t j)]
  apply Finset.sum_congr rfl
  intro i _
  unfold expand
  cases e : addr i with
  | none => simp
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp
    · intro v _ ne
      simp [Ne.symm ne]
    · exact fun h => False.elim (h (Finset.mem_univ _))

structure Rows (p u : ℕ) where
  off : ℕ
  masked : Fin u → Vector p
  fit : off + u*(4+p) ≤ WhirStageWeights.usable

def entry (r : Rows p u) (i : Fin u) : Source p :=
  ⟨r.masked i,r.off + i.val*(4+p),by
    have h := Nat.mul_le_mul_right (4+p) i.isLt
    rw [Nat.succ_mul] at h
    have le := r.fit
    omega⟩

variable (x : Source p) (r : Rows p u) (a g : Memory)
def check (j : Lane p) : Linear m :=
  add (base x j) (scale (-1) (total fun i => total fun v =>
    scale (lift (physical xs addr i j v)) (base (entry r i) v)))

theorem aggregate (ok : ∀ j, value a g (check (m := m) xs addr x r j) = 0) :
    clear x a = foldAll xs (expand xs addr (fun i => clear (entry r i) a)) := by
  rw [merged]
  funext j
  have h := ok j
  simp only [check,read_add,read_scale,read_total,WhirPulled.read_base,neg_one_mul,← sub_eq_add_neg] at h
  apply lift.injective
  simp only [Finset.sum_apply,Matrix.mulVec,dotProduct,map_sum,map_mul]
  exact sub_eq_zero.mp h

abbrev Query (p n : ℕ) := PackedSumcheckSubclaim.Query Goldilocks (4+p) n

variable (q : Query p n) (d : ℕ)
def lower (t : Cube n → Vector p) :=
  bottom d q.toList (fun i => t (q.cubeEquiv.symm i))

theorem opening (map : Cube (q.toList.drop d).length → Option (Fin u))
    (t : Cube n → Vector p)
    (ok : ∀ j, value a g (check (m := m) (q.toList.drop d) map x r j) = 0)
    (rows : lower q d t = expand (q.toList.drop d) map (fun i => clear (entry r i) a)) :
    clear x a = q.fold t := by
  rw [PackedSumcheckSubclaim.Query.fold_eq_list,cut d,aggregate _ _ _ _ _ _ ok,← rows]
  rfl

open WhirGkrTerminal (Data point)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirUsedSources (source rep Opens)
open NativeRootMessage (Digest)

variable {s : Setup} (c : Chain s n m) (data : Data s)
abbrev Rep := { i : WhirUsedSources.Id data.bank // rep data.bank i = i }
abbrev Target := Rep data × Lane data.shape.extra

def original := (WhirGkrTerminal.q c data).query

structure Lift where
  depth : ℕ
  fits : depth ≤ data.shape.vars
  count : Rep data → ℕ
  rows : ∀ i, Rows data.shape.extra (count i)
  layout : ∀ i, Cube ((original c data).toList.drop depth).length → Option (Fin (count i))

variable (z : Lift c data)
def equation (t : Target data) : Linear m :=
  check ((original c data).toList.drop z.depth) (z.layout t.1)
    (source data.bank t.1.val) (z.rows t.1) t.2

abbrev Tables := Digest → WhirPulled.Table data.shape

def Logical (tables : Tables data) :=
  ∀ i : Rep data, lower (original c data) z.depth (tables (data.bank.root i.val)) =
    expand ((original c data).toList.drop z.depth) (z.layout i)
      (fun j => clear (entry (z.rows i) j) a)

theorem opens (tables : Tables data)
    (ok : ∀ t, value a g (equation c data z t) = 0)
    (rows : Logical a c data z tables) :
    Opens data.shape (point c) data.bank a tables := by
  intro i hi
  let r : Rep data := ⟨i,hi⟩
  exact opening (source data.bank i) (z.rows r) a g (original c data) z.depth
    (z.layout r) _ (m := m) (fun lane => ok (r,lane)) (rows r)

def RowError (tables : Tables data) :=
  ∃ (i : Rep data), ∃ j,
    lower (original c data) z.depth (tables (data.bank.root i.val)) j ≠
      expand ((original c data).toList.drop z.depth) (z.layout i)
        (fun k => clear (entry (z.rows i) k) a) j

theorem transfer (tables : Tables data) (accepted : WhirGkrTerminal.Valid c data a)
    (ok : ∀ t, value a g (equation c data z t) = 0) (i : WhirTopFraction.Row s)
    (bad : WhirGkrTerminal.sum c i a 1 ≠
      WhirGkrTerminal.expected c data i (WhirGkrTerminal.trueValues c data tables)) :
    RowError a c data z tables := by
  by_contra no
  have good : Logical a c data z tables := by
    intro r
    funext j
    by_contra h
    exact no ⟨r,j,h⟩
  exact bad (WhirGkrTerminal.authentic c data i a tables accepted (opens a g c data z tables ok good))
end
end FormalProof4FHE.HasteBoots.WhirLiftSource
