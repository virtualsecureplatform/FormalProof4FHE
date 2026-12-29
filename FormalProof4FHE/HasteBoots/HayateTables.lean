module
public import FormalProof4FHE.HasteBoots.HayateRoots
public import FormalProof4FHE.HasteBoots.WhirTableRows
public import FormalProof4FHE.HasteBoots.WhirSlotScan

@[expose] public section
/-!
# Binding a vector of tables in public row order

Each commitment fixes one descriptor at its own observation time.
A group payload is a concatenation in slot order. The matrix used by
the algebraic verifier is in table order. Tables may have different
positive heights. Several slots may share a tree and authentication
path. The switching case has exactly one row per table.
-/
namespace FormalProof4FHE.HasteBoots.HayateTables

open NativeRootMessage (Digest)
open WhirMultiProof (Raw Descriptor Cache baseValue)
open WhirTableSlots (Tables Valid count table index order lt at_slot)
open WhirTableRows (height group localRow globalRow)
open WhirLookupLayout (unpack)
open HayateBlocks (Row base matrix checked changed supplied)
open HayateRoots (descriptor linked bad)
open HayateBase (up)
open HayateBundles (Matrix)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

structure Layout (n : ℕ) where
  lift : Bool
  ctx : Digest
  rows : Fin n → ℕ
  commit : Fin n → Digest
  cap : ℕ
  single : lift = false → ∀ i, rows i = 1

namespace Layout
variable {n : ℕ} (a : Layout n) (d : Fin n → Descriptor)

abbrev size := ∑ i, a.rows i
abbrev Values := ∀ i, ℕ → Fin (a.rows i) → Raw
abbrev bind : Tables n := ⟨a.ctx,a.rows,a.commit,d⟩
abbrev Paths := Fin (order (a.bind d)).length → List Digest
abbrev Good := Valid (a.bind d) a.cap

variable (ok : a.Good d) (values : a.Values) (paths : a.Paths d)

def join (i : Fin n) (b : ℕ) (j : Fin (group (a.bind d) ok i).rows) :=
  let x := (finSigmaFinEquiv (n := height (a.bind d) ok i)).symm j
  values (table (a.bind d) ok i x.1) b x.2

theorem select (i : Fin n) (b : ℕ) (s : Fin (count (a.bind d) i))
    (j : Fin (height (a.bind d) ok i s)) :
    a.join d ok values i b (finSigmaFinEquiv (n := height (a.bind d) ok i) ⟨s,j⟩) =
      values (table (a.bind d) ok i s) b j := by
  exact congrArg (fun x : Σ s, Fin (height (a.bind d) ok i s) =>
    values (table (a.bind d) ok i x.1) b x.2) (unpack (height (a.bind d) ok i) ⟨s,j⟩)

theorem recover (i : Fin n) (b : ℕ) (j : Fin (a.rows i)) :
    a.join d ok values i b (localRow (a.bind d) ok i j) = values i b j := by
  rw [localRow,select]
  have move (l : Fin n) (h : l = i) (e : a.rows i = a.rows l) :
      values l b (j.cast e) = values i b j := by subst l; rfl
  exact move _ (at_slot (a.bind d) ok i) _

variable (old : Fin n → Cache)

def row (i : Fin n) (j : Fin (a.rows i)) : Row :=
  ⟨⟨old i,(d i).tree⟩,(group (a.bind d) ok i).rows,localRow (a.bind d) ok i j,
    ⟨a.join d ok values i,paths ⟨index (a.bind d) i,lt (a.bind d) i⟩⟩⟩

def unpackRow (x : Fin a.size) := (finSigmaFinEquiv (n := a.rows)).symm x

def flatten (x : Fin a.size) :=
  a.row d ok values paths old (a.unpackRow x).1 (a.unpackRow x).2

theorem address (i : Fin n) (j : Fin (a.rows i)) :
    a.flatten d ok values paths old (globalRow (a.bind d) i j) =
      a.row d ok values paths old i j :=
  congrArg (fun x : Σ i, Fin (a.rows i) => a.row d ok values paths old x.1 x.2)
    (unpack a.rows ⟨i,j⟩)

theorem in_order (i : Fin n) (j : Fin (a.rows i)) (b : ℕ) :
    supplied (a.flatten d ok values paths old) b (globalRow (a.bind d) i j) =
      up (baseValue (values i b j)) := by
  rw [supplied,address]
  simp only [row,recover]

variable (b : ℕ) (final : Cache) (indices : List ℕ)

structure Verified : Prop where
  links : ∀ i, linked a.lift a.ctx (a.commit i) final (d i)
  trees : ∀ i,
    (HayateLeaves.Tree.mk (old i) (d i).tree).checked
      (base a.lift a.ctx (group (a.bind d) ok i).rows) b final indices
        ⟨a.join d ok values i,paths ⟨index (a.bind d) i,lt (a.bind d) i⟩⟩

def loss := ∃ i, bad a.lift a.ctx (old i) (a.commit i) b final

def tags := fun i => descriptor a.lift a.ctx (old i) (a.commit i)

variable (pass : a.Verified d ok values paths old b final indices)
    (safe : ¬ a.loss old b final)

include pass in
theorem checks : checked a.lift a.ctx (a.flatten d ok values paths old) b final indices :=
  fun x => pass.trees (a.unpackRow x).1

include pass safe in
theorem fixed (pos : 0 < b) : a.tags old = d := by
  funext i
  exact HayateRoots.identified _ _ _ _ _ _ (fun h => safe ⟨i,h⟩) (d i)
    (pass.links i) pos (pass.trees i)

include safe in
theorem stable (eq : a.tags old = d) : ¬ changed (a.flatten d ok values paths old) b final := by
  subst d
  rintro ⟨x,h⟩
  have hs := HayateRoots.inner a.lift a.ctx (old (a.unpackRow x).1)
    (a.commit (a.unpackRow x).1) b final (fun e => safe ⟨_,e⟩)
  exact h.elim hs.1 hs.2

/-- The frozen matrix has no dependency on the opening, even when
    slot validation fails. In that case it is the all-zero matrix. -/
def frozen : Matrix (2^b) a.size :=
  if h : a.Good (a.tags old) then
    matrix a.lift a.ctx (a.flatten _ h 0 (fun _ => []) old) b
  else 0

theorem origin (eq : a.tags old = d) :
    a.frozen old b = matrix a.lift a.ctx (a.flatten d ok values paths old) b := by
  subst d
  rw [frozen,dite_eq_left ok]
  rfl

include pass safe in
theorem read (pos : 0 < b) (i : Fin n) (j : Fin (a.rows i)) (x : Fin (2^b))
    (asked : x.val ∈ indices) :
    a.frozen old b (globalRow (a.bind d) i j) x = up (baseValue (values i x.val j)) := by
  have eq := a.fixed _ _ _ _ _ _ _ _ pass safe pos
  rw [a.origin d ok values paths old b eq]
  exact (HayateBlocks.reading _ _ _ (a.checks _ _ _ _ _ _ _ _ pass)
    (a.stable _ _ _ _ _ _ _ safe eq) _ asked _).trans
      (a.in_order d ok values paths old i j x.val)

include safe in
theorem unchanged (le : ∀ i, WhirCacheAgreement.Extends (old i) final) :
    a.frozen old b = a.frozen (fun _ => final) b := by
  have eq : a.tags old = a.tags (fun _ => final) := funext fun i =>
    HayateRoots.unchanged _ _ _ _ _ _ (fun e => safe ⟨i,e⟩) (le i)
  unfold frozen
  rw [← eq]
  split
  · next h =>
      funext row j
      let i := (a.unpackRow row).1
      let e := base a.lift a.ctx (group (a.bind (a.tags old)) h i).rows
      have hs := HayateRoots.stable a.lift a.ctx (old i) (a.commit i) b final
        (fun z => safe ⟨i,z⟩) (le i) e j
      have same := congrFun eq i
      unfold tags at same
      dsimp only at same
      rw [← same] at hs
      exact congrArg (fun xs => up (baseValue (xs (localRow (a.bind (a.tags old)) h i
        (a.unpackRow row).2)))) hs
  · rfl

include ok in
theorem allocation : ∃ out, WhirSlotScan.scan (a.bind d) (List.finRange n) ∅ n = some (out,0) :=
  WhirSlotScan.complete _ ok

include pass safe in
theorem all_read (pos : 0 < b) (y : Fin a.size) (x : Fin (2^b)) (asked : x.val ∈ indices) :
    a.frozen old b y x = up (baseValue (values (a.unpackRow y).1 x.val (a.unpackRow y).2)) := by
  have h := a.read _ _ _ _ _ _ _ _ pass safe pos (a.unpackRow y).1 (a.unpackRow y).2 x asked
  have eq : globalRow (a.bind d) (a.unpackRow y).1 (a.unpackRow y).2 = y :=
    (finSigmaFinEquiv (n := a.rows)).apply_symm_apply y
  rw [eq] at h
  exact h

theorem switch_size (plain : a.lift = false) : a.size = n := by
  simp [size,a.single plain]

theorem switch_index (plain : a.lift = false) (i : Fin n) :
    (a.unpackRow (i.cast (a.switch_size plain).symm)).1 = i := by
  let j : Fin (a.rows i) := ⟨0,by rw [a.single plain]; decide⟩
  have h : i.cast (a.switch_size plain).symm = finSigmaFinEquiv (n := a.rows) ⟨i,j⟩ := by
    apply Fin.ext
    rw [finSigmaFinEquiv_apply]
    simp [a.single plain,j]
  rw [h,unpackRow,unpack]

end Layout
end
end FormalProof4FHE.HasteBoots.HayateTables
