module
public import FormalProof4FHE.HasteBoots.WhirPulled

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirUsedSources
open WhirGoldFour (K basis)
open WhirOtp (Memory)
open WhirStageWeights (usable)
open WhirAuxBuilder (Linear add scale value)
open WhirPulled (Vector Lane Source Query Shape Table base projected scalar clear query mle)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

/-- Used sources in registry order within one parameter context. -/
structure Bank (p : ℕ) where
  size : ℕ
  used : 0 < size
  root : Fin size → Digest
  masked : Fin size → Vector p
  off : ℕ
  fit : off + size*(4+p) ≤ usable

variable {p h m n : ℕ} (b : Bank p)
abbrev Id := Fin b.size

def source (i : Id b) : Source p :=
  ⟨b.masked i,b.off + i.val*(4+p),by
    have h := Nat.mul_le_mul_right (4+p) i.isLt
    rw [Nat.succ_mul] at h
    have fit := b.fit
    omega⟩

def bucket (i : Id b) := Finset.univ.filter (fun j => b.root j = b.root i)
theorem present (i : Id b) : i ∈ bucket b i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
def rep (i : Id b) : Id b := (bucket b i).min' ⟨i,present b i⟩

theorem same_root (i : Id b) : b.root (rep b i) = b.root i :=
  (Finset.mem_filter.mp (Finset.min'_mem (bucket b i) ⟨i,present b i⟩)).2

theorem first {i j : Id b} (eq : b.root j = b.root i) : rep b i ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)

theorem shared {i j : Id b} : rep b i = rep b j ↔ b.root i = b.root j := by
  constructor
  · intro eq
    rw [← same_root b i,← same_root b j,eq]
  · intro eq
    exact le_antisymm (first b ((same_root b j).trans eq.symm)) (first b ((same_root b i).trans eq))

theorem fixed (i : Id b) : rep b (rep b i) = rep b i := (shared b).mpr (same_root b i)

def arity (i : Id b) := p + if rep b i = i then 0 else 4+p
abbrev count := ∑ i, arity b i
abbrev Row := Σ i : Id b, Fin (arity b i)
def address (r : Row b) : Fin (count b) := finSigmaFinEquiv r

theorem injective : Function.Injective (address b) := finSigmaFinEquiv.injective

variable (q : Query p h)

def row (r : Row b) : Linear m :=
  if lt : r.2.val < p then projected (source b r.1) q (Fin.natAdd 4 ⟨r.2.val,lt⟩)
  else
    let j : Lane p := ⟨r.2.val - p,by
      have h := r.2.isLt
      unfold arity at h
      split at h <;> omega⟩
    add (base (source b r.1) j) (scale (-1) (base (source b (rep b r.1)) j))

variable (a g : Memory)
structure Valid : Prop where
  padding : ∀ i, PaddedExtension.Padded (d := 4) (padding := p) (q.finish (clear (source b i) a))
  equal : ∀ i, clear (source b i) a = clear (source b (rep b i)) a

theorem valid (ok : ∀ r, value a g (row (m := m) b q r) = 0) : Valid b q a := by
  constructor
  · intro i
    apply WhirPulled.padding (m := m) _ _ g
    intro j
    have lt : j.val < arity b i := j.isLt.trans_le (Nat.le_add_right _ _)
    have e := ok ⟨i,j.val,lt⟩
    rw [row,dite_eq_left j.isLt] at e
    exact e
  · intro i
    by_cases h : rep b i = i
    · rw [h]
    apply WhirPulled.same (m := m) _ _ g
    intro j
    have lt : p+j.val < arity b i := by
      rw [arity,ite_eq_right h]
      exact Nat.add_lt_add_left j.isLt _
    have e := ok ⟨i,p+j.val,lt⟩
    rw [row,dite_eq_right (show ¬p+j.val < p by omega)] at e
    dsimp only at e
    have same (v : p + j.val - p < 4+p) : (⟨p+j.val-p,v⟩ : Lane p) = j := Fin.ext (by simp)
    simp only [same] at e
    exact e

variable (sh : Shape n) (xs : Fin n → K)
def Opens (bank : Bank sh.extra) (mem : Memory) (tables : Digest → Table sh) :=
  ∀ i, rep bank i = i → clear (source bank i) mem =
    (query sh xs).query.fold (tables (bank.root i))

theorem recovered (bank : Bank sh.extra) (tables : Digest → Table sh)
    (ok : Valid bank (query sh xs) a) (auth : Opens sh xs bank a tables) (i : Id bank) :
    scalar (source bank i) a (query sh xs) = mle sh xs (tables (bank.root i)) := by
  apply WhirPulled.opening
  rw [ok.equal i,auth _ (fixed bank i),same_root]
end
end FormalProof4FHE.HasteBoots.WhirUsedSources
