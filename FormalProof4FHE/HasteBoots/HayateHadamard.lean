module
public import FormalProof4FHE.HasteBoots.HayateMatrix

@[expose] public section
/-!
# Shared-key Hadamard and switching product checks

The shape has one positive two-factor term per key component and
one negative output term. A single key table is shared by all gates.
Folding the committed factors by powers of a base-field challenge
commutes with the returned matrix query. Thus one can authenticate
the original, unfolded factors in the later BatchFold stage.
-/
namespace FormalProof4FHE.HasteBoots.HayateHadamard

open HayateAtomic (F V)
open HayatePacked (Rows Shape nodes)
open HayateMatrix (Source Table Point)
open HayateBundles (Tuple)
open HayateCubic (Pool)
open HayateShared (Family folded_product)
open HayateCoins (Vector)
open HayateScript HayateChecks
open WhirAuxLinear (combine)
open MatrixFold (Cube)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

abbrev Term (t : ℕ) := Option (Fin t)
abbrev Factor (t : ℕ) := Term t ⊕ Fin t
abbrev Input (t g : ℕ) := (Term t × Fin (g+1)) ⊕ Fin t
abbrev Cell (n : ℕ) := Cube (n+1) × Fin 8

variable {g r d n t : ℕ}

def arity : Term t → ℕ
  | none => 1
  | some _ => 2

def indices : (i : Term t) → Fin (arity i) → Factor t
  | none, _ => .inl none
  | some i, j => if j.val = 0 then .inl (some i) else .inr i

def shape (t : ℕ) : Shape (Factor t) (Term t) :=
  ⟨arity,fun i => i.elim (-1) (fun _ => 1),indices,2,by decide,
    fun i => by cases i <;> simp [arity],by decide⟩

theorem expression (a : Factor t → F) :
    PackedSumcheckRound.expression (shape t).arity (shape t).coefficient (shape t).indices a =
      (∑ i, a (.inl (some i)) * a (.inr i)) - a (.inl none) := by
  have one : (∏ j : Fin (arity (t := t) none), a (indices none j)) = a (.inl none) := by
    change (∏ _j : Fin 1, a (.inl none)) = _
    simp
  have two (i : Fin t) : (∏ j : Fin (arity (some i)), a (indices (some i) j)) =
      a (.inl (some i)) * a (.inr i) := by
    change (∏ j : Fin 2, a (indices (some i) j)) = _
    rw [Fin.prod_univ_two]
    rfl
  simp only [PackedSumcheckRound.expression,Fintype.sum_option,shape,
    Option.elim_none,Option.elim_some]
  simp [sub_eq_add_neg,add_comm]
  exact congrArg₂ (·+·) (congrArg Neg.neg one) (Finset.sum_congr rfl fun i _ => two i)

/-- Key slots bypass the power fold. The last gate-dependent slot is the output. -/
def mix {A : Type} [AddCommMonoid A] [Module F A] (a : Input t g → A) (x : F) :
    Factor t → A :=
  Sum.elim (fun j => ∑ i : Fin (g+1), x^i.val • a (.inl (j,i))) (fun l => a (.inr l))

theorem commute (q : Point n) (a : Input t g → Table n) (x : F) (f : Factor t) :
    mix (fun j => q.fold (a j)) x f = q.fold (mix a x f) := by
  cases f with
  | inr _ => rfl
  | inl l =>
    exact (HayateMatrix.combinations q (fun i : Fin (g+1) => x^i.val)
      (fun i => a (.inl (l,i)))).symm

structure Data (r d n t g : ℕ) where
  tables : Input t g → Source r d (n+1)
  bound : g+1 ≤ 1024

namespace Data
variable (a : Data r d n t g) (u : Tuple r)

def original : Input t g → Table (n+1) := fun j => (a.tables j).table (HayateBase.rows d u)

def layer (x : F) : Rows (Factor t) (n+1) := mix (a.original u) x

def residual (z : Cell n) (i : Fin (g+1)) :=
  (∑ j : Fin t, a.original u (.inl (some j,i)) z.1 z.2 * a.original u (.inr j) z.1 z.2) -
    a.original u (.inl (none,i)) z.1 z.2

def family : Family (Tuple r) (Cell n) g := ⟨a.bound,a.residual⟩

theorem folded (x : F) (cell : Cube (n+1)) (l : Fin 8) :
    PackedSumcheckRound.expression (shape t).arity (shape t).coefficient (shape t).indices
      (fun f => a.layer u x f cell l) = combine (a.residual u (cell,l)) x := by
  rw [expression]
  have h := folded_product x (fun j => a.original u (.inr j) cell l)
    (fun j i => a.original u (.inl (some j,i)) cell l)
    (fun i => a.original u (.inl (none,i)) cell l)
  refine Eq.trans ?_ h.symm
  simp only [layer,mix,Sum.elim_inl,Sum.elim_inr,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,combine]

def valid := ∀ (i : Fin (g+1)) (cell : Cube (n+1)) (l : Fin 8),
  ∑ j : Fin t, a.original u (.inl (some j,i)) cell l * a.original u (.inr j) cell l =
    a.original u (.inl (none,i)) cell l

theorem valid_iff : a.family.valid u ↔ a.valid u := by
  constructor
  · exact fun h i cell l => sub_eq_zero.mp (h (cell,l) i)
  · exact fun h z i => sub_eq_zero.mpr (h i z.1 z.2)

theorem equations {v : Vector 6}
    (all : ∀ c, HayateZero.holds (shape t) (a.layer u (v c))) :
    a.family.equations u v := by
  intro z c
  exact (a.folded u (v c) z.1 z.2).symm.trans (all c z.1 z.2)

theorem recover (p : Pool (Tuple r)) {log : Log} {v : Vector 6} (safe : Safe log)
    (run : Runs log (Family.play p a.family) v) (mem : u ∈ p.list)
    (all : ∀ c, HayateZero.holds (shape t) (a.layer u (v c))) :
    a.valid u :=
  (a.valid_iff u).mp (a.family.recover p safe run mem (a.equations u all))

end Data
end
end FormalProof4FHE.HasteBoots.HayateHadamard
