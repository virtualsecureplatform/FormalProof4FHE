module
public import FormalProof4FHE.HasteBoots.HayateBase

@[expose] public section
/-!
# Authenticating a packed terminal through the sparse opening

Represent an affine source by its public offset and its response to
each physical coefficient. This includes ordinary rows, NTT images,
and public linear combinations. A terminal certificate equates the
query's action on each basis vector with a combination of requested
weights, and applies that same combination to the submitted values.
The certificate depends on no hidden coefficient.
-/
namespace FormalProof4FHE.HasteBoots.HayateMatrix

open HayateGoldSix (K)
open HayateAtomic (F V)
open HayateBase (up)
open HayateBundles (Tuple Code)
open HayateSparse (Trace)
open HayateBatchFold (Requests)
open WhirBatchFold (Bank)
open PackedSumcheckSubclaim (Query)
open MatrixFold (Cube)
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

abbrev Table (n : ℕ) := Cube n → V
abbrev Point (n : ℕ) := Query F 8 n

variable {s m r d q w n t : ℕ}

def linear (x : Point n) : Table n →ₗ[F] V where
  toFun := x.fold
  map_add' := by
    intro a b
    simp only [Query.fold_eq_list,MatrixFold.foldAll_eq_weightedEvaluation,
      MatrixFold.weightedEvaluation,Pi.add_apply,Matrix.mulVec_add,sum_add_distrib]
  map_smul' := by
    intro c a
    simp only [RingHom.id_apply,Query.fold_eq_list,MatrixFold.foldAll_eq_weightedEvaluation,
      MatrixFold.weightedEvaluation,Pi.smul_apply,Matrix.mulVec_smul,smul_sum]

theorem combinations {J : Type} [Fintype J] (x : Point n) (z : J → F) (a : J → Table n) :
    x.fold (∑ i, z i • a i) = ∑ i, z i • x.fold (a i) := by
  change linear x _ = ∑ i, z i • linear x (a i)
  rw [map_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

abbrev Coeff (r d : ℕ) := Fin r → Fin (2^d) → K

def applyTo (d : ℕ) (a : Bank K r) (z : Coeff r d) :=
  ∑ i, ∑ l, a i l.val * z i l

structure Source (r d n : ℕ) where
  offset : Table n
  column : Fin r → Fin (2^d) → Table n

namespace Source
variable (f : Source r d n)

def table (a : Bank F r) : Table n :=
  f.offset + ∑ i, ∑ l : Fin (2^d), a i l.val • f.column i l

def weights (x : Point n) (lane : Fin 8) : Coeff r d :=
  fun i l => up (x.fold (f.column i l) lane)

theorem eval (x : Point n) (lane : Fin 8) (a : Bank F r) :
    up (x.fold (f.table a) lane) =
      up (x.fold f.offset lane) + applyTo d (fun i l => up (a i l)) (f.weights x lane) := by
  change up (linear x (f.table a) lane) =
    up (linear x f.offset lane) + applyTo d _ _
  simp only [table,map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,map_mul,applyTo,weights]
  rfl

end Source

structure Link (m q w : ℕ) where
  count : ℕ
  slot : Fin count → Fin m
  lane : Fin count → Fin (q*w)
  scale : Fin count → K

namespace Link

variable (h : Link m q w) (req : Requests K s m r q w)

def value := ∑ i, h.scale i * req.claims (h.slot i) (h.lane i)

def term (i : Fin h.count) (d : ℕ) : Coeff r d := fun j l =>
  if req.addr (h.slot i) = j then req.weights (h.lane i) (req.stage (h.slot i)) l.val else 0

def weights (d : ℕ) : Coeff r d := ∑ i, h.scale i • h.term req i d

theorem single (i : Fin h.count) (d : ℕ) (a : Bank K r) :
    applyTo d a (h.term req i d) = req.values a d (h.slot i) (h.lane i) := by
  unfold applyTo
  rw [sum_eq_single (req.addr (h.slot i))]
  · simp only [term,↓reduceIte,Requests.values,WhirSharedSumcheck.dot]
    rw [← Fin.sum_univ_eq_sum_range]
  · intro j _ ne
    simp [term,Ne.symm ne]
  · simp

theorem eval (a : Bank K r) (d : ℕ) (ok : ∀ i j, req.claims i j = req.values a d i j) :
    h.value req = applyTo d a (h.weights req d) := by
  simp only [value,ok,← h.single,weights,applyTo,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  ring

end Link

/-- A decomposition into opened lane claims. It allows arbitrary
    sharing between terms and permits an empty combination. -/
structure Certificate (f : Source r d n) (req : Requests K s m r q w)
    (x : Point n) (v : V) where
  links : Fin 8 → Link m q w
  weights : ∀ l, (links l).weights req d = f.weights x l
  value : ∀ l, up (v l) = up (x.fold f.offset l) + (links l).value req

theorem recover {f : Source r d n} {req : Requests K s m r q w} {x : Point n} {v : V}
    (cert : Certificate f req x v) {code : Code t d} {ys : HayateBundles.Matrix t r}
    (base : HayateBase.overBase code ys) {u : Tuple r} (mem : u ∈ code.list ys)
    (ok : ∀ i j, req.claims i j = req.values (Trace.rows (d := d) u) d i j) :
    v = x.fold (f.table (HayateBase.rows d u)) := by
  funext l
  apply up.injective
  have heq : (fun i j => up (HayateBase.rows d u i j)) = Trace.rows (d := d) u :=
    funext fun _ => funext fun _ => HayateBase.recover base mem _ _
  rw [cert.value,f.eval,heq,(cert.links l).eval req _ d ok,cert.weights]

end
end FormalProof4FHE.HasteBoots.HayateMatrix
