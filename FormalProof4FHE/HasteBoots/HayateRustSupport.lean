module
public import FormalProof4FHE.HasteBoots.HayateDeferredStages

@[expose] public section
/-!
# Order of the sparse verifier's two nested sums

The running power of the row challenge advances at every occurrence, including
repeated references in different stages. A physical row is read from the one
opening shared by its occurrences. The sum at that address uses the same
challenge exponent as the original claim.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSupport

open HayateGoldSix (K)
open HayateReadRows (Plan)
open HayateDeferredOrder (Stage Stages)
open HayateDeferredSum (localValue group target subgroup)
open HayateDeferredPadding (Sized shorter)
open WhirTableRows (offset)
open WhirBatchFold (bind)
open WhirAuxLinear (combine)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

variable {r m : Nat} {p : Plan r}

section
variable {R : Type} [AddCommMonoid R]

def upto (f : Fin m → R) (n : Nat) :=
  ∑ i : Fin n, if h : i.val < m then f ⟨i.val,h⟩ else 0

theorem start (f : Fin m → R) : upto f 0 = 0 := by simp [upto]

theorem step (f : Fin m → R) (i : Fin m) :
    upto f (i.val+1) = upto f i.val + f i := by
  rw [upto,Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,dite_eq_left i.isLt,Fin.eta]
  rfl

theorem stop (f : Fin m → R) : upto f m = ∑ i, f i := by
  simp [upto]

theorem position (f : Fin m → Nat) (i : Fin m) : upto f i.val = offset f i := by
  apply Finset.sum_congr rfl
  intro j _
  rw [dite_eq_left (j.isLt.trans i.isLt)]
  rfl
end

variable (v : Stages p) (g h : K) (k : Fin v.length)
    (l : Fin (v.heights k)) (d : Nat) (pt : List K) (ys : Fin r → K)

def factor (h : K) (k : Fin v.length) (l : Fin (v.heights k)) :=
  h ^ (upto v.heights k.val + l.val)

def contribution (g h : K) (k : Fin v.length) (l : Fin (v.heights k)) :=
  factor v h k l * localValue v[k.val] v.qmax l g

def subtotal (g h : K) (k : Fin v.length) := ∑ l, contribution v g h k l

theorem initial : (v.request d).target g h = ∑ k, subtotal v g h k := by
  rw [target]
  apply Finset.sum_congr rfl
  intro i _
  rw [← subgroup]
  simp only [subtotal,contribution,factor,position]
  rfl

def opened (h : K) (ys : Fin r → K) (k : Fin v.length) (l : Fin (v.heights k)) :=
  factor v h k l * ys (v[k.val].address l)

def weight (d : Nat) (g : K) (pt : List K) (k : Fin v.length) :=
  bind pt ((v.request d).compressed g) k 0

def product (d : Nat) (g h : K) (pt : List K) (ys : Fin r → K) (k : Fin v.length) :=
  weight v d g pt k * ∑ l, opened v h ys k l

theorem last : (v.request d).terminal g h pt ys = ∑ k, product v d g h pt ys k := by
  unfold HayateBatchFold.Requests.terminal
  apply Finset.sum_congr rfl
  intro i _
  erw [product,weight,mul_comm]
  congr 1
  change (∑ j : Fin v.total, if (v.request d).stage j = i then
    h^j.val * ys ((v.request d).addr j) else 0) = _
  erw [HayateDeferredSum.nested v.heights]
  erw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    change (if (v.request d).stage (v.slot i j) = i then
      h^(v.slot i j).val * ys ((v.request d).addr (v.slot i j)) else 0) = _
    erw [(v.address d i j).1,ite_eq_left rfl,(v.address d i j).2,v.offset,
      opened,factor,position]
  · intro a _ ne
    apply Finset.sum_eq_zero
    intro j _
    change (if (v.request d).stage (v.slot a j) = i then _ else _) = _
    erw [(v.address d a j).1,ite_eq_right ne]
  · exact fun absent => False.elim (absent (Finset.mem_univ _))
end
end FormalProof4FHE.HasteBoots.HayateRustSupport
