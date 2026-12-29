module
public import FormalProof4FHE.HasteBoots.HayatePackedRotation
public import FormalProof4FHE.HasteBoots.HayateCircuit

@[expose] public section
/-!
# Protocol 17 prefix, monomial product and final sum

The left factor at round j uses exactly the products strictly
before j. The right factor is the public shift minus one on the
active rows and zero on the tail. The third factor is the NTT
of the reconstructed digit polynomial. The gate axis is last.
-/
namespace FormalProof4FHE.HasteBoots.HayatePrefixProduct

open HayateAffine (literal transform)
open HayatePackedSource (Cells replace compile)
open HayatePackedOrder (small stack gates halves)
open HayatePackedBlindKey (Key pub)
open HayatePackedColumns (joined free_value free_join)
open HayateLocations (count)
open HayateGate (Padded Round slot start plan)
open HayateTransform (Index Pair shift)
open HayateMainMap (Term value delta)
open HayateRotationMap (prefixAt)
open HayateRegistry (Registry)
open HayateNative (Product)
open HayateMatrix (Source)
open HayateCircuit (Claim)
open Protocol13NoPowSecurity (GoldPbsInstance)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

variable {k e : ℕ} (g : Fin k) (st : GoldPbsInstance) (acc : Pair)

def prior (j : Padded) (b : Bool) (i : Index) : Term .prefixed k :=
  literal (start st b i) + ∑ l : Padded,
    if l.val < j.val then value .prefixed g l b i else 0

theorem active (j : Round) (b : Bool) :
    prior g st (slot j) b = prefixAt g st j b := rfl

@[simp] theorem free (bk : Key) (j : Padded) (b : Bool) (i : Index) :
    replace (pub .prefixed k bk) (prior g st j b i) = prior g st j b i := by
  simp only [prior,map_add,map_sum,HayatePackedSource.const]
  apply congrArg
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp only [free_value,map_zero]

def finish : Source (count .prefixed k) 18 8 :=
  compile (halves fun b i => (∑ j, value .prefixed g j b i) - literal ((acc-start st) b i))

theorem final_sum (bk : Key) (b : Bool) (i : Index) :
    HayateAffine.zero (pub .prefixed k bk) (finish g st acc)
      (∑ j, value .prefixed g j b i) (literal ((acc-start st) b i)) := by
  apply HayatePackedSource.residual _ _ (small (b,i))
  simp only [HayatePackedOrder.half,map_sub,map_sum,free_value,HayatePackedSource.const]

variable (c : Claim k)

def left (e : ℕ) : Cells (count .prefixed k) 18 (17+e+1) :=
  gates e fun g b j => transform (prior g (c.statement.gate g) j b)

def right (e : ℕ) : Cells (count .prefixed k) 18 (17+e+1) :=
  gates e fun g _ j i => if h : j.val < 728 then
    literal (shift (plan (c.statement.gate g) ⟨j.val,h⟩) i - 1) else 0

def target (k e : ℕ) : Cells (count .prefixed k) 18 (17+e+1) :=
  gates e fun g b j => transform (joined .prefixed g j b)

def tables (e : ℕ) := HayatePackedFactors.product (n := 17+e) (left c e) (right c e) (target k e)

theorem cell (size : k ≤ 2^e) (a : Product (count .prefixed k) 18 (17+e))
    (eq : a.tables = tables c e) (j : Round) (b : Bool) (i : Index) :
    let x := c.statement.gate g
    HayateAffine.product (pub .prefixed k c.statement.key.blind) a
      (transform (prefixAt g x j b) i) (literal (shift (plan x j) i - 1))
      (transform (delta .prefixed g j b) i) := by
  unfold tables at eq
  apply HayatePackedFactors.single _ _ _ _ _ eq (stack e (g.castLE size,b,slot j,i))
  · simp only [left,HayatePackedOrder.gate,HayatePackedSource.ntt,free]
    rw [active]
  · have lt : (slot j).val < 728 := j.isLt
    simp only [right,HayatePackedOrder.gate,lt,↓reduceDIte,HayatePackedSource.const]
    rfl
  simp only [target,HayatePackedOrder.gate,HayatePackedSource.ntt,free_join]
  rw [HayatePackedColumns.join]

theorem layout {d : ℕ} (c : Claim (k+1)) (limit : k+1 ≤ 1024) (size : k+1 ≤ 2^e)
    (g : Fin (k+1)) (s : Registry (count .prefixed (k+1)) 18 d 17 (20+e))
    (digits : HayateMapping.Main .prefixed g s)
    (a : Product (count .prefixed (k+1)) 18 (17+e)) (eq : a.tables = tables c e) :
    HayateRotationMap.Prefix (pub .prefixed (k+1) c.statement.key.blind)
      (HayatePackedRotation.product .prefixed limit) s a
      (finish g (c.statement.gate g) (c.handoff g)) g (c.statement.gate g) (c.handoff g) :=
  by
    constructor
    · exact HayatePackedRotation.common .prefixed limit g (c.statement.gate g) s digits
    · exact HayatePackedRotation.padding .prefixed limit c.statement.key.blind g
    · exact final_sum g (c.statement.gate g) (c.handoff g) c.statement.key.blind
    exact cell g c size a eq

end
end FormalProof4FHE.HasteBoots.HayatePrefixProduct
