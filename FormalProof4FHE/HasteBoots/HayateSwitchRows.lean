module
public import FormalProof4FHE.HasteBoots.HayateDesignSetup

@[expose] public section
/-! Interleaving Boolean rows with the low bit folded first. Column maps and MLE observations act separately on each row. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J R : Type} [Field E] {m d t : ℕ}

abbrev Bits (d : ℕ) := Fin d → Bool
abbrev Table (J : Type) (d : ℕ) (E : Type) := J → Bits d → E

def bundle (C : I → (J → E) →ₗ[E] E) (i : I) :
    (J → R → E) →ₗ[E] (R → E) where
  toFun v r := C i fun j => v j r
  map_add' a b := by funext r; exact map_add (C i) (fun j => a j r) (fun j => b j r)
  map_smul' x a := by funext r; exact map_smul (C i) x (fun j => a j r)

def takeBit (b : Bool) (a : Table J (d+1) E) : Table J d E :=
  fun j r => a j (Fin.cons b r)

def slope (a : Table J (d+1) E) := takeBit true a - takeBit false a

def fold (a : Table J (d+1) E) (z : E) : Table J d E :=
  line (takeBit false a) (slope a) z

def joinRows (a b : Table J d E) : Table J (d+1) E :=
  fun j r => if r 0 then a j (Fin.tail r) + b j (Fin.tail r) else a j (Fin.tail r)

theorem join_left (a b : Table J d E) : takeBit false (joinRows a b) = a := by
  funext j r
  simp [takeBit,joinRows]

theorem join_slope (a b : Table J d E) : slope (joinRows a b) = b := by
  funext j r
  simp [slope,takeBit,joinRows]

theorem unjoin (a : Table J (d+1) E) :
    joinRows (takeBit false a) (slope a) = a := by
  funext j r
  have hx : Fin.cons (r 0) (Fin.tail r) = r := Fin.cons_self_tail r
  cases h : r 0 <;> rw [h] at hx <;> simp [joinRows,slope,takeBit,h,hx]

theorem join_eq {a b : Table J d E} {y : Table J (d+1) E} (j : J)
    (ha : a j = takeBit false y j) (hb : b j = slope y j) : joinRows a b j = y j := by
  calc
    _ = joinRows (takeBit false y) (slope y) j := by funext r; simp only [joinRows,ha,hb]
    _ = y j := congrFun (unjoin y) j

theorem bundle_join (C : I → (J → E) →ₗ[E] E) (a b : Table J d E) (i : I) :
    bundle C i (joinRows a b) = joinRows (fun i => bundle C i a) (fun i => bundle C i b) i := by
  funext r
  simp only [bundle, LinearMap.coe_mk, AddHom.coe_mk, joinRows]
  split
  · exact map_add (C i) (fun j => a j (Fin.tail r)) (fun j => b j (Fin.tail r))
  · rfl

theorem bundle_fold (C : I → (J → E) →ₗ[E] E) (a : Table J (d+1) E) (i : I) (x : E) :
    bundle C i (fold a x) = fold (fun i => bundle C i a) x i := by
  funext r
  let l := fun j => a j (Fin.cons false r)
  let h := fun j => a j (Fin.cons true r)
  change C i (l + x • (h-l)) = C i l + x * (C i h - C i l)
  simp

variable [Fintype J]

abbrev Tape (m t : ℕ) (E : Type) := Fin t → Fin m → E

def point (e : J → Bits m) (z : Fin m → E) : (J → E) →ₗ[E] E :=
  ∑ j, MvPolynomial.eval z (HayateAffineFold.basis (e j)) • LinearMap.proj j

def read (e : J → Bits m) (z : Tape m t E) : (J → R → E) →ₗ[E] (Fin t → R → E) :=
  LinearMap.pi fun i => bundle (fun i => point e (z i)) i

theorem read_eq (e : J → Bits m) (z : Tape m t E) :
    read (R := R) e z = LinearMap.pi fun i => observe e (z i) := by
  ext a i r
  simp [read,bundle,point,observe,LinearMap.sum_apply,Finset.sum_apply]

theorem read_join (e : J → Bits m) (z : Tape m t E) (a b : Table J d E) :
    read e z (joinRows a b) = joinRows (read e z a) (read e z b) := by
  funext i
  exact bundle_join (fun i => point e (z i)) a b i

theorem read_fold (e : J → Bits m) (z : Tape m t E) (a : Table J (d+1) E) (x : E) :
    read e z (fold a x) = fold (read e z a) x := by
  funext i
  exact bundle_fold (fun i => point e (z i)) a i x

theorem separates_read [Fintype E] (e : J → Bits m) (inj : Function.Injective e) :
    separates univ (read (R := R) (E := E) (t := t) e)
      ((m * Fintype.card E ^ m / Fintype.card E)^t) := by
  rw [show read (R := R) (E := E) (t := t) e = fun z => LinearMap.pi fun i =>
    observe e (z i) from funext (read_eq e)]
  exact batch _ _ (kernel (F := E) (R := R) e inj) t


end
end FormalProof4FHE.HasteBoots.HayateSwitch
