module
public import FormalProof4FHE.HasteBoots.HayateMainMap

@[expose] public section
/-!
# Public coefficients for the two accumulator layouts

In Protocol 16 the input accumulators have physical addresses.
In Protocol 17 the input to step j uses the public initial
polynomial and only the increments at smaller indices. The final
sum also includes the stored tail, whose contribution is checked
in HayateMainMap.padding.
-/
namespace FormalProof4FHE.HasteBoots.HayateRotationMap

open HayateLocations (Version count chunk)
open HayateRouting (native)
open HayateAffine (Public variableAt literal transform eval agrees)
open HayateMainMap (Term Common PaddedTail rows delta value)
open HayateTransform (ntt shift Index Pair)
open HayateGate (Round Padded slot start plan)
open HayateRotation (path)
open HayateBundles (Tuple)
open HayateRegistry (Registry)
open HayateHadamard (Data)
open HayateNative (Product FusedGate)
open HayateMatrix (Source)
open Protocol13NoPowSecurity (GoldPbsInstance)
open Protocol17PrefixAndVfheSecurity (virtualPrefixAcc)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {k : ℕ} (gate : Fin k) (st : GoldPbsInstance)

def stored (j : Round) (b : Bool) (i : Index) : Term .fused k :=
  variableAt (HayateLocations.accumulator gate b (chunk j)) (HayateLocations.inner (slot j) i)

def states (u : Tuple (count .fused k)) (j : Round) : Pair :=
  fun b i => eval 18 u (stored gate j b i)

def prefixAt (j : Round) (b : Bool) (i : Index) : Term .prefixed k :=
  literal (start st b i) +
    ∑ l : Padded, if l.val < j.val then value .prefixed gate l b i else 0

theorem prefixValue (u : Tuple (count .prefixed k)) (j : Round) (b : Bool) (i : Index) :
    eval 18 u (prefixAt gate st j b i) =
      path st (rows .prefixed gate u) j.castSucc b i := by
  rw [prefixAt,map_add,HayateAffine.const,map_sum,path,virtualPrefixAcc,Pi.add_apply,
    Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro l _
  change eval 18 u (if l.val < j.val then value .prefixed gate l b i else 0) =
    (if l.val < j.val then (rows .prefixed gate u).products l else 0) b i
  by_cases lt : l.val < j.val
  · rw [ite_eq_left lt,ite_eq_left lt]
    rfl
  rw [ite_eq_right lt,ite_eq_right lt,map_zero]
  rfl

theorem productValue (u : Tuple (count .prefixed k)) (j : Padded) (b : Bool) (i : Index) :
    eval 18 u (value .prefixed gate j b i) = (rows .prefixed gate u).products j b i := rfl

theorem endpoint (u : Tuple (count .prefixed k)) (b : Bool) (i : Index) :
    eval 18 u (∑ j, value .prefixed gate j b i) =
      (∑ j, (rows .prefixed gate u).products j) b i := by
  rw [map_sum,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => productValue gate u j b i

theorem prefixNTT (u : Tuple (count .prefixed k)) (j : Round) (b : Bool) (i : Index) :
    eval 18 u (transform (prefixAt gate st j b) i) =
      ntt (path st (rows .prefixed gate u) j.castSucc b) i := by
  rw [HayateAffine.eval_transform]
  exact congrArg (fun a => ntt a i) (funext (prefixValue gate st u j b))

theorem deltaNTT (u : Tuple (count .prefixed k)) (j : Round) (b : Bool) (i : Index) :
    eval 18 u (transform (delta .prefixed gate j b) i) =
      ntt (HayateTransform.diff ((rows .prefixed gate u).digits j) b) i := by
  rw [HayateAffine.eval_transform]
  exact congrArg (fun a => ntt a i) (funext (HayateMainMap.joined .prefixed gate u j b))

variable {gate : Fin (k+1)} {g e t : ℕ} {st : GoldPbsInstance} {acc : Pair}
abbrev FusedRows (k : ℕ) := count .fused (k+1)
abbrev PrefixRows (k : ℕ) := count .prefixed (k+1)

structure Fused (pub : Public (FusedRows k)) (m : Data (FusedRows k) 18 17 16 k)
    (s : Registry (FusedRows k) 18 g 17 (20+e)) (f : FusedGate (FusedRows k))
    (gate : Fin (k+1)) (st : GoldPbsInstance) (acc : Pair) : Prop where
  common : Common (v := .fused) pub m s gate st
  first : ∀ b i, HayateAffine.zero pub (f.residual 0) (stored gate 0 b i) (literal (start st b i))
  last : ∀ b i, HayateAffine.zero pub (f.residual 1) (stored gate (Fin.last 727) b i +
    value .fused gate (slot (Fin.last 727)) b i) (literal (acc b i))
  advance : ∀ (j : Fin 727) b i, HayateAffine.zero pub (f.residual 2) (stored gate j.succ b i)
    (stored gate j.castSucc b i + value .fused gate (slot j.castSucc) b i)
  monomial : ∀ j b i, HayateAffine.product pub f.mono (transform (stored gate j b) i)
    (literal (shift (plan st j) i))
    (transform (stored gate j b) i + transform (delta .fused gate j b) i)

theorem fused {pub : Public (FusedRows k)} {m : Data (FusedRows k) 18 17 16 k}
    {s : Registry (FusedRows k) 18 g 17 (20+e)} {f : FusedGate (FusedRows k)}
    (h : Fused pub m s f gate st acc)
    (addr : s.layout = HayateStack.roundOuter e) (size : k+1 ≤ 2^e)
    {u : Tuple (FusedRows k)} (base : native 18 u) (key : agrees 18 u pub) :
    HayateRotation.FusedMap m s.data f u gate st acc := by
  refine ⟨rows .fused gate u,states gate u,HayateMainMap.main h.common addr size base key,?_,?_⟩
  · constructor
    · intro b i
      have row := (h.first b i).atRow key
      rw [HayateAffine.const] at row
      exact row
    · intro b i
      have row := (h.last b i).atRow key
      rw [map_add,HayateAffine.const] at row
      exact row
    intro j b i
    have row := (h.advance j b i).atRow key
    rw [map_add] at row
    exact row
  intro j b i
  have row := (h.monomial j b i).atRow key
  simp only [map_add,HayateAffine.eval_transform,HayateAffine.const,HayateMainMap.joined] at row
  exact row

structure Prefix (pub : Public (PrefixRows k)) (m : Data (PrefixRows k) 18 17 16 k)
    (s : Registry (PrefixRows k) 18 g 17 (20+e)) (mono : Product (PrefixRows k) 18 t)
    (fin : Source (PrefixRows k) 18 8) (gate : Fin (k+1)) (st : GoldPbsInstance)
    (acc : Pair) : Prop where
  common : Common (v := .prefixed) pub m s gate st
  tail : PaddedTail (v := .prefixed) pub m gate
  finalSum : ∀ b i, HayateAffine.zero pub fin
    (∑ j, value .prefixed gate j b i) (literal ((acc-start st) b i))
  monomial : ∀ j b i, HayateAffine.product pub mono (transform (prefixAt gate st j b) i)
    (literal (shift (plan st j) i - 1)) (transform (delta .prefixed gate j b) i)

theorem prefixed {pub : Public (PrefixRows k)} {m : Data (PrefixRows k) 18 17 16 k}
    {s : Registry (PrefixRows k) 18 g 17 (20+e)} {mono : Product (PrefixRows k) 18 t}
    {fin : Source (PrefixRows k) 18 8} (h : Prefix pub m s mono fin gate st acc)
    (addr : s.layout = HayateStack.roundOuter e) (size : k+1 ≤ 2^e)
    {u : Tuple (PrefixRows k)} (base : native 18 u) (key : agrees 18 u pub) :
    HayateRotation.PrefixMap m s.data mono fin u gate st acc := by
  refine ⟨rows .prefixed gate u,HayateMainMap.main h.common addr size base key,
    HayateMainMap.padding h.tail key,?_,?_⟩
  · intro b i
    have row := (h.finalSum b i).atRow key
    rw [endpoint,HayateAffine.const] at row
    exact row
  intro j b i
  have row := (h.monomial j b i).atRow key
  rw [prefixNTT,HayateAffine.const,deltaNTT] at row
  exact row

end
end FormalProof4FHE.HasteBoots.HayateRotationMap
