module
public import FormalProof4FHE.HasteBoots.HayateGuide
public import FormalProof4FHE.HasteBoots.HayateGkr

@[expose] public section
/-!
# The three phases of a product-tree layer

Batching needs the claims already passed down from the parent.
At cubic step i only the coefficients through i are visible. Only
the final interpolation challenge sees the pair of child claims.
-/
namespace FormalProof4FHE.HasteBoots.HayateCubicPrefix

open HayateGuide (Guide mapped)
open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateCubic (Pool Point Bank Msgs draw)
open HayateProductLayer (Level Pairs Claims Proof parent read bank)
open HayateScript (Script)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 550000

variable {I : Type} {k j : ℕ}

theorem cubic (p : Pool I) (k : ℕ) (u w : Msgs k) (a : I → Bank j)
    (xs : List Tape) (agree : ∀ i : Fin k, i.val ≤ xs.length → u i = w i) :
    (draw p k u a).current xs = (draw p k w a).current xs := by
  induction k generalizing xs a with
  | zero => rfl
  | succ n ih =>
    have e := agree 0 (Nat.zero_le _)
    cases xs with
    | nil =>
      simp only [draw,Pool.ask,Script.small,Script.narrow,Script.map,Script.bind,
        List.replicate_succ,Script.current,e]
    | cons x xs =>
      simp only [draw,Pool.ask,Script.small,Script.narrow,Script.map,Script.bind,
        List.replicate_succ,Script.current,mapped]
      exact ih _ _ _ xs (fun i hi => agree i.succ (Nat.succ_le_succ hi))

abbrev Input (I : Type) (j k : ℕ) := Pool I × (I → Bank j) × Msgs k

def suffix : Guide (fun z : Input I j k => draw z.1 k z.2.2 z.2.1) where
  Data := Input I j k
  view z xs := (z.1,z.2.1,fun i => if i.val ≤ xs.length then z.2.2 i else 0)
  determined := by
    rintro ⟨p,a,u⟩ ⟨q,b,w⟩ xs _ eq
    obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
    obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
    apply congrArg HayateChecks.Test.bad
    apply cubic
    intro i h
    have e := congrFun eq i
    simpa only [h,↓reduceIte] using e

structure Start (I : Type) (j k : ℕ) where
  pool : Pool I
  rows : I → Level (j+1)
  point : Point k
  cur : Claims (j+1)

variable (jobs : j ≤ 2^53)

def alpha (z : Start I j k) :=
  z.pool.ask (fun i => WhirAuxLinear.trap (read (parent (z.rows i)) z.point - z.cur))
    (fun _ _ => (WhirAuxLinear.count _).trans jobs)

abbrev Layer (I : Type) (j k : ℕ) := Start I j k × Proof (j+1) k

def layer : Guide (fun z : Layer I j k =>
    z.2.play z.1.pool z.1.point z.1.cur z.1.rows jobs) := by
  let u := (Guide.whole (alpha (I := I) (k := k) jobs)).pull (fun z : Layer I j k => z.1)
  let v := (suffix (I := I) (j := j+1) (k := k)).pull (fun z : Layer I j k × K =>
    (z.1.1.pool,fun i => bank z.1.1.point z.2 (z.1.1.rows i),z.1.2.msg))
  refine u.bind _ ?_
  refine v.bind _ ?_
  exact Guide.whole _

end
end FormalProof4FHE.HasteBoots.HayateCubicPrefix
