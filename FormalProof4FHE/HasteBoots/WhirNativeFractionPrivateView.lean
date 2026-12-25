module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureReserve
public import FormalProof4FHE.HasteBoots.CoefficientTraceWork

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateView
open OracleSpec OracleComp MeasureTheory
open CanonicalCoefficientVector (program cons value)
open CanonicalByteSampler (byteCount)
open CanonicalByteMask (Bytes)
open scoped Classical
noncomputable section

variable {p a b : ℕ} (fuel : ℕ)

/-- The actual chunks and the optional *entire* accepted vector.
The prefix of accepted values is discarded on suspension. -/
structure Trace (p : ℕ) where
  values : Option (List (ZMod p))
  chunks : List (Bytes (byteCount p))

def view (r : CanonicalCoefficientVector.Result p a) : Trace p :=
  ⟨r.values.map List.ofFn,r.chunks⟩

def cat (x y : Trace p) : Trace p :=
  match x.values with
  | none => x
  | some v => ⟨y.values.map (v ++ ·),x.chunks ++ y.chunks⟩

def push (raw : Bytes (byteCount p)) (xs : List (Bytes (byteCount p))) (x : Trace p) : Trace p :=
  ⟨x.values.map (value p raw :: ·),xs ++ x.chunks⟩

theorem pushCat (raw : Bytes (byteCount p)) (xs : List (Bytes (byteCount p))) (x y : Trace p) :
    cat (push raw xs x) y = push raw xs (cat x y) := by
  rcases x with ⟨(_|v),l⟩ <;> rcases y with ⟨(_|u),r⟩ <;> simp [cat,push]

theorem pushView (raw : Bytes (byteCount p)) (xs : List (Bytes (byteCount p)))
    (x : CanonicalCoefficientVector.Result p a) :
    view (cons raw xs x) = push raw xs (view x) := by
  rcases x with ⟨(_|v),l,r⟩ <;> simp [view,cons,push,List.ofFn_succ]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPrivateView
