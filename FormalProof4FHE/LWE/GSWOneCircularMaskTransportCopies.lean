import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFloodFamily

/-! # Simultaneous body copies with shared sources and public affine corrections -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport
open Restriction Prediction GSWSelfKey GSWSampling Tangent Extrapolate

/-- Every target may read any source, including one used by other targets.
The affine correction and source choice may depend on all source masks. -/
structure Copies (q d m : ℕ) [NeZero q] where
  sources : Finset (Fin m)
  route : (Fin d → sources → ZMod q) → Fin m → Option (Fin d × sources)
  affine : (Fin d → sources → ZMod q) → BatchTranscript (ZMod q) d m

namespace Copies
variable {q d m : ℕ} [NeZero q] (C : Copies q d m)
local notation "X₀" => BatchTranscript (ZMod q) d m
local notation "A₀" => Masks q d m
local notation "V" => (Fin m → ZMod q)

def read (A : A₀) (i : Fin d) (u : C.sources) := A i u

def update : Update q d m where
  source := C.sources
  shift X :=
    let b := C.read X.1
    (fun i j ↦ if j ∈ C.sources then 0 else (C.affine b).1 i j +
      ((C.route b j).elim 0 fun t ↦ if i = t.1 then X.2 t.2 else 0),
     fun j ↦ if j ∈ C.sources then 0 else (C.affine b).2 j)
  reads X Y h := by
    have he : C.read X.1 = C.read Y.1 := funext fun i ↦ funext fun u ↦ (h u u.property).1 i
    dsimp only
    rw [he]
    refine Prod.ext ?_ rfl
    ext i j
    dsimp only
    cases C.route (C.read Y.1) j with
    | none => rfl
    | some t => simp only [Option.elim_some, (h t.2 t.2.property).2]
  keeps X j hj := by simp [hj]

def term (a : Bits d) (y : V) (A : A₀) (j : Fin m) : ZMod q :=
  (C.route (C.read A) j).elim 0 fun t ↦ binaryEmbed a t.1 * y t.2

theorem signal (a : Bits d) (f : V) (A : A₀) (j : Fin m) :
    C.update.signal a f A j = if j ∈ C.sources then 0 else
      vecMul (binaryEmbed a) (C.affine (C.read A)).1 j +
      C.term a (vecMul (binaryEmbed a) A + f) A j - (C.affine (C.read A)).2 j := by
  by_cases hj : j ∈ C.sources
  · simp [Update.signal, update, hj, vecMul, dotProduct]
  simp only [Update.signal, update, Update.sample, Pi.sub_apply, hj, ↓reduceIte, term,
    vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
  cases C.route (C.read A) j with
  | none => simp
  | some t => simp [mul_ite]

theorem offset (a : Bits d) (f : V) (A : A₀) (j : Fin m) :
    C.update.offset a f A j = f j + if j ∈ C.sources then 0 else C.term a f A j := by
  simp only [Update.offset, Pi.sub_apply, Pi.add_apply, signal, add_zero]
  by_cases hj : j ∈ C.sources
  · simp [hj]
  simp only [hj, ↓reduceIte, term]
  cases C.route (C.read A) j <;> simp [mul_add]; abel

theorem small (E : ℕ) : C.update.Small E (E + E) := by
  intro a f hf A j
  rw [offset]
  refine (TFHE.NoiseBounds.centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (hf j) ?_)
  have hz : (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ E := by
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le E)
  split
  · exact hz
  unfold term
  cases C.route (C.read A) j with
  | none => exact hz
  | some t => cases hi : a t.1 <;> simp [binaryEmbed, hi, hf, hz]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Tangent.Clique

theorem circular_iff {r N : ℕ → ℕ} [∀ k, NeZero (N k)]
    (D : ∀ k, ViewObserver k)
    (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
    (F : ∀ k, Fin (N k) → Outside (native k) (publicSamples k) (r k) (dimension k) →
      Copies (modulus k) (r k) (count k))
    (i : ∀ k, Outside (native k) (publicSamples k) (r k) (dimension k) → Bits (r k) → Fin (N k))
    (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal
      (Flood.cost D E (fun k j z ↦ (F k j z).update) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |Direct.curve (native k) (publicSamples k)
      (fresh k) (D k) ∅ - Flood.model D E (fun k j z ↦ (F k j z).update) i k|) := by
  apply Flood.circular_iff D E _ i P hp hc (fun k ↦ narrowPrecision k + narrowPrecision k) 1
  · intro k
    rw [Polynomial.eval_one, add_mul, one_mul]
    omega
  · exact fun k j z ↦ (F k j z).small _

end Copies
end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport
