import FormalProof4FHE.LWE.GSWOneCircularNativeLinearHintConversion

/-! # A fresh LWE challenge given linear responses with transposed masks -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLinearHint

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open NativeCoupled (mirror layout unwrap unfoldMask response sample common independent)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open Sketch (accept)
open Extrapolate (score)

/-! ## Only the first coordinate of one ordinary response needs to change -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "L" => (dimension k+1)*count k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "offer" => ViewObserver k

open NativeCoupled (index)
open NativeShift (shifted)
open NativePublic (bump)
open IntervalCover.Circuit.Gates.Decode (unpack)
local notation "Mark" => Fin (publicSamples k)
local notation "pubCol" => publicColumn (native k) (n := N) (p := pub)
local notation "Tests" => NativeCoupled.Test k

def slot (a : Mark) : Fin L := index N M (none,pubCol a)

def raiseAt (a : Mark) (u : Q) (F : Tests) : Tests :=
  fun p ↦ F ((p.1.1,p.1.2 + Pi.single (slot k a) u),p.2)

theorem raise_mask (a : Mark) (v : Long) (u : Q) :
    (unwrap (v + Pi.single (slot k a) u)).1 = (unwrap v).1 := by
  ext i c
  simp [unwrap,Pi.single_apply,slot]

theorem raise_body (a : Mark) (v : Long) (u : Q) :
    (unwrap (v + Pi.single (slot k a) u)).2 = (unwrap v).2 + Pi.single (pubCol a) u := by
  funext c
  simp [unwrap,Pi.single_apply,slot]

theorem raise_test (a : Mark) (d : offer) (u : Q) :
    raiseAt k a u (test k d) = test k (shifted k d (bump (pubCol a) u)) := by
  funext p
  simp only [raiseAt,test,shifted,unpack,GSWMixedStoredView.readView_storeTranscript,
    combine,raise_mask,raise_body]
  simp [bump,add_right_comm]

noncomputable def change (a : Mark) (F : Tests) : ℝ :=
  |common k (offset k) F - 𝔼 u, common k (offset k) (raiseAt k a u F)|

theorem change_bound (hk : 4 ≤ k) (a : Mark) (d : offer) :
    |change k a (test k d) - NativePublic.advantageAt k a d| ≤ rate k + rate k := by
  rw [change,NativePublic.advantageAt,NativePublic.random_score]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add (compare_real k hk d) ?_)
  refine NativeBias.uniform_average _ _ fun u ↦ ?_
  rw [raise_test]
  exact compare_real k hk _

end

/-! ## Refreshing a single mask and error in a paired batch -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "Batch" => BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)
local notation "noise" => ProbComp.sampleIID ((dimension k+1)*count k) (medium k)

open NativeCoupled (index)
open BoundedMoment
local notation "Mark" => Fin (publicSamples k)
local notation "pubCol" => publicColumn (native k) (n := N) (p := pub)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Pair" =>
  BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k) ×
    BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)

def column (a : Mark) (A : Mask) (v : V) : Mask :=
  Matrix.of fun i ↦ Function.update (A i) (pubCol a) (v i)

def swap (a : Mark) (p : Mask × (V)) : Mask × (V) :=
  (column k a p.1 p.2,fun i ↦ p.1 i (pubCol a))

theorem swap_twice (a : Mark) : Function.Involutive (swap k a) := by
  intro p
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun i ↦ ?_)
  · change Function.update (Function.update (p.1 i) (pubCol a) (p.2 i))
      (pubCol a) (p.1 i (pubCol a)) j = p.1 i j
    rw [Function.update_idem,Function.update_eq_self]
  simp [swap,column]

theorem refresh (a : Mark) (F : Mask → ℝ) :
    (𝔼 A, 𝔼 v, F (column k a A v)) = 𝔼 A, F A := by
  have h : (𝔼 p, F (swap k a p).1) = 𝔼 p : Mask × (V), F p.1 :=
    Fintype.expect_equiv ⟨swap k a,swap k a,swap_twice k a,swap_twice k a⟩
      _ _ fun _ ↦ rfl
  simpa only [NativePad.avg_prod,Finset.expect_const Finset.univ_nonempty,swap] using h

theorem delay (a : Mark) (F : Mask → (Long) → ℝ) :
    (𝔼 A, expectation noise fun e ↦ 𝔼 v, expectation (medium k) fun z ↦
      F (column k a A v) (Function.update e (slot k a) z)) =
      𝔼 A, expectation noise (F A) := by
  simp only [HelperEntropy.exchange noise,NativeHold.refresh_error]
  exact refresh k a (fun A ↦ expectation noise (F A))

def place (a : Mark) (p : Pair) (v : V) (u : Q) : Pair :=
  ((Matrix.of fun i ↦ Function.update (p.1.1 i) (slot k a) (v i),
    Function.update p.1.2 (slot k a) u),p.2)

theorem place_twice (a : Mark) (p : Pair) (v w : V) (u z : Q) :
    place k a (place k a p w z) v u = place k a p v u := by
  refine Prod.ext (Prod.ext (Matrix.ext fun i j ↦ ?_) (Function.update_idem ..)) rfl
  change Function.update (Function.update (p.1.1 i) (slot k a) (w i))
    (slot k a) (v i) j = Function.update (p.1.1 i) (slot k a) (v i) j
  rw [Function.update_idem]

theorem inject (a : Mark) (s : K) (T : Box) (A : Mask) (e : Long)
    (Y : Batch) (v : V) (z : Q) :
    place k a (response T A s e,Y) v (binaryEmbed s ⬝ᵥ v + z) =
      (response T (column k a A v) s (Function.update e (slot k a) z),Y) := by
  refine Prod.ext (Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun j ↦ ?_)) rfl
  · obtain ⟨⟨r,c⟩,rfl⟩ := (index N M).surjective j
    cases r <;> simp [place,response,slot,layout,NativeCoupled.entry,column,Function.update_apply]
  obtain ⟨⟨r,c⟩,rfl⟩ := (index N M).surjective j
  cases r with
  | some i =>
    simp [place,response,slot,layout,NativeCoupled.entry,vecMul,dotProduct]
  | none =>
    by_cases h : c = pubCol a
    · subst c
      simp [place,response,slot,layout,NativeCoupled.entry,vecMul,dotProduct,column]
    simp [place,response,slot,layout,NativeCoupled.entry,vecMul,dotProduct,column,
      Function.update_apply,h]

end

/-! ## A fresh linear sample after fully public linear hints -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Batch" => BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)
local notation "noise" => ProbComp.sampleIID ((dimension k+1)*count k) (medium k)

open NativeCoupled (index)
open BoundedMoment
local notation "Mark" => Fin (publicSamples k)
local notation "Tests" => NativeCoupled.Test k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Pair" =>
  BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k) ×
    BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)

/-- With `shared = true` both batches use the same secret. In either
case the returned secret is private and the challenge record is empty. -/
def prepare (shared : Bool) (a : Mark) : ProbComp ((K) × (Pair)) := do
  let r ← $ᵗ K
  let s ← $ᵗ K
  let B ← $ᵗ Mask
  let f ← noise
  let T ← $ᵗ Box
  let A ← $ᵗ Mask
  let e ← noise
  let Y := response (mirror (offset k) T) B (if shared then s else r) f
  return (s,place k a (response T A s e,Y) 0 0)

/-- The mask and its error are freshly drawn after preparation. -/
def genuine (shared : Bool) (a : Mark) : ProbComp (Pair) := do
  let p ← prepare k shared a
  let v ← $ᵗ (V)
  let z ← medium k
  return place k a p.2 v (binaryEmbed p.1 ⬝ᵥ v + z)

def random (shared : Bool) (a : Mark) : ProbComp (Pair) := do
  let p ← prepare k shared a
  let v ← $ᵗ (V)
  let u ← $ᵗ Q
  return place k a p.2 v u

noncomputable def advantageAt (shared : Bool) (a : Mark) (F : Tests) :=
  |score (genuine k shared a) F - score (random k shared a) F|

theorem genuine_score (shared : Bool) (a : Mark) (F : Tests) :
    score (genuine k shared a) F =
      if shared then common k (offset k) F else independent k (offset k) F := by
  have h (s : K) (Y : Batch) (T : Box) := delay k a
    (fun A e ↦ Pr[= true | F (response T A s e,Y)].toReal)
  simp only [genuine,prepare,Extrapolate.score,bind_assoc,LawfulMonad.pure_bind,
    place_twice,inject,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,h]
  cases shared <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    Finset.expect_const Finset.univ_nonempty] <;> rfl

def reroll (a : Mark) (F : Tests) : Tests := fun p ↦ do
  let u ← $ᵗ Q
  F ((p.1.1,Function.update p.1.2 (slot k a) u),p.2)

theorem random_score (shared : Bool) (a : Mark) (F : Tests) :
    score (random k shared a) F = score (genuine k shared a) (reroll k a F) := by
  simp only [Extrapolate.score,random,genuine,reroll,place,bind_assoc,LawfulMonad.pure_bind,
    Function.update_idem,PartialSearch.event,expectation_const]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLinearHint
