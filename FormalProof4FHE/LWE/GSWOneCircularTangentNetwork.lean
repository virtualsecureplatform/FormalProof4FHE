import FormalProof4FHE.LWE.GSWOneCircularTangentGates

/-! # A polynomial-size arithmetic implementation of the triangular test branch -/

open OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Formula
open Recycle Restriction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWStoredSecurityView

structure Network (q d m : ℕ) where
  masks : Fin d → Fin m → Expr q d m
  bodies : Fin m → Expr q d m

variable {q d m : ℕ}

def Network.run (P : Network q d m) (x : Input q d m) : BatchTranscript (ZMod q) d m :=
  (fun i j ↦ (P.masks i j).eval x, fun j ↦ (P.bodies j).eval x)

def Network.size (P : Network q d m) :=
  (∑ i, ∑ j, (P.masks i j).size) + ∑ j, (P.bodies j).size

theorem build (F : Input q d m → BatchTranscript (ZMod q) d m) (b : ℕ)
    (ha : ∀ i j, Fits b (fun x ↦ (F x).1 i j))
    (hb : ∀ j, Fits b (fun x ↦ (F x).2 j)) :
    ∃ P : Network q d m, P.size ≤ (d+1)*m*b ∧ ∀ x, P.run x = F x := by
  unfold Fits at ha hb
  choose A ha ea using ha
  choose B hb eb using hb
  refine ⟨⟨A,B⟩, ?_, fun x ↦ ?_⟩
  · calc
      _ ≤ (∑ _i : Fin d, ∑ _j : Fin m, b) + ∑ _j : Fin m, b :=
        Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ha i j)
          (Finset.sum_le_sum fun j _ ↦ hb j)
      _ = _ := by simp; ring
  · exact Prod.ext (funext fun i ↦ funext fun j ↦ ea i j x) (funext fun j ↦ eb j x)

variable (k : ℕ)
local notation "N" => Nat.choose (dimension k) 2
local notation "M" => count k
local notation "Q" => modulus k
local notation "Dim" => dimension k
local notation "Net" => Network Q Dim M
local notation "Tape" => Input Q Dim M
local notation "Raw" j:arg => BatchTranscript (ZMod Q) Dim j
local notation "View" => StoredView (native k) Dim (publicSamples k)

def target (x : Tape) := output (cutoff k) (Slot.full k) (native k) (publicSamples k) x

noncomputable def budget : Polynomial ℕ :=
  let n := 2 * (Polynomial.X + 1)^5
  (n+1) * rowPolynomial * (n^2 * 5 + 8)

theorem exists_network : ∃ P : Net, P.size ≤ budget.eval k ∧ ∀ x, P.run x = target k x := by
  have he : budget.eval k = (Dim+1)*M*(Dim^2*5+8) := by
    simp [budget, rowPolynomial_eval, count, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  rw [he]
  apply build
  · intro i j
    refine (output_mask (cutoff k) (Slot.full k) (native k) (publicSamples k) i j).bigger ?_
    have : N ≤ Dim^2 := Nat.choose_le_pow _ _
    omega
  · intro j
    refine (output_body (cutoff k) (Slot.full k) (native k) (publicSamples k) j).bigger ?_
    have : N ≤ Dim^2 := Nat.choose_le_pow _ _
    omega

def prepare (P : Net) (z : Vec Q Dim) (X : Raw N) : ProbComp View := do
  let b ← Fair.matrix N M
  let f ← ProbComp.sampleIID M (fresh k)
  return storeTranscript (native k) (P.run ⟨X,z,b,f⟩)

theorem prepare_eq (P : Net) (hp : ∀ x, P.run x = target k x)
    (z : Vec Q Dim) (X : Raw N) :
    prepare k P z X =
      Fair.realInput k (X.1 + slope (cutoff k) z, X.2 + outer (cutoff k) z) := by
  simp only [prepare, hp, Fair.realInput, Fair.generate, assemble, NoiseFlooding.flood,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rfl

def trial (P : Net) (D : ViewObserver k) (p : ℕ) (X : Raw (N+N)) : ProbComp Bool := do
  let i ← Fair.coins p k
  Fair.check k N (fun Y ↦ prepare k P (Fair.offset p i) Y >>= D) X

def challenge (P : Net) (c : ℕ) (D : ViewObserver k) :=
  Fair.combine (Fair.check k M (fun x ↦ Fair.zeroInput k x >>= D))
    (trial k P D (Path.Initial.length c k))

theorem realization :
    ∃ P : Net, P.size ≤ budget.eval k ∧ ∀ c D, challenge k P c D = Fair.challenge c k D := by
  obtain ⟨P,hsize,hp⟩ := exists_network k
  refine ⟨P,hsize,fun c D ↦ ?_⟩
  have he (p : ℕ) : trial k P D p = Fair.pooled p k D := by
    funext X
    simp only [trial, prepare_eq k P hp, Fair.pooled]
    rfl
  rw [challenge, he]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Formula
