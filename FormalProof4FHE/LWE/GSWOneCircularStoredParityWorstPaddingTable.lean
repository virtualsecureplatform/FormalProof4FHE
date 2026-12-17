import FormalProof4FHE.LWE.GSWOneCircularProduct
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSolver

/-! # One approximate affine equation per ordered pair of distinct bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

abbrev Table := Fin N → Fin N → Product.Term (modulus k) N

def precision : ℕ := 2^(scale k ^ 2 - 4*scale k)

def accurate (s : Secret k) (T : Table k) :=
  ∀ i j, i ≠ j → (LatticeCrypto.centeredRepr
    (Product.value (binaryEmbed s) (T i j) + 2 ^ cutoff k * binaryEmbed s i *
      binaryEmbed s j)).natAbs ≤ precision k

def hint (T : Table k) : Batch k :=
  let J := Product.compiler (native k) (publicSamples k) (cutoff k)
    (r := 0) (fun _ ↦ T) 0
  (-J.1,J.2)

theorem hint_bound (hk : 3 ≤ k) (s : Secret k) (T : Table k) (ha : accurate k s T) :
    Small k (GSWOneCircular.weight k)
      ((hint k T).2 - (binaryEmbed s ᵥ* (hint k T).1 + signal s)) := by
  let t : Reduction.Tape (modulus k) N 0 M := (s,0,0)
  have hm : ¬ Product.miss (native k) (publicSamples k) (cutoff k)
      (fun _ ↦ T) (precision k) t := by
    rintro ⟨i,j,hij,he⟩
    exact (ha i j hij).not_gt he
  intro c
  have hc := Product.column_bound (native k) (publicSamples k) (cutoff k)
    (fun _ ↦ T) (precision k) rfl (Product.scale_bound k hk) t hm c
  refine le_trans (le_of_eq ?_) hc
  congr 2
  simp only [hint,Product.compiler,StoredParity.signal,Layout.signal_eq,
    vecMul_neg,vecMul_add,Pi.sub_apply,Pi.neg_apply,Pi.add_apply,Product.value,t]
  simp only [vecMul,Matrix.of_apply]
  abel

theorem table_recovery {m : ℕ} (hk : 3 ≤ k) (g : Solver k m)
    (U : Fin m → Pad k) (D : Pad k) (hg : recovers k g (GSWOneCircular.weight k) U D)
    (s : Secret k) (y : Body k) (b : Fin m → Body k) (T : Table k)
    (hy : Small k (wideRadius k) (y - binaryEmbed s ᵥ* D))
    (hb : ∀ i, Small k (narrowPrecision k) (b i - binaryEmbed s ᵥ* U i))
    (ha : accurate k s T) :
    g (fun i ↦ (U i,b i), (D,y), hint k T) = s :=
  hg s y b (hint k T) hy hb (hint_bound k hk s T ha)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
