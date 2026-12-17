import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitPredict

/-! # Simultaneous control of every small set of coordinates -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


variable (d : ℕ)

def listed (p : Fin (d+1) → I) := Finset.univ.image p

theorem listed_small (p : Fin (d+1) → I) :
    (listed k d p).Nonempty ∧ (listed k d p).card ≤ d+1 := by
  exact ⟨Finset.univ_nonempty.image p,Finset.card_image_le.trans (by simp)⟩

theorem listed_all (hs : S.Nonempty) (hd : S.card ≤ d+1) :
    ∃ p : Fin (d+1) → I, listed k d p = S := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin (d+1)) by simpa)
  let u : Fin (d+1) → ↥S := Function.extend e id (fun _ ↦ ⟨i,hi⟩)
  refine ⟨fun j ↦ (u j).val,Finset.Subset.antisymm ?_ ?_⟩
  · intro j hj
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
    exact (u l).property
  intro j hj
  refine Finset.mem_image.mpr ⟨e ⟨j,hj⟩,Finset.mem_univ _,?_⟩
  simp only [u,e.injective.extend_apply,id_eq]

noncomputable def allOff (z : Arr) :=
  ∑ p : Fin (d+1) → I, offTotal k m f (listed k d p) z

theorem total_pos (z : Arr) : 0 ≤ offTotal k m f S z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ off_pos _ _ _ _ _ _ _

theorem all_pos (z : Arr) : 0 ≤ allOff k m f d z :=
  Finset.sum_nonneg fun _ _ ↦ total_pos _ _ _ _ _

theorem all_le (z : Arr) (hs : S.Nonempty) (hd : S.card ≤ d+1) :
    offTotal k m f S z ≤ allOff k m f d z := by
  obtain ⟨p,rfl⟩ := listed_all k S d hs hd
  exact Finset.single_le_sum (f := fun q ↦ offTotal k m f (listed k d q) z)
    (fun _ _ ↦ total_pos _ _ _ _ _) (Finset.mem_univ p)

noncomputable def bill := expectation ν (allOff k m f d)

theorem bill_pos : 0 ≤ bill k m f d :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (all_pos _ _ _ _ _)

theorem bill_bound (ε : ℝ) (h : ∀ p, spread k f (listed k d p) ≤ ε) :
    bill k m f d ≤ ((N^(d+1)*(m*m) : ℕ):ℝ) * ε := by
  unfold bill allOff
  rw [sum_expect]
  have he (p : Fin (d+1) → I) :=
    (off_total_bound k m f (listed k d p)).trans (mul_le_mul_of_nonneg_left (h p)
      (Nat.cast_nonneg _))
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun p _ ↦ he p)

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (P : Polynomial ℕ)

include hl hf in
theorem bill_secure :
    negligible (fun j ↦ ENNReal.ofReal (bill j (P.eval j) (F j) d)) := by
  choose p _ hp using fun j ↦ Finset.exists_max_image Finset.univ
    (fun p ↦ spread j (F j) (listed j d p)) Finset.univ_nonempty
  have he := parity_shifted hl B F hf (d+1) (fun j ↦ listed j d (p j))
    (fun j ↦ (listed_small _ _ _).1) (fun j ↦ (listed_small _ _ _).2)
  refine negligible_of_le ?_ (scaled (size^(d+1)*(P*P)) he)
  intro j
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,size_eq]
  exact ENNReal.ofReal_le_ofReal (bill_bound j _ _ _ _ (fun q ↦ hp j q (Finset.mem_univ _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
