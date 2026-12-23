import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanSolve

/-! # Compiling an LWE test with all exterior bits disclosed -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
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

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

def disclose (s : Secret k) := ((join e Bool).symm s).2

def trial := Prefix.padWith e (fun s X ↦ pure (O (disclose k e s) (save X)))

def noised (z : Body k) (X : T) : T := (X.1,X.2 + z)

theorem noise_build (z : Body k) : Builds Z (pull (noised k z) Z) (M*W*W) := by
  have hq : modulus k = 2^W := by unfold modulus width; rfl
  let f (i : Fin M × Fin W) := fun x : T ↦
    (word W (x.2 i.1 + z i.1)).getLsbD i.2.val
  have hf (i : Fin M × Fin W) : Builds Z {f i} W :=
    add («S» := Z) hq (fun x ↦ x.2 i.1) (z i.1)
      (fun v hv ↦ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single («S» := Z) ⟨(none,i.1,⟨v,hv⟩),rfl⟩) i.2
  have hb : Builds Z (Set.range f) (M*W*W) := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using bank f hf
  have h := Builds.parallel (Builds.wires (Set.Subset.rfl (s := Z))) hb
  rw [zero_add] at h
  refine (h.series (Builds.wires ?_)).budget (Nat.le_refl _)
  rintro _ ⟨_,⟨⟨i,j,t⟩,rfl⟩,rfl⟩
  cases i with
  | none => exact Or.inr ⟨(j,t),rfl⟩
  | some i => exact Or.inl ⟨(some i,j,t),rfl⟩

def compiled (c : Body k × L × J) (X : T) :=
  O c.2.1 (save (Dimension.expand e c.2 (noised k c.1 X)))

theorem compile {a : ℕ} (ha : ∀ b, Builds S {O b} a) (c : Body k × L × J) :
    Builds Z {compiled k e O c} (M*W*W + ((N+1)*M*W*W+a)) := by
  have hq : modulus k = 2^W := by unfold modulus width; rfl
  have h := (ha c.2.1).subst (fun x : Batch k ↦ save x)
  unfold StoredParity.Circuit.wires stored pull at h
  rw [Set.image_image,Set.image_singleton] at h
  simp only [Function.comp_def,readView_storeTranscript,Set.image_id'] at h
  change Builds raw {fun x ↦ O c.2.1 (save x)} a at h
  have hu := h.subst (Dimension.expand e c.2)
  unfold pull at hu
  rw [Set.image_singleton] at hu
  have hv := ((Dimension.prep e hq c.2).series hu).subst (noised k c.1)
  unfold pull at hv
  rw [Set.image_singleton] at hv
  exact (noise_build k c.1).series hv

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
