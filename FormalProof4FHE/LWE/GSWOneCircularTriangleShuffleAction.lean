import FormalProof4FHE.LWE.GSWOneCircularTriangleCenterCenters

/-! # A public permutation to randomize the short secret under a fixed quadratic tag -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleShuffle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open ShiftSecret (move)
open SignedError (turn signs act)
open FirstMask (draw)
open Parity (combine)

section

variable {k d : ℕ} (b : ℕ)
local notation "Ks" => Bits d
local notation "n" => Nat.choose d 2
local notation "Rows" => Bits (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "tag" => Triangle.signal (q := modulus k) b

def cut (r : Ks) : Rows := fun c ↦ r (Half.pair c).1 ^^ r (Half.pair c).2

def offset (r : Ks) : Tr :=
  (Tangent.slope b (-binaryEmbed r),Tangent.outer b (-binaryEmbed r))

def shuffle (r : Ks) : Equiv.Perm Tr :=
  (ShiftSecret.change r).trans (turn (cut r) (offset b r))

def masks (r : Ks) : Equiv.Perm As :=
  ((ShiftSecret.perm r).trans (SignedError.masks (cut r))).trans
    (Equiv.addRight (offset (k := k) b r).1)

theorem error (r : Ks) (f : Ys) (c : Fin n) :
    (LatticeCrypto.centeredRepr (signs (cut r) f c)).natAbs =
      (LatticeCrypto.centeredRepr (f c)).natAbs := by
  cases he : cut r c <;> simp [signs,act,he,LatticeCrypto.centeredRepr_natAbs_neg]

theorem quadratic (r s : Ks) :
    signs (cut r) (tag s) =
      -Tangent.outer b (-binaryEmbed r + binaryEmbed (combine s r)) := by
  funext c
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
  simp only [signs,cut,Half.pair_rank,Triangle.signal_rank,Pi.neg_apply,
    Tangent.outer,Pi.add_apply]
  cases h₁ : r i <;> cases h₂ : r j <;> cases h₃ : s i <;> cases h₄ : s j <;>
    simp [Parity.combine,act,binaryEmbed,h₁,h₂,h₃,h₄]

theorem phase (r s : Ks) (f : Ys) :
    signs (cut r) (f + tag s) + ProjectedTags.phase (combine s r) (offset b r) =
      signs (cut r) f + tag (combine s r) := by
  have he : signs (cut r) (f + tag s) = signs (cut r) f + signs (cut r) (tag s) := by
    funext j
    cases h : cut r j <;> simp [signs,act,h,add_comm]
  rw [he,quadratic,ProjectedTags.phase,offset]
  simp only [← Tangent.phase b (combine s r) (-binaryEmbed r : Recycle.Vec (modulus k) d)]
  abel

theorem translate (s : Ks) (y : Ys) (A : As) (U : Tr) :
    draw s y A + U = draw s (y + ProjectedTags.phase s U) (A + U.1) := by
  refine Prod.ext rfl ?_
  simp only [FirstMask.draw,Prod.snd_add,ProjectedTags.phase,vecMul_add]
  abel

theorem apply_draw (r s : Ks) (f : Ys) (A : As) :
    shuffle b r (draw s (f + tag s) A) =
      draw (combine s r) (signs (cut r) f + tag (combine s r)) (masks b r A) := by
  change SignedError.change (cut r) (move r (draw s (f + tag s) A)) + offset b r = _
  rw [ShiftSecret.draw_eq,SignedError.apply_draw,translate,phase]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleShuffle
