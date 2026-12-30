import FormalProof4FHE.LWE.GSWOneCircularHintExtractSecurity

/-! # How much of the square survives hint disclosure -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintPrefix
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OneSquare (term coefficient)

open SquarePad (pad atHint mixHint gap)

open SquarePad (write slope)

/-! ## Moving an unobserved response difference into the hint -/

section
variable {q w c : ℕ}
theorem multiple (hq : q = 2^w) (hc : Even c) (x y : ZMod q) :
    ∃ v, x-y = (pad c x - pad c y)*v := by
  obtain ⟨v,hv⟩ := SquarePad.cancel hq hc (x+y)
  refine ⟨v,?_⟩
  calc
    x-y = (x-y)*1 := (mul_one _).symm
    _ = _ := by rw [hv]; unfold pad; ring
end

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Observe" => SquarePad.Input k → ProbComp Bool

noncomputable def shift (s : Ks) : Equiv.Perm G :=
  (Equiv.addRight (OneSquare.linear k s)).trans (SquarePad.shufflePad k)

noncomputable def absorb (s : Ks) (z : G) : Equiv.Perm G :=
  ((shift k s).trans (Equiv.addRight z)).trans (shift k s).symm

theorem apply_shift (s : Ks) (h : G) :
    shift k s h = pad (coefficient k) (h + OneSquare.linear k s) := rfl

theorem absorb_eq (s : Ks) (z h : G) :
    pad (coefficient k) (absorb k s z h + OneSquare.linear k s) =
      pad (coefficient k) (h + OneSquare.linear k s) + z := by
  rw [← apply_shift,← apply_shift,absorb]
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

variable {Y : Type} (f : ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2) → Y)

theorem unchanged (s : Ks) {z : G} (hz : ∀ x y v : G, x-y = z*v → f x = f y) (h : G) :
    f (absorb k s z h) = f h := by
  obtain ⟨v,hv⟩ := multiple (SquarePad.digits k) (SquarePad.even k)
    (absorb k s z h + OneSquare.linear k s) (h + OneSquare.linear k s)
  rw [absorb_eq,add_sub_cancel_left,add_sub_add_right_eq_sub] at hv
  exact hz _ _ v hv

def Reads (F : Observe) :=
  ∀ h h' : G, f h = f h' → ∀ X : OneSquare.Input k, F (h,X) = F (h',X)

end

/-! ## Averaging the translated response at a fixed hint -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Observe" => SquarePad.Input k → ProbComp Bool

def shifted (z : Ks → G) := HighWord.source p L S R (fun s ↦ term k s + z s)

noncomputable def mean (s : Ks) (h z : G) (F : Observe) :=
  𝔼 a, 𝔼 x, yes (HighWord.raw p L S R s a
    (pad (coefficient k) (h + OneSquare.linear k s) + z) x (fun X ↦ F (h,X)))

theorem fixed (s : Ks) (h z : G) (F : Observe) :
    mean k s h z F =
    𝔼 a, 𝔼 x, yes (HighWord.raw p L S R s a (term k s + z) x (atHint k F h)) := by
  unfold mean
  refine Fintype.expect_equiv (Equiv.subRight (slope k h)).symm _ _ fun a ↦ ?_
  obtain ⟨a,rfl⟩ := (Equiv.subRight (slope k h)).surjective a
  have he (u : G) :
      (a - slope k h,RadixDrift.sum s (a - slope k h)
        (pad (coefficient k) (h + OneSquare.linear k s) + z)+u) =
      write k h (a,RadixDrift.sum s a (term k s + z)+u) := by
    simpa only [RadixDrift.sum,add_assoc] using SquarePad.complete k h s a (z+u)
  simp only [Equiv.symm_apply_apply]
  simp only [Equiv.subRight_apply,HighWord.raw,he,atHint]

theorem shifted_score (z : Ks → G) (F : Observe) :
    score (shifted k z) (mixHint k F) = 𝔼 s, 𝔼 h, mean k s h (z s) F := by
  rw [SquarePad.mix_score,Finset.expect_comm (s := Finset.univ (α := Ks))]
  simp only [shifted,HighWord.evaluate,fixed]

end

/-! ## Restriction to readers of a fixed residue -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Observe" => SquarePad.Input k → ProbComp Bool

variable {Y : Type} (f : ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2) → Y)

theorem hidden (s : Ks) (F : Observe) (hf : Reads k f F) {z : G}
    (hz : ∀ x y v : G, x-y = z*v → f x = f y) (h : G) :
    mean k s h z F = mean k s (absorb k s z h) 0 F := by
  have he := hf (absorb k s z h) h (unchanged k f s hz h)
  simp only [mean,absorb_eq,add_zero,he]

theorem transfer (F : Observe) (hf : Reads k f F) (z : Ks → G)
    (hz : ∀ s : Ks, ∀ x y v : G, x-y = z s*v → f x = f y) :
    score (shifted k z) (mixHint k F) = score (OneSquare.sample k) (mixHint k F) := by
  have hzero : shifted k 0 = OneSquare.sample k := by simp [shifted,OneSquare.sample]
  rw [← hzero,shifted_score,shifted_score]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  exact Fintype.expect_equiv (absorb k s (z s)) _ _ (hidden k f s F hf (hz s))

theorem gap_eq (F : Observe) (hf : Reads k f F) (z : Ks → G)
    (hz : ∀ s : Ks, ∀ x y v : G, x-y = z s*v → f x = f y) :
    gap k F = |score (shifted k z) (mixHint k F) -
      score ($ᵗ (OneSquare.Input k)) (mixHint k F)| := by
  rw [SquarePad.mix_gap,SquarePad.diff,transfer k f F hf z hz]

end

end FormalProof4FHE.LWE.GSWOneCircular.HintPrefix
