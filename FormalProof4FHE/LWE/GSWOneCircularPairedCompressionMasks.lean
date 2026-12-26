import FormalProof4FHE.LWE.GSWOneCircularPairedCompressionProjection

/-! # Paired LWE masks with a common pair of short factors -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedCompression

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeCoupled (index mirror layout response sample common)
open NativeExtend (medium)
open LeftoverHash (binarySubsetSum)
open NativeBias (uniform_average iid_average)
open NativeLinearHint (signals advantageAt reroll offset)
open Restriction (join Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)

/-! ## Rectangular masks for two successive ordinary matrix experiments -/

section

variable {n d q m : ℕ}
local notation "Mask" => Masks q n m
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Side" => Masks q d ((n+1)*m)
local notation "Base" => Masks q d m
local notation "ready" => NativeCoupled.unfoldMask

/-- A rectangular version of the paired batch layout. -/
def pack : Masks q n m × (Fin d → Masks q n m) ≃ Thin where
  toFun X := Matrix.of fun i j ↦
    let p := (index d m).symm j
    p.1.elim (X.1 i p.2) (fun t ↦ X.2 t i p.2)
  invFun M := (Matrix.of fun i c ↦ M i (index d m (none,c)),
    fun t ↦ Matrix.of fun i c ↦ M i (index d m (some t,c)))
  left_inv X := by simp; rfl
  right_inv M := by
    ext i j
    obtain ⟨⟨a,c⟩,rfl⟩ := (index d m).surjective j
    cases a <;> simp

theorem native_pack : (pack : Mask × (Box) ≃ Wide) = layout := rfl

def flip (M : Fin d → Masks q n m) : Fin n → Masks q d m :=
  fun i ↦ Matrix.of fun j c ↦ M j i c

theorem flip_flip (M : Fin d → Masks q n m) : flip (flip M) = M := rfl

/-- The mask for the second ordinary matrix batch. -/
def across (a : Base) (U : Thin) : Side :=
  pack (a,flip (pack.symm U).2)

def acrossEquiv : (Base × Thin) ≃ (Mask × Side) where
  toFun Z := ((pack.symm Z.2).1,across Z.1 Z.2)
  invFun Z := ((pack.symm Z.2).1,across Z.1 Z.2)
  left_inv Z := by simp [across,flip_flip]
  right_inv Z := by simp [across,flip_flip]

def correction (E : Box) : Wide := layout (0,flip E)

def other (B : Mask) (M : Wide) : Wide := layout (B,flip (ready M).2)

theorem mirror_eq (E T : Box) (A B : Mask) :
    other B (layout (A,T) + correction E) = layout (B,mirror E T) := by
  apply congrArg layout
  refine Prod.ext rfl ?_
  funext i
  ext j c
  simp [NativeCoupled.unfoldMask,correction,flip,layout,NativeCoupled.entry,mirror]

def observe (E : Box) (F : Reader) (B : Mask) (M : Wide) (v w : Long) :=
  F ((M - correction E,v),(other B M,w))

end

/-! ## The two response formulas after compressing both mask dimensions -/

section

variable {n d q m : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Project" => Fin n → Bits d
local notation "Row" => Fin n
local notation "Box" => Fin n → Masks q n m
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Base" => Masks q d m
local notation "Short" => Fin ((d+1)*m) → ZMod q

/-- Apply the same binary matrix at every column. The top response is copied. -/
def spread (Y : Project) (z : Short) : Long := fun j ↦
  let p := (index n m).symm j
  p.1.elim (z (index d m (none,p.2))) fun i ↦
    ∑ r, (embed Y : Masks q n d) i r * z (index d m (some r,p.2))

theorem across_other (U : Thin) (a : Base) (Y : Project) (r : Row → Q) :
    r ᵥ* other (pack.symm U).1 (embed Y * across a U) = spread Y (r ᵥ* U) := by
  funext j
  obtain ⟨⟨i,c⟩,rfl⟩ := (index n m).surjective j
  cases i with
  | none => simp [vecMul,dotProduct,other,layout,NativeCoupled.entry,pack,spread]
  | some i =>
    simp [vecMul,dotProduct,other,layout,NativeCoupled.entry,NativeCoupled.unfoldMask,
      flip,across,pack,spread,Matrix.mul_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

theorem factor_left (U : Thin) (a : Base) (Y : Project) (s : K) (E : Box) :
    binaryEmbed s ᵥ* (embed Y * across a U - correction E) =
      (binaryEmbed s ᵥ* embed Y) ᵥ* across a U - binaryEmbed s ᵥ* correction E := by
  rw [vecMul_sub,vecMul_vecMul]

theorem factor_right (X : Key) (H : Seeds) (a : Base) (Y : Project) (t : K) :
    binaryEmbed t ᵥ* other (pack.symm (Matrix.of X * H)).1
      (embed Y * across a (Matrix.of X * H)) =
      spread Y ((binaryEmbed t ᵥ* Matrix.of X) ᵥ* H) := by
  rw [across_other,vecMul_vecMul]

end

/-! ## When the effect of the gadget translation has a short description -/

section

variable {n d q m : ℕ}
local notation "K" => Bits n
local notation "V" => Fin d → ZMod q
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Project" => Fin n → Bits d
local notation "Mask" => Masks q n m
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool

variable {L : Type}

noncomputable def translated (E : Box) (F : Reader) (s : K)
    (B : Mask) (M : Wide) (v w : Long) : ℝ :=
  accept (observe E F B M (v - binaryEmbed s ᵥ* correction E) w)

/-- Only the effect of the public translation on the test needs to
factor through a short label. No restriction is made on the two masks. -/
def Covers (E : Box) (F : Reader) (z : K → L) :=
  ∀ s t, z s = z t → translated E F s = translated E F t

theorem covers_of_eq (E : Box) (F : Reader) (z : K → L)
    (hz : ∀ s t, z s = z t →
      binaryEmbed s ᵥ* correction E = binaryEmbed t ᵥ* correction E) :
    Covers E F z := by
  intro s t h
  funext B M v w
  rw [translated,translated,hz s t h]

theorem covers_zero (F : Reader) : Covers (0 : Box) F (fun _ ↦ ()) := by
  refine covers_of_eq _ _ _ fun s t _ ↦ ?_
  have h : correction (0 : Box) = 0 := by
    ext i j
    obtain ⟨⟨a,c⟩,rfl⟩ := (index n m).surjective j
    cases a <;> simp [correction,layout,NativeCoupled.entry,flip]
  simp [h]

variable [NeZero q] [Fintype L] (k : ℕ)
local notation "half" => (1 / 2 : ℝ)^k

/-- Both response vectors may be used in full. Any fixed mask noise
and any fixed response noise can be included in these functions. -/
theorem separation (E : Box) (F : Reader) (Y : Project)
    (B : (Key) → Mask) (M : (Key) → Wide) (u v : (Key) → (V) → (Long))
    (z : K → L) (hz : Covers E F z)
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n) :
    |(𝔼 s, 𝔼 X, translated E F s (B X) (M X)
      (u X (binaryEmbed s ᵥ* embed Y)) (v X (binaryEmbed s ᵥ* Matrix.of X))) -
      𝔼 s, 𝔼 t, 𝔼 X, translated E F s (B X) (M X)
        (u X (binaryEmbed s ᵥ* embed Y)) (v X (binaryEmbed t ᵥ* Matrix.of X))| ≤
        half + half := by
  let r := Function.invFun z
  have hr (s : K) : translated E F (r (z s)) = translated E F s :=
    hz _ _ (Function.invFun_eq ⟨s,rfl⟩)
  let J := fun l X x y ↦ translated E F (r l) (B X) (M X) (u X x) (v X y)
  have hf : ∀ l X x y, |J l X x y| ≤ 1 := by
    intro l X x y
    unfold J translated Sketch.accept
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  simpa only [J,hr] using paired k Y z hc J hf

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedCompression
