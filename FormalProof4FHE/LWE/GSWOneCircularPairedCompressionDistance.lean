import FormalProof4FHE.LWE.GSWOneCircularPairedCompressionSplice

/-! # The same comparison with both complete noisy mask matrices -/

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

/-! ## The two mask perturbations after the binary matrix product -/

section

variable {n d q m : ℕ}
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Project" => Fin n → Bits d
local notation "Mask" => Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Base" => Masks q d m
local notation "Data" => Masks q n m × Masks q n ((n+1)*m)
open FormalProof4FHE.BlockBinary
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds

def SmallEntries {r l : ℕ} (A : Masks q r l) (p : ℕ) :=
  ∀ i j, (mag (A i j)).natAbs ≤ p

theorem across_add (a : Base) (U D : Thin) :
    across a (U+D) = across a U + across 0 D := by
  ext i j
  obtain ⟨⟨l,c⟩,rfl⟩ := (index n m).surjective j
  cases l <;> simp [across,pack,flip]

theorem across_small {D : Thin} {p : ℕ} (hD : SmallEntries D p) :
    SmallEntries (across 0 D) p := by
  intro i j
  obtain ⟨⟨l,c⟩,rfl⟩ := (index n m).surjective j
  cases l with
  | none => simp [across,pack,LatticeCrypto.centeredRepr_eq_valMinAbs]
  | some l =>
    simpa [across,pack,flip] using hD l (index d m (some i,c))

theorem propagated [NeZero q] (Y : Project) {D : Thin} {C : Wide} {p : ℕ}
    (hD : SmallEntries D p) (hC : SmallEntries C p) :
    SmallEntries (embed Y * across 0 D + C) (d*p+p) := by
  intro i j
  apply (centeredRepr_add_natAbs_le _ _).trans
  exact Nat.add_le_add (HelperEntropy.inner_bound (Y i) _ _ (across_small hD) j) (hC i j)

theorem other_add (B B' : Mask) (M W : Wide) :
    other (B+B') (M+W) = other B M + other B' W := by
  ext i j
  obtain ⟨⟨l,c⟩,rfl⟩ := (index n m).surjective j
  cases l <;> simp [other,flip,layout,NativeCoupled.entry,NativeCoupled.unfoldMask]

theorem other_small {D : Thin} {W : Wide} {p : ℕ} (hD : SmallEntries D p)
    (hW : SmallEntries W (d*p+p)) :
    SmallEntries (other (pack.symm D).1 W) (d*p+p) := by
  intro i j
  obtain ⟨⟨l,c⟩,rfl⟩ := (index n m).surjective j
  cases l with
  | none =>
    simpa [other,pack,layout,NativeCoupled.entry] using
      (hD i (index d m (none,c))).trans (Nat.le_add_left p (d*p))
  | some l =>
    simpa [other,flip,layout,NativeCoupled.entry,NativeCoupled.unfoldMask] using
      hW l (index n m (some i,c))

def motion (Y : Project) (D : Thin) (C : Wide) : Data :=
  ((pack.symm D).1,embed Y * across 0 D + C)

theorem motion_eq (H : Seeds) (a : Base) (X : Key) (Y : Project) (D : Thin) (C : Wide) :
    compress H a X Y D C = compress H a X Y 0 0 + motion Y D C := by
  simp only [compress,add_zero,motion,across_add,Matrix.mul_add,add_assoc,Prod.mk_add_mk]
  rfl

end

/-! ## Stability under a bounded shift of each complete response vector -/

section

variable {n d q m : ℕ}
local notation "Q" => ZMod q
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "IID" => ProbComp.sampleIID ((n+1)*m)
open FormalProof4FHE.BlockBinary
local notation "mag" => LatticeCrypto.centeredRepr
variable [NeZero q]
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Affine.Digits.Conditional (accept_bind)
open TFHE.NoiseBounds
local notation "L" => (n+1)*m
local notation "Intv" => UniformInterval.sample q

theorem one_noise {l : ℕ} (r t p : ℕ) (x v : Fin l → Q)
    (hv : ∀ i, (mag (v i)).natAbs ≤ p) (post : (Fin l → Q) → ProbComp Bool) :
    |expectation (ProbComp.sampleIID l (Intv r t)) (fun e ↦ accept (post (x + v + e))) -
      expectation (ProbComp.sampleIID l (Intv r t)) (fun e ↦ accept (post (x + e)))| ≤
      Reduction.loss l r t p := by
  rw [← accept_bind,← accept_bind]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood r t p x v hv post)

theorem two_noise (r t p : ℕ) (x y v w : Long)
    (hv : ∀ i, (mag (v i)).natAbs ≤ p) (hw : ∀ i, (mag (w i)).natAbs ≤ p)
    (J : (Long) → (Long) → ProbComp Bool) :
    |noiseMean (Intv r t) (fun e f ↦ accept (J (x + v + e) (y + w + f))) -
      noiseMean (Intv r t) (fun e f ↦ accept (J (x + e) (y + f)))| ≤
      Reduction.loss L r t p + Reduction.loss L r t p := by
  let μ := IID (Intv r t)
  refine (abs_sub_le _
    (noiseMean (Intv r t) (fun e f ↦ accept (J (x + e) (y + w + f)))) _).trans ?_
  refine add_le_add (iid_average _ _ _ (fun f _ ↦
    one_noise r t p x v hv (fun b ↦ J b (y + w + f)))) ?_
  let post := fun a ↦ μ >>= fun e ↦ J (x + e) a
  simpa only [post,μ,noiseMean,accept_bind] using one_noise r t p y w hw post

end

/-! ## Restoring the actual linear responses for the displayed masks -/

section

variable {n d q m : ℕ}
local notation "K" => Bits n
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Project" => Fin n → Bits d
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Base" => Masks q d m
local notation "Data" => Masks q n m × Masks q n ((n+1)*m)
open FormalProof4FHE.BlockBinary
variable [NeZero q]
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Affine.Digits.Conditional (accept_bind)
open TFHE.NoiseBounds
local notation "Intv" => UniformInterval.sample q

noncomputable def errorCost (n d m r t p : ℕ) : ℝ :=
  let b := Reduction.loss ((n+1)*m) r t (n*(d*p+p))
  b+b

theorem restore (r t p : ℕ) (E : Box) (F : Reader) (Z : Data) (Y : Project)
    (D : Thin) (C : Wide) (hD : SmallEntries D p) (hC : SmallEntries C p) (s u : K) :
    |noiseMean (Intv r t) (splice E F (Z + motion Y D C) (Z + motion Y D C) s u) -
      noiseMean (Intv r t) (splice E F (Z + motion Y D C) Z s u)| ≤ errorCost n d m r t p := by
  let W := motion Y D C
  have h₁ : SmallEntries W.2 (d*p+p) := propagated Y hD hC
  have h₂ : SmallEntries (other W.1 W.2) (d*p+p) := other_small hD h₁
  have ha : Z.2 + W.2 - correction E = (Z.2 - correction E) + W.2 := by abel
  have hb := two_noise r t (n*(d*p+p)) (binaryEmbed s ᵥ* (Z.2 - correction E))
    (binaryEmbed u ᵥ* other Z.1 Z.2) (binaryEmbed s ᵥ* W.2)
    (binaryEmbed u ᵥ* other W.1 W.2)
    (HelperEntropy.inner_bound s W.2 _ h₁) (HelperEntropy.inner_bound u _ _ h₂)
    (observe E F (Z.1 + W.1) (Z.2 + W.2))
  change |noiseMean _ (splice E F (Z + W) (Z + W) s u) - _| ≤ _
  simp only [noiseMean,splice,Prod.fst_add,Prod.snd_add,ha,other_add,vecMul_add]
  exact hb

theorem restore_bound (r t p : ℕ) (E : Box) (F : Reader)
    (H : Seeds) (a : Base) (X : Key) (Y : Project) (D : Thin) (C : Wide)
    (hD : SmallEntries D p) (hC : SmallEntries C p) (s u : K) :
    let Z := compress H a X Y D C
    |noiseMean (Intv r t) (pay E F Z.1 Z.2 s u) -
      noiseMean (Intv r t) (splice E F Z (compress H a X Y 0 0) s u)| ≤
      errorCost n d m r t p := by
  dsimp only
  rw [motion_eq H a X Y D C]
  exact restore r t p E F _ Y D C hD hC s u

end

/-! ## A bound with all compression coins except the left matrix fixed -/

section

variable {n d q m : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Project" => Fin n → Bits d
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Seeds" => Masks q d ((d+1)*m)
local notation "Thin" => Masks q n ((d+1)*m)
local notation "Base" => Masks q d m
open FormalProof4FHE.BlockBinary
variable [NeZero q]
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Affine.Digits.Conditional (accept_bind)
open TFHE.NoiseBounds
local notation "Intv" => UniformInterval.sample q
variable {L : Type} [Fintype L] (k : ℕ)
local notation "half" => (1 / 2 : ℝ)^k

noncomputable def fixed (χ : ProbComp Q) (E : Box) (F : Reader) (H : Seeds)
    (a : Base) (Y : Project) (D : Thin) (C : Wide) (s t : K) :=
  𝔼 X, let Z := compress H a X Y D C
       noiseMean χ (pay E F Z.1 Z.2 s t)

noncomputable def clean (χ : ProbComp Q) (E : Box) (F : Reader) (H : Seeds)
    (a : Base) (Y : Project) (D : Thin) (C : Wide) (s t : K) :=
  𝔼 X, noiseMean χ
    (splice E F (compress H a X Y D C) (compress H a X Y 0 0) s t)

theorem clean_bound (χ : ProbComp Q) (E : Box) (F : Reader) (H : Seeds)
    (a : Base) (Y : Project) (D : Thin) (C : Wide)
    (z : K → L) (hz : Covers E F z)
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n) :
    |(𝔼 s, clean χ E F H a Y D C s s) - 𝔼 s, 𝔼 t, clean χ E F H a Y D C s t| ≤ half + half := by
  simp only [clean,noiseMean,← HelperEntropy.exchange]
  refine iid_average _ _ _ fun f _ ↦ iid_average _ _ _ fun e _ ↦ ?_
  exact split_point k E F H a Y D C e f z hz hc

noncomputable def switchCost (n d m r t p : ℕ) :=
  errorCost n d m r t p + (half + half) + errorCost n d m r t p

/-- Public masks and both sets of responses are retained. The two sets
are now genuinely evaluated on these masks with independent interval errors. -/
theorem fixed_bound (r t p : ℕ) (E : Box) (F : Reader) (H : Seeds)
    (a : Base) (Y : Project) (D : Thin) (C : Wide)
    (hD : SmallEntries D p) (hC : SmallEntries C p)
    (z : K → L) (hz : Covers E F z)
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n) :
    |(𝔼 s, fixed (Intv r t) E F H a Y D C s s) -
      𝔼 s, 𝔼 u, fixed (Intv r t) E F H a Y D C s u| ≤ switchCost k n d m r t p := by
  have h (s u : K) : |fixed (Intv r t) E F H a Y D C s u -
      clean (Intv r t) E F H a Y D C s u| ≤ errorCost n d m r t p :=
    uniform_average _ _ fun X ↦ restore_bound r t p E F H a X Y D C hD hC s u
  refine (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (uniform_average _ _ fun s ↦ h s s)
      (clean_bound k _ _ _ H a Y D C z hz hc))) ?_)
  rw [abs_sub_comm]
  exact uniform_average _ _ fun s ↦ uniform_average _ _ (h s)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedCompression
