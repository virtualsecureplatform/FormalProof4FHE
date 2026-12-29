import FormalProof4FHE.LWE.GSWOneCircularWordPackingUniform

/-! # A simultaneous bound for projected LWE equations with no extra gates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordPacking
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

/-! ## Projecting full transcripts and the induced phase equations -/

section

variable {q p d L E : ℕ} [NeZero q] [NeZero p]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "mag" a:arg => Int.natAbs (LatticeCrypto.centeredRepr a)

variable {h : ℕ} [NeZero h]

variable {R n : ℕ}
local notation "Layout" => Fin n ↪ Fin R × Fin L
local notation "source" => BatchTranscript (ZMod q) d R
local notation "target" => BatchTranscript (ZMod p) d n
local notation "A" => Recycle.Table (Recycle.Vec q d) R
local notation "Top" => Fin R → ZMod q
local notation "Result" => Fin n → ZMod p
local notation "embed" s:arg => binaryEmbed (R := ZMod q) s
local notation "embedP" s:arg => binaryEmbed (R := ZMod p) s

open Recycle (rows encode)

def slice (p : ℕ) (a : Layout) (X : source) : BatchTranscript (ZMod p) d n :=
  (rows (masks p a (rows.symm X.1)),select p a X.2)

theorem masks_average (hq : q = p^L*h) (a : Layout)
    (F : Matrix (Fin d) (Fin n) P → ℝ) :
    (𝔼 X : Matrix (Fin d) (Fin R) Q, F (rows (masks p a (rows.symm X)))) =
      𝔼 Y, F Y := by
  have ht := masks_uniform hq a (fun Y ↦ F (rows Y))
  rw [← Fintype.expect_equiv rows _ (fun X ↦ F (rows (masks p a (rows.symm X))))
    (fun _ ↦ by rw [Equiv.symm_apply_apply])]
  exact ht.trans (Fintype.expect_equiv rows _ _ (fun _ ↦ rfl))

theorem slice_uniform (hq : q = p^L*h) (a : Layout) (F : target → ℝ) :
    (𝔼 X : source, F (slice p a X)) = 𝔼 Y, F Y := by
  rw [NativePad.avg_prod,NativePad.avg_prod F]
  have hh := masks_average hq a (fun X ↦ 𝔼 y, F (X,y))
  refine Eq.trans ?_ hh
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  exact uniform hq a (fun y ↦ F (rows (masks p a (rows.symm X)),y))

theorem encoded (hp : p^L ∣ q) (a : Layout) (s : Bits d) (X : A) (e t : Top)
    (he : ∀ i, mag (e i) ≤ E) :
    ∃ f : Result, (∀ i, mag (f i) ≤ d + E + 2) ∧
      slice p a (encode (embed s) X (e+t)) =
        encode (embedP s) (masks p a X) (f + select p a t) := by
  have ht (i : Fin n) := column ((pow_dvd_pow p (a i).2.isLt).trans hp) s
    (X (a i).1) (e (a i).1) (t (a i).1) (he _)
  choose f hf hw using ht
  refine ⟨f,hf,?_⟩
  unfold slice encode Recycle.batch
  rw [Equiv.symm_apply_apply]
  exact Prod.ext rfl (funext hw)

end

/-! ## Extracting a block by selecting existing input wires -/

section

variable {q p d L E : ℕ} [NeZero q] [NeZero p]
local notation "Q" => ZMod q

variable {h : ℕ} [NeZero h]

variable {R n : ℕ}
local notation "Layout" => Fin n ↪ Fin R × Fin L

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (batch Builds pull)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit renaming word → bv

variable {w W : ℕ}

theorem position (hw : w*L ≤ W) (i : Fin L) (j : Fin w) : j.val + w*i.val < W := by
  have h := (Nat.mul_le_mul_left w i.isLt).trans hw
  rw [Nat.mul_succ] at h
  omega

omit [NeZero q] [NeZero p] in
theorem pick_bit (hp : p = 2^w) (hw : w*L ≤ W) (x : Q) (i : Fin L) (j : Fin w) :
    (bv W x).getLsbD (j.val + w*i.val) = (bv w (digit p i.val x)).getLsbD j.val := by
  simp only [bv,digit,BitVec.getLsbD_ofNat,ZMod.val_natCast,hp,Nat.testBit_mod_two_pow,
    ← pow_mul,Nat.testBit_div_two_pow,decide_eq_true j.isLt,decide_eq_true (position hw i j),
    Bool.true_and]

omit [NeZero q] [NeZero p] in
theorem cost (hp : p = 2^w) (hw : w*L ≤ W) (a : Layout) :
    Builds (batch q d R W) (pull (slice p a) (batch p d n w)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,c,j⟩,rfl⟩,rfl⟩
  refine ⟨(i,(a c).1,⟨j.val + w*(a c).2.val,position hw _ _⟩),?_⟩
  funext X
  cases i with
  | none => exact pick_bit hp hw (X.2 (a c).1) (a c).2 j
  | some r => exact pick_bit hp hw (X.1 r (a c).1) (a c).2 j

end

end FormalProof4FHE.LWE.GSWOneCircular.WordPacking
