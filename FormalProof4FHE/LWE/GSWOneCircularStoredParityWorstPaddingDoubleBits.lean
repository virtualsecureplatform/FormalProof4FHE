import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDoublePublic

/-! # Reading both digits of a noisy product in Boolean circuits -/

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

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "ww" => (w+w)
local notation "bitsOf" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

def systemWires : Signals (System k) :=
  (⋃ (p : Edge k) (i : Fin N), bitsOf ww (fun X : System k ↦ (X p).1 i)) ∪
    ⋃ p : Edge k, bitsOf ww (fun X : System k ↦ (X p).2)

theorem lower_gates {F : System k → T} (h : Has (systemWires k) ww F 0) :
    Has (systemWires k) w (lower k ∘ F) 0 := by
  refine h.series (n := 0) (.wires ?_)
  rintro _ ⟨d,rfl⟩
  have hd : d.val < ww := by omega
  refine ⟨⟨d.val,hd⟩,?_⟩
  funext X
  have he : lower k (F X) = (↑(F X).val : Z) :=
    (congrArg (lower k) (ZMod.natCast_zmod_val _)).symm.trans (map_natCast _ _)
  simp only [Function.comp_apply,word,BitVec.getLsbD_ofNat,decide_eq_true d.isLt,
    decide_eq_true hd,Bool.true_and,he,ZMod.val_natCast,show D = 2^w by rfl,
    Nat.testBit_mod_two_pow]

theorem upper_gates {F : System k → T} (h : Has (systemWires k) ww F 0) (u : Z) :
    Has (systemWires k) w (fun X ↦ upperDigit k ((u.val:T) * F X)) (scaleCost ww) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hm := times hq h (u.val:T)
  rw [zero_add] at hm
  refine (hm.series (n := 0) (.wires ?_)).budget (by rw [add_zero]; exact le_rfl)
  rintro _ ⟨d,rfl⟩
  have hd : d.val+w < ww := by omega
  refine ⟨⟨d.val+w,hd⟩,?_⟩
  funext X
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true d.isLt,decide_eq_true hd,Bool.true_and,
    upperDigit,ZMod.val_natCast,show D = 2^w by rfl,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]

theorem system_mask (p : Edge k) (i : Fin N) :
    Has (systemWires k) ww (fun X : System k ↦ (X p).1 i) 0 :=
  .wires (fun _ h ↦ Or.inl (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨i,h⟩⟩))

theorem system_body (p : Edge k) :
    Has (systemWires k) ww (fun X : System k ↦ (X p).2) 0 :=
  .wires (fun _ h ↦ Or.inr (Set.mem_iUnion.mpr ⟨p,h⟩))

theorem bottom_size (p : Picks k) :
    BatchSize (systemWires k) w (bottomBatch k p) 0 :=
  ⟨fun i j ↦ lower_gates k (system_mask k (p j) i),
   fun j ↦ lower_gates k (system_body k (p j))⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
