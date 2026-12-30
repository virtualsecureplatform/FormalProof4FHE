import FormalProof4FHE.LWE.GSWOneCircularLevelFreshSecurity
import FormalProof4FHE.LWE.GSWOneCircularBitScaleSecurity
import FormalProof4FHE.LWE.GSWOneCircularShiftSecretAction

/-! # The weak parity signal from an independent encrypted bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelBit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open FreeSet (aux)
open TriangleShuffle (masks)
open Parity (combine)
open FirstMask (draw)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (law)
open LevelMoment (moment)

open LevelAmplitude (parity)

open ShiftSecret (move)

/-! ## Changing the secret and masking the encrypted parity -/

section
variable (k z : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "χ" => UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "Tape" => Bits (aux k) × Bool

def tweak (i j : I) (U : T) (b : Bool) := BinaryGate.shift k i j (BitScale.encode k U) (b,false)

def prepare (i j : I) (U : T) (u : Tape) (X : Tr) :=
  move u.1 (X + tweak k i j U u.2)

def message (i j : I) (s : Ks) (b : Bool) := (s i ^^ s j) ^^ b

theorem flip (i j : I) (U : T) (s : Ks) (b : Bool) (A : As) (f : Ys) :
    draw s f A + tweak k i j U b =
      BitScale.input k U (message k i j s b) (draw s f (A + (tweak k i j U b).1)) := by
  unfold tweak
  rw [BinaryGate.apply k i j (BitScale.linear k U)]
  have he : BitScale.encode k U (BinaryGate.flip (b,false) (BinaryGate.bits k i j s)) =
      BitScale.message k U (message k i j s b) := by
    unfold BitScale.encode
    congr 1
    simp only [BinaryGate.flip,BinaryGate.bits,Equiv.coe_fn_mk,Bool.xor_false,message]
    rw [Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm b]
  simp only [BinaryGate.encrypt,BitScale.input,he]

theorem prepare_draw (i j : I) (U : T) (u : Tape) (s : Ks) (A : As) (f : Ys) :
    prepare k i j U u (draw s f A) =
      BitScale.input k U (message k i j s u.2) (draw (combine s u.1) f
        (ShiftSecret.rows u.1 (A + (tweak k i j U u.2).1))) := by
  rw [prepare,flip,← ShiftSecret.draw_eq]
  simp only [BitScale.input,move,add_sub_right_comm]

theorem fresh_input (i j : I) (U : T) (u : Tape) (s : Ks) (K : Tr → ℝ) :
    (expectation (fresh s) fun X ↦ K (prepare k i j U u X)) =
      expectation (fresh (combine s u.1)) fun X ↦ K (BitScale.input k U (message k i j s u.2) X) := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv ((Equiv.addRight (tweak k i j U u.2).1).trans
    (ShiftSecret.perm u.1)) _ _ fun A ↦ ?_
  exact congrArg (expectation (ProbComp.sampleIID n χ))
    (funext fun f ↦ congrArg K (prepare_draw k i j U u s A f))

def swapBit (b : Bool) : Equiv.Perm Bool where
  toFun x := b ^^ x
  invFun x := b ^^ x
  left_inv x := by simp
  right_inv x := by simp

noncomputable def experiment (U : T) (H : Ks → Bool → Tr → ℝ) :=
  𝔼 s : Ks, 𝔼 x : Bool, expectation (fresh s) (fun X ↦ H s x (BitScale.input k U x X))

theorem law (i j : I) (U : T) (s : Ks) (H : Ks → Bool → Tr → ℝ) :
    (expectation (fresh s) fun X ↦ 𝔼 u : Tape,
      H (combine s u.1) (message k i j s u.2) (prepare k i j U u X)) =
      experiment k U H := by
  rw [Mini.Remix.Roll.Wet.exchange,NativePad.avg_prod,experiment]
  refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun r ↦ ?_
  refine Fintype.expect_equiv (swapBit (s i ^^ s j)) _ _ fun b ↦ ?_
  exact fresh_input k i j U (r,b) s (H (combine s r) (message k i j s b))

end

/-! ## Restoring the original secret in the output row -/

section
variable (k z : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "Tape" => Bits (aux k) × Bool

def restore (r : Ks) (Y : Row) : Row :=
  (fun i ↦ SignedError.act (r i) (Y.1 i),Y.2 - binaryEmbed r ⬝ᵥ Y.1)

def signed (u : Tape) (Y : Row) : Row :=
  if u.2 then -restore k u.1 Y else restore k u.1 Y

def compile (i j : I) (U : T) (u : Tape) (V : Map) (X : Tr) :=
  signed k u (V (prepare k i j U u X))

theorem phase_restore (r s : Ks) (Y : Row) :
    φ s (restore k r Y) = φ (combine s r) Y := by
  have he : binaryEmbed s ⬝ᵥ (fun i ↦ SignedError.act (r i) (Y.1 i)) =
      binaryEmbed (combine s r) ⬝ᵥ Y.1 - binaryEmbed r ⬝ᵥ Y.1 := by
    rw [dotProduct,dotProduct,dotProduct,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hs : s i <;> cases hr : r i <;>
      simp [SignedError.act,binaryEmbed,Parity.combine,hs,hr]
  rw [BinaryGate.phase,restore,BinaryGate.phase]
  dsimp only
  rw [he]
  abel

theorem phase_signed (u : Tape) (s : Ks) (Y : Row) :
    φ s (signed k u Y) = if u.2 then -φ (combine s u.1) Y else φ (combine s u.1) Y := by
  rw [← phase_restore,signed]
  split
  · simp only [BinaryGate.phase,Prod.snd_neg,Prod.fst_neg,dotProduct_neg]
    abel
  rfl

end

section
variable (k z : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))
local notation "Tape" => Bits (aux k) × Bool

variable {A : Type} (μ : ProbComp A)
  (f : Bits (aux k) → Bool → IntervalTriangle.Table k → A → ℤ)

def coins : ProbComp (Tape × A) := do
  let u ← $ᵗ Tape
  let a ← μ
  return (u,a)

def lift (i j : I) (U : T) (x : Ω) (a : Tape × A) : ℤ :=
  let v := f (combine x.1 a.1.1) (message k i j x.1 a.1.2) (prepare k i j U a.1 x.2) a.2
  if a.1.2 then -v else v

theorem lifted (i j : I) (U : T) (V : A → Map)
    (hf : ∀ s b X a, φ s (V a X) = (f s b X a:R)) (x : Ω) (a : Tape × A) :
    φ x.1 (compile k i j U a.1 (V a.2) x.2) = (lift k f i j U x a:R) := by
  rw [compile,phase_signed,hf _ (message k i j x.1 a.1.2)]
  unfold lift
  split <;> simp

theorem bounded (i j : I) (U : T)
    (hf : ∀ s b X a, |(f s b X a:ℝ)| ≤ (p:ℝ)) :
    LevelFresh.Bounded k (lift k f i j U) := by
  intro x a
  simp only [lift]
  split <;> simpa only [Int.cast_neg,abs_neg] using hf (combine x.1 a.1.1)
    (message k i j x.1 a.1.2) (prepare k i j U a.1 x.2) a.2

end

/-! ## Signed mean and second moment after changing both masks -/

section
variable (k z : ℕ)
local notation "Ks" => Bits (aux k)
local notation "I" => Fin (aux k)
local notation "T" => Finset (Fin (Nat.choose (aux k) 2))

variable {A : Type} [Fintype A] (μ : ProbComp A)
  (f : Bits (aux k) → Bool → IntervalTriangle.Table k → A → ℤ)

noncomputable def signal (U : T) :=
  experiment k U fun s b X ↦ expectation μ fun a ↦ (LevelAmplitude.sign b:ℝ)*(f s b X a:ℝ)

noncomputable def energy (U : T) :=
  experiment k U fun s b X ↦ expectation μ fun a ↦ (f s b X a:ℝ)^2

theorem orient (i j : I) (s : Ks) (b : Bool) (t : ℤ) :
    ((if b then -t else t : ℤ):ℝ) =
      (parity k i j s:ℝ)*((LevelAmplitude.sign (message k i j s b):ℝ)*(t:ℝ)) := by
  cases hi : s i <;> cases hj : s j <;> cases b <;>
    simp [parity,LevelAmplitude.sign,message,hi,hj]

theorem mean (i j : I) (U : T) (s : Ks) :
    LevelFresh.mean k (coins k μ) (lift k f i j U) s =
      (parity k i j s:ℝ)*signal k μ f U := by
  unfold signal
  rw [← law k i j U s,← expectation_const_mul]
  simp only [LevelFresh.mean,coins,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Finset.mul_expect,← expectation_const_mul,lift,orient k i j s]

theorem second (i j : I) (U : T) (s : Ks) :
    LevelFresh.second k (coins k μ) (lift k f i j U) s = energy k μ f U := by
  have hh (b : Bool) (v : ℤ) : ((if b then -v else v : ℤ):ℝ)^2 = (v:ℝ)^2 := by
    cases b <;> simp
  unfold energy
  rw [← law k i j U s]
  simp only [LevelFresh.second,coins,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,lift,hh]

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelBit
