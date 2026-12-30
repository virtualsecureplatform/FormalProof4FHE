import FormalProof4FHE.LWE.GSWOneCircularLevelCopiesSecurity

/-! # Fresh encryption with arbitrary affine encodings of two uniform bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelGate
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
open Parity (combine)
open FirstMask (draw)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (phase law)

open UniversalShuffle (integrate)

open LevelAmplitude (parity)

open ShiftSecret (move)

open BinaryGate (bits flip encrypt shift)
open LevelBit (signed)

/-! ## Affine batch messages on an independent uniform pair -/

section
variable (k z m : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "χ" => UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Pair" => Bool × Bool
local notation "Pad" => Bits (aux k) × Bool × Bool
local notation "Inputs" => (Bool × Bool) →
  Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

def prepare (i j : I) (L : Inputs) (u : Pad) (X : Tr) :=
  move u.1 (X + shift k i j L u.2)

def pair (i j : I) (s : Ks) (a : Pair) := flip a (bits k i j s)

theorem draw_eq (i j : I) {L : Inputs} (hl : BinaryGate.Linear k L)
    (u : Pad) (s : Ks) (A : As) (f : Ys) :
    prepare k i j L u (draw s f A) =
      encrypt k L (pair k i j s u.2) (draw (combine s u.1) f
        (ShiftSecret.rows u.1 (A + (shift k i j L u.2).1))) := by
  rw [prepare,BinaryGate.apply k i j hl,← ShiftSecret.draw_eq]
  simp only [pair,encrypt,move,add_sub_right_comm]

theorem fresh_input (i j : I) {L : Inputs} (hl : BinaryGate.Linear k L)
    (u : Pad) (s : Ks) (K : Tr → ℝ) :
    (expectation (fresh s) fun X ↦ K (prepare k i j L u X)) =
      expectation (fresh (combine s u.1)) fun X ↦ K (encrypt k L (pair k i j s u.2) X) := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv ((Equiv.addRight (shift k i j L u.2).1).trans
    (ShiftSecret.perm u.1)) _ _ fun A ↦ ?_
  exact congrArg (expectation (ProbComp.sampleIID n χ))
    (funext fun f ↦ congrArg K (draw_eq k i j hl u s A f))

noncomputable def experiment (L : Inputs) (H : Ks → Pair → Tr → ℝ) :=
  𝔼 s : Ks, 𝔼 x : Pair, expectation (fresh s) (fun X ↦ H s x (encrypt k L x X))

theorem law (i j : I) {L : Inputs} (hl : BinaryGate.Linear k L) (s : Ks)
    (H : Ks → Pair → Tr → ℝ) :
    (expectation (fresh s) fun X ↦ 𝔼 u : Pad,
      H (combine s u.1) (pair k i j s u.2) (prepare k i j L u X)) =
      experiment k L H := by
  rw [Mini.Remix.Roll.Wet.exchange,NativePad.avg_prod,experiment]
  refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun r ↦ ?_
  refine Fintype.expect_equiv (flip (bits k i j s)) _ _ fun b ↦ ?_
  rw [BinaryGate.commute (bits k i j s)]
  exact fresh_input k i j hl (r,b) s (H (combine s r) (pair k i j s b))

end

/-! ## The parity coefficient of a returned phase on two bits -/

section
variable (k z m : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => Bits (aux k) × IntervalTriangle.Table k
local notation "φ" => BinaryGate.phase k
local notation "P₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "Pair" => Bool × Bool
local notation "Pad" => Bits (aux k) × Bool × Bool
local notation "Inputs" => (Bool × Bool) →
  Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Fn" => Bits (aux k) → (Bool × Bool) → IntervalTriangle.Table k → ℤ

def odd (a : Pair) := a.1 ^^ a.2

def compile (i j : I) (L : Inputs) (u : Pad) (V : Map) (X : Tr) :=
  signed k (u.1,odd u.2) (V (prepare k i j L u X))

def lift (i j : I) (L : Inputs) (f : Fn) (x : Ω) (a : Pad) : ℤ :=
  let v := f (combine x.1 a.1) (pair k i j x.1 a.2) (prepare k i j L a x.2)
  if odd a.2 then -v else v

theorem lifted (i j : I) (L : Inputs) (f : Fn) (V : Map)
    (hf : ∀ s b X, φ s (V X) = (f s b X:R)) (x : Ω) (a : Pad) :
    φ x.1 (compile k i j L a V x.2) = (lift k i j L f x a:R) := by
  rw [compile,LevelBit.phase_signed,hf _ (pair k i j x.1 a.2)]
  simp only [lift]
  split <;> simp

theorem bounded (i j : I) (L : Inputs) (f : Fn)
    (hf : ∀ s b X, |(f s b X:ℝ)| ≤ P₀) :
    LevelFresh.Bounded k (lift k i j L f) := by
  intro x a
  simp only [lift]
  split <;> simpa only [Int.cast_neg,abs_neg] using hf (combine x.1 a.1)
    (pair k i j x.1 a.2) (prepare k i j L a x.2)

noncomputable def signal (L : Inputs) (f : Fn) :=
  experiment k L fun s b X ↦ (LevelAmplitude.sign (odd b):ℝ)*(f s b X:ℝ)

noncomputable def energy (L : Inputs) (f : Fn) :=
  experiment k L fun s b X ↦ (f s b X:ℝ)^2

theorem orient (i j : I) (s : Ks) (b : Pair) (t : ℤ) :
    ((if odd b then -t else t : ℤ):ℝ) =
      (parity k i j s:ℝ)*((LevelAmplitude.sign (odd (pair k i j s b)):ℝ)*(t:ℝ)) := by
  rcases b with ⟨x,y⟩
  cases hi : s i <;> cases hj : s j <;> cases x <;> cases y <;>
    simp [parity,LevelAmplitude.sign,pair,odd,BinaryGate.flip,BinaryGate.bits,hi,hj]

theorem mean (i j : I) {L : Inputs} (hl : BinaryGate.Linear k L) (f : Fn) (s : Ks) :
    LevelFresh.mean k ($ᵗ Pad) (lift k i j L f) s =
      (parity k i j s:ℝ)*signal k L f := by
  unfold signal
  rw [← law k i j hl s,← expectation_const_mul]
  simp only [LevelFresh.mean,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,Finset.mul_expect,lift,orient k i j s]

theorem second (i j : I) {L : Inputs} (hl : BinaryGate.Linear k L) (f : Fn) (s : Ks) :
    LevelFresh.second k ($ᵗ Pad) (lift k i j L f) s = energy k L f := by
  have hh (b : Bool) (v : ℤ) : ((if b then -v else v : ℤ):ℝ)^2 = (v:ℝ)^2 := by
    cases b <;> simp
  unfold energy
  rw [← law k i j hl s]
  simp only [LevelFresh.second,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,lift,hh]

theorem signal_sq (L : Inputs) (f : Fn) : (signal k L f)^2 ≤ energy k L f := by
  unfold signal energy experiment
  refine (Tangent.mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  refine (Tangent.mean_square _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  refine (NativeOrbit.mean_square _ _).trans (integrate _ fun X ↦ ?_)
  cases odd b <;> simp [LevelAmplitude.sign]

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelGate
