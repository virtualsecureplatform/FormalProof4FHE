import FormalProof4FHE.LWE.GSWOneCircularPhaseLinkSecurity

/-! # Alternating linear observations and the two error scales -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AlternatingHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open PrecisionGates (twoWidths twoWidths_fits)

open TableShift (phase)
open SplitSeed (judge)

/-! ## Noisy linear maps with one possible change to each alternating matrix -/

section

variable {p d : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "I" => Fin d
local notation "C" => Triangle.Index d
local notation "Square" => Matrix (Fin d) (Fin d) (ZMod p)
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
variable (a : ℕ) (o : Oriented.Plan d) (T : Triangle.Index d → Matrix (Fin d) (Fin d) (ZMod p)) (s : Bits d)
    (e : Recycle.Table (Recycle.Vec p d) (Nat.choose d 2))

/-- A single coefficient at one orientation of a pair. -/
def unit (c : C) : Square := Matrix.of fun i j ↦
  if i = Oriented.other o c ∧ j = Oriented.owner o c then 1 else 0

def matrix (tag : Bool) (c : C) : Square :=
  T c - (T c)ᵀ + if tag then ((2 : ZMod p)^a) • unit (p := p) o c else 0

def answer (tag : Bool) : Mask :=
  fun c ↦ (matrix a o T tag c) *ᵥ (bits s) + e c

def hint (tag : Bool) : Tri := (rows (answer a o T s e tag), 0)

omit [NeZero p] in
theorem unit_response (c : C) :
    (unit (p := p) o c) *ᵥ (bits s) = MaskLift.linear s o c := by
  funext i
  simp only [mulVec,dotProduct,unit,of_apply,ite_mul,one_mul,zero_mul,MaskLift.linear]
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h]

omit [NeZero p] in
theorem increment : answer a o T s e true =
    MaskLift.add a (answer a o T s e false) (MaskLift.linear s o) := by
  funext c
  simp only [answer,matrix,ite_true,Bool.false_eq_true,ite_false,add_zero,add_mulVec,
    smul_mulVec,unit_response,MaskLift.add,Pi.add_apply,Pi.smul_apply]
  abel

omit [NeZero p] in
theorem alternating (x : I → P) (A : Square) : x ⬝ᵥ ((A - Aᵀ) *ᵥ x) = 0 := by
  rw [sub_mulVec,dotProduct_sub,mulVec_transpose,dotProduct_mulVec,dotProduct_comm,sub_self]

omit [NeZero p] in
theorem strip :
    (bits s) ᵥ* rows (answer a o T s e false) = (bits s) ᵥ* rows e := by
  funext c
  change (bits s) ⬝ᵥ (answer a o T s e false c) = (bits s) ⬝ᵥ (e c)
  simp only [answer,matrix,Bool.false_eq_true,ite_false,add_zero,dotProduct_add,
    alternating,zero_add]

omit [NeZero p] in
theorem ordinary :
    phase s (hint a o T s e false) = phase s (rows e,0) := by
  simp only [TableShift.phase,hint,strip]

omit [NeZero p] in
theorem tagged :
    phase s (hint a o T s e true) =
      -((bits s) ᵥ* rows e) + Triangle.signal a s := by
  have h := MaskLift.extend a s (answer a o T s e false) _ (MaskLift.linear_fits s o)
  rw [← increment,strip] at h
  simp only [TableShift.phase,hint,zero_sub]
  rw [← h,neg_add]
  abel

end

/-! ## A separate error allowance for the correction vectors -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "G" => Restriction.internal e g pub
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "mag" => LatticeCrypto.centeredRepr

/-- The error in a vector response can accumulate once per secret coordinate.
The low table still uses the ordinary narrow bound. -/
theorem compare (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hg : g.base = 2)
    (R t B C : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*C) ≤ 2^a)
    (F : Funs) (A : Mask) (s : Bits d) (f z : Body) (Z : Tri)
    (hf : ∀ i, (mag (f i)).natAbs ≤ B) (hz : ∀ i, (mag (z i)).natAbs ≤ C)
    (he : TableShift.phase s Z = z + Triangle.signal b s) :
    |Pr[= true | SplitSeed.applyTo e g pub a l u v R t F
        (TableSeed.entry b A s f false) Z].toReal -
      score (BareTriangle.output e g pub R t s true) F| ≤
      (loss R t (NativeResize.movement d N u B) + TableSeed.realCost v M A) +
        loss R t (2^a) := by
  simp only [TableSeed.entry,Bool.false_eq_true,ite_false,add_zero]
  refine (abs_sub_le _ _ _).trans (add_le_add (SplitSeed.base e g pub a hp hq R t B F A s f hf Z) ?_)
  let U := encode (binaryEmbed s) (0 : Mask) (z + Triangle.signal b s)
  have hu : TableShift.phase s Z = TableShift.phase s U := by
    rw [he]
    simp [U,TableShift.phase,encode,Recycle.batch,show rows (0 : Mask) = 0 by ext; rfl]
  rw [PhaseLink.erase e g pub a hl,hu,← PhaseLink.erase e g pub a hl]
  unfold U NativeTriangle.correction BareTriangle.output
  rw [NativeTriangle.raise_source hl s ha,ite_eq_left rfl]
  refine NativeTriangle.compiled_bound K G R t F s _ (2^a) ?_
  apply Core.compile_bound _ _ _ _ _ _ _ _ hg hs
  exact fun i ↦ (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hz i))

end

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "a" => cutoff k
local notation "ok" => atRoot k ≤ k
local notation "Keys" => Bits (m.len k)

local notation "l" => HelperEntropy.padding k
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)

local notation "mag" => LatticeCrypto.centeredRepr

theorem scales_high (hk : ok) (j : Fin (native k).levels) :
    2^(j.val-a) * (l*2^idx) ≤ 2^a := by
  have hw := (bits_fit k hk).2.2
  have hv : 4*scale k + idx ≤ width idx := by
    unfold width scale
    nlinarith [Mini.Remix.square_bound k]
  have hj : j.val < width k := j.isLt
  change 2^(j.val-(width k-2*scale k)) * (2^(width k-width idx)*2^idx) ≤
    2^(width k-2*scale k)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room (m : DimFamily) :
    ∀ᶠ i in atTop, m.len i * narrowPrecision (atRoot i) ≤ 2^(atRoot i) := by
  have hw := Mini.Remix.grows.eventually
    (eventually_polynomial_lt (2 * Polynomial.X^10 * (Polynomial.X+1)^4))
  filter_upwards [hw] with i hi
  have hn : m.len i ≤ 2 * (atRoot i)^10 := by
    refine (m.upper i).trans ?_
    rw [dim_formula,show 10 = 2*5 by decide,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := Mini.Remix.square_bound i; omega) _)
  refine (Nat.mul_le_mul_right _ hn).trans ?_
  simpa [narrowPrecision,scale] using hi.le

theorem residual (s : Keys) (e : Mask) {C : ℕ}
    (he : ∀ c i, (mag (e c i)).natAbs ≤ C) (hc : m.len k * C ≤ 2^idx) :
    ∀ c, (mag ((-(binaryEmbed s ᵥ* rows e)) c)).natAbs ≤ 2^idx := by
  intro c
  rw [Pi.neg_apply,LatticeCrypto.centeredRepr_natAbs_neg]
  exact (HelperEntropy.inner_bound s (rows e) C (fun i j ↦ he j i) c).trans hc

end

end FormalProof4FHE.LWE.GSWOneCircular.AlternatingHint
