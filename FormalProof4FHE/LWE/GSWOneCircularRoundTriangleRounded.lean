import FormalProof4FHE.LWE.GSWOneCircularRoundTrianglePrecision

/-! # Rounded pair equations and their conditional score -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundTriangle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open GSWQuadraticPreimageGSW

open Mini.Remix (square_bound)
open NativeBias (uniform_average)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

/-! ## A mask and a deterministically rounded inner product per pair -/

section

abbrev Report (p y d : ℕ) := Matrix (Fin d) (Fin (d.choose 2)) (ZMod p) ×
  (Fin (d.choose 2) → ZMod y)

section

variable {q p u v h l z y n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v]
  [NeZero h] [NeZero l] [NeZero z] [NeZero y]
local notation "N" => Nat.choose d 2
local notation "P" => ZMod p
local notation "Z" => ZMod z
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "Top" => Fin (Nat.choose d 2) → ZMod y
local notation "Suffix" => Fin (Nat.choose d 2) → ZMod z
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Obs" => Report p y d

def truncate (z y : ℕ) (x : P) : ZMod y := ↑(x.val / z)

def report (z y t : ℕ) (s : Bits d) (A : Mask) (flag : Bool) : Report p y d :=
  (rows A, (truncate z y ∘ ((bits s) ᵥ* rows A)) +
    if flag then Triangle.signal t s else 0)

def fill (r : Suffix) (X : Obs) : Tri :=
  (X.1,fun i ↦ (r i).val + ((z*(X.2 i).val : ℕ) : P))

def offset (r : Suffix) (b : Body) : Body :=
  fun i ↦ ↑(r i).val - ↑((b i).val % z)

theorem bounded (r : Suffix) (b : Body) (i : Fin N) :
    (mag (offset r b i)).natAbs ≤ z := by
  have h : offset r b i = ((((r i).val : ℤ) - ((b i).val % z : ℕ) : ℤ) : P) := by
    simp only [offset,Int.cast_sub,Int.cast_natCast]
  rw [h]
  refine (centeredRepr_intCast_natAbs_le _).trans ?_
  have h₁ := (r i).val_lt
  have h₂ := Nat.mod_lt (b i).val (NeZero.pos z)
  omega

omit [NeZero z] in
theorem recover (hz : p = z*y) (x : P) :
    HelperEntropy.high hz (truncate z y x) = x - ↑(x.val % z) := by
  rw [truncate,NativeTriangle.high_nat,eq_sub_iff_add_eq,add_comm,← Nat.cast_add,
    Nat.mod_add_div,ZMod.natCast_zmod_val]

omit [NeZero z] in
theorem fill_report (hz : p = z*y) {t b : ℕ} (ht : 2^b = z*2^t)
    (s : Bits d) (A : Mask) (r : Suffix) (flag : Bool) :
    fill r (report z y t s A flag) =
      TableSeed.entry b A s (offset r ((bits s) ᵥ* rows A)) flag := by
  refine Prod.ext rfl ?_
  funext i
  have hs := congrFun (NativeTriangle.high_signal hz s ht) i
  simp only [Function.comp_apply] at hs
  change ((r i).val : P) + HelperEntropy.high hz
    (((truncate z y ∘ ((bits s) ᵥ* rows A)) +
      (if flag then Triangle.signal t s else 0 : Top)) i) = _
  cases flag <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,TableSeed.entry,encode,
      Recycle.batch,offset,Function.comp_apply,Pi.add_apply,Pi.zero_apply,map_add,hs,
      recover hz] <;> abel

theorem bijective (hz : p = z*y) :
    Function.Bijective (fun X : Obs × Suffix ↦ fill X.2 X.1) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro X
    refine ⟨((X.1,truncate z y ∘ X.2),fun j ↦ ↑(X.2 j).val),Prod.ext rfl ?_⟩
    funext i
    change ((((X.2 i).val : Z).val : ℕ) : P) + HelperEntropy.high hz
      (truncate z y (X.2 i)) = _
    rw [ZMod.val_natCast,recover hz,add_sub_cancel]
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  simp only [Fintype.card_fun,ZMod.card,mul_assoc,← mul_pow,mul_comm y z,hz]

theorem uniform (hz : p = z*y) (F : Tri → ℝ) :
    (𝔼 X : Obs, 𝔼 r : Suffix, F (fill r X)) = 𝔼 X, F X := by
  have h := Fintype.expect_equiv (Equiv.ofBijective _ (bijective (d := d) hz))
    (fun X ↦ F (fill X.2 X.1)) F (fun _ ↦ rfl)
  rwa [NativePad.avg_prod] at h

end

end

/-! ## Using the rounded values in the original fresh key experiment -/

section

variable {q p u v h l z y n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v]
  [NeZero h] [NeZero l] [NeZero z] [NeZero y]
local notation "N" => Nat.choose d 2
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Suffix" => Fin (Nat.choose d 2) → ZMod z
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "Obs" => Report p y d

local notation "F" => Report p y d → ProbComp Bool
local notation "G" => BatchTranscript (ZMod p) d (Nat.choose d 2) → ProbComp Bool

def source (p y z t d : ℕ) [NeZero p] [NeZero y] (flag : Bool) :
    ProbComp (Report p y d) := do
  let s ← $ᵗ Bits d
  let A ← $ᵗ Recycle.Table (Recycle.Vec p d) (d.choose 2)
  pure (report z y t s A flag)

def extend (z : ℕ) [NeZero z] (J : G) : F :=
  fun X ↦ ($ᵗ (Fin N → ZMod z)) >>= fun r ↦ J (fill r X)

theorem fair (hz : p = z*y) (J : G) : score ($ᵗ Obs) (extend z J) = score ($ᵗ Tri) J := by
  simp only [score,extend,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact uniform (d := d) hz (fun X ↦ Pr[= true | J X].toReal)

variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "M" => errorCount g n pub
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "W" => UniformInterval.sample q
local notation "test" => NativeTriangle.test u v
local notation "K" => NativeTriangle.correction e g pub a l

theorem real (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) (hz : p = z*y)
    {b t : ℕ} (ha : 2^a = l*2^b) (ht : 2^b = z*2^t) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R k : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*z) ≤ 2^a) (D : Funs) :
    |score (source p y z t d true) (extend z (test (W R k) K D)) -
      score (Core.block e g pub R k) D| ≤ NativeTriangle.realCost v u d M R k z a := by
  simp only [score,source,extend,Core.block,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun s ↦ ?_
  let base := expectation (Reduction.draw (Restriction.internal e g pub) R k s 0)
    fun x ↦ Pr[= true | D x].toReal
  let fee := fun A : Mask ↦ (loss R k (NativeResize.movement d N u z) +
    TableSeed.realCost v M A) + loss R k (2^a)
  let val := fun (A : Mask) (r : Suffix) ↦ Pr[= true |
    test (W R k) K D (fill r (report z y t s A true))].toReal
  have h (A : Mask) (r : Suffix) : |val A r - base| ≤ fee A := by
    unfold val
    rw [fill_report hz ht]
    have h₀ := TableSeed.point e g pub a hp hq hl ha hb hg R k z hs D A s _
      (bounded r ((bits s) ᵥ* rows A)) true
    simpa only [score,PartialSearch.event,BareTriangle.output,ite_true] using h₀
  have hi (A) : |(𝔼 r, val A r) - base| ≤ fee A := by
    rw [← Finset.expect_const (ι := Suffix) Finset.univ_nonempty base]
    exact uniform_average _ _ (h A)
  change |(𝔼 A, 𝔼 r, val A r) - base| ≤ _
  rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty base,← Finset.expect_sub_distrib]
  refine le_trans (Finset.abs_expect_le _ _) ((Finset.expect_le_expect
    fun A _ ↦ hi A).trans ?_)
  simp only [fee,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add (add_le_add le_rfl (TableSeed.mask_mean (n := d) (r := N) (m := M) hp)) le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundTriangle
