import FormalProof4FHE.LWE.GSWOneCircularShorterLWESecurity

/-! # Lifting a smaller binary LWE batch into the packed comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WiderRow
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (rows)
open TriangleCenter (yes)
open RecycleVariance (error)
open NativeBias (uniform_average)

open TriangleShuffle (reader masks)

open RadixDrift (assemble)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open NativeResize (discrepancy)

/-! ## Lifting a binary sample before a fixed mask translation -/

section

variable {q v t n m w l : ℕ} [NeZero q] [NeZero t] [NeZero v]
local notation "Big" => BatchTranscript (ZMod q) n m
local notation "Low" => BatchTranscript (ZMod t) n m
local notation "Large" => Restriction.Masks q n m
local notation "Tall" => Restriction.Masks v n m
local notation "Body" => Fin m → ZMod q
local notation "Small" => Fin m → ZMod v

def step (U : Large) (x : Low) (a : Tall) :=
  HelperEntropy.join q x.1 a - U

theorem drift (hq : q = t*v) (s : Bits n) (x : Low) (e : Small) {B : ℕ}
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B) (j : Fin m) :
    (LatticeCrypto.centeredRepr (discrepancy hq s x e j)).natAbs ≤ t + t*B + n*t := by
  rw [discrepancy,Pi.sub_apply]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      ((centeredRepr_natCast_natAbs_le _).trans (x.2 j).val_lt.le)
      ((HelperEntropy.high_bound hq _).trans (Nat.mul_le_mul_left _ (he j))))) ?_)
  exact HelperEntropy.inner_bound s _ t (fun i j ↦
    (centeredRepr_natCast_natAbs_le _).trans (x.1 i j).val_lt.le) j

omit [NeZero q] in
theorem phase (hq : q = t*v) (s : Bits n) (U : Large) (x : Low) (a : Tall) (e : Small) :
    let A := step U x a
    ((NativeResize.merge q x (a,binaryEmbed s ᵥ* a + e)).1-U,
      (NativeResize.merge q x (a,binaryEmbed s ᵥ* a + e)).2) =
      (A,binaryEmbed s ᵥ* A + (discrepancy hq s x e + binaryEmbed s ᵥ* U)) := by
  have ht : NativeResize.merge q x (a,binaryEmbed s ᵥ* a + e) =
      (HelperEntropy.join q x.1 a,binaryEmbed s ᵥ* HelperEntropy.join q x.1 a +
        discrepancy hq s x e) := by
    simpa only [Recycle.encode,Recycle.batch,Equiv.apply_symm_apply] using
      NativeResize.phase hq s x (rows.symm a) e
  dsimp only
  rw [ht]
  refine Prod.ext rfl ?_
  simp only [step,vecMul_sub]
  abel

theorem masks (hq : q = t*v) (U : Large) (f : Large → ℝ) :
    (𝔼 x : Low, 𝔼 a : Tall, f (step U x a)) = 𝔼 A : Large, f A := by
  have he := NativeResize.widen_uniform hq (0 : Body) (fun A : Big ↦ f (A.1-U))
  rw [NativePad.avg_prod (X := Large)] at he
  simp only [NativeResize.widen,NativeResize.merge,NativePad.avg_prod (X := Tall),
    Fintype.expect_const] at he
  exact he.trans (Fintype.expect_equiv (Equiv.subRight U) _ _ fun _ ↦ rfl)

end

/-! ## A lifted reader with a public mask translation -/

section

variable {q v t n m w l : ℕ} [NeZero q] [NeZero t] [NeZero v]
local notation "Y" => BatchTranscript (ZMod v) n m
local notation "X" => BatchTranscript (ZMod q) n m
local notation "Low" => BatchTranscript (ZMod t) n m
local notation "Probe" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Large" => Restriction.Masks q n m
local notation "Body" => Fin m → ZMod q

def reader (t : ℕ) [NeZero t] (U : Large) (F : Probe) (y : Y) : ProbComp Bool := do
  let x ← $ᵗ (BatchTranscript (ZMod t) n m)
  PrefixPrivacy.translate U F (NativeResize.merge q x y)

omit [NeZero q] [NeZero v] in
theorem wires (ht : t = 2^l) (hv : v = 2^w) (hq : q = t*v) (x : Low) :
    Builds (batch v n m w) (pull (NativeResize.merge q x) (batch q n m (l+w))) 0 := by
  have hh : BatchSize (batch v n m w) (l+w) (NativeResize.merge q x) 0 := by
    exact ⟨fun i j ↦ HelperEntropy.join_has ht hv hq (x.1 i j) (input.mask i j),
      fun j ↦ HelperEntropy.join_has ht hv hq (x.2 j) (input.body j)⟩
  simpa only [mul_zero] using bundle hh

omit [NeZero q] [NeZero v] in
theorem cost (ht : t = 2^l) (hv : v = 2^w) (hq : q = t*v)
    (U : Large) {F : Probe} {b : ℕ} (hf : Mixture (batch q n m (l+w)) F b) :
    Mixture (batch v n m w) (reader t U F) ((n+1)*m*(l+w)*adder (l+w)+b) := by
  have hp : q = 2^(l+w) := by rw [pow_add,← ht,← hv,hq]
  have hm : Mixture (batch q n m (l+w)) (PrefixPrivacy.translate U F)
      ((n+1)*m*(l+w)*adder (l+w)+b) := NativeCoupled.compose _ (PrefixPrivacy.builds hp U) hf
  refine OrderRank.choose_size ($ᵗ Low)
    (fun x ↦ PrefixPrivacy.translate U F ∘ NativeResize.merge q x) fun x ↦ ?_
  simpa only [zero_add,Function.comp_def] using NativeCoupled.compose _ (wires ht hv hq x) hm

theorem fair (hq : q = t*v) (U : Large) (F : Probe) :
    score ($ᵗ Y) (reader t U F) = score ($ᵗ X) F := by
  rw [← PrefixPrivacy.uniform U F]
  simp only [score,reader,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  have h := NativeResize.widen_uniform hq (0 : Body) (fun A ↦ yes (PrefixPrivacy.translate U F A))
  simp only [NativeResize.widen,add_zero,Prod.mk.eta] at h
  exact h

end

/-! ## Packing the lifted sample with bounded radix error -/

section

variable {q v t n m w l : ℕ} [NeZero q] [NeZero t] [NeZero v]
local notation "Low" => BatchTranscript (ZMod t) n m
local notation "Probe" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Large" => Restriction.Masks q n m
local notation "Tall" => Restriction.Masks v n m

omit [NeZero q] in
theorem evaluate (s : Bits n) (η : ProbComp (ZMod v)) (U : Large) (F : Probe) :
    score (Tangent.Twin.fixed η m s) (reader t U F) =
      expectation (ProbComp.sampleIID m η) fun e ↦ 𝔼 x : Low, 𝔼 a : Tall,
        yes (PrefixPrivacy.translate U F (NativeResize.merge q x (a,binaryEmbed s ᵥ* a + e))) := by
  simp only [score,Tangent.Twin.fixed,reader,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,HintExtract.commute]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  rw [Finset.expect_comm]
  rfl

variable {Q : ℕ} [NeZero Q]
local notation "Read" => ((Fin n → ZMod Q) × ZMod Q) → ProbComp Bool

theorem compare (hq : q = t*v) (hQ : Q = q^m) (r z : ℕ)
    (η : ProbComp (ZMod v)) {B : ℕ}
    (he : ∀ x ∈ support η, (LatticeCrypto.centeredRepr x).natAbs ≤ B)
    (s : Bits n) (U : Large) (F : Read) :
    |(𝔼 a, yes (RadixDrift.sample q m r z F
      (RadixDrift.equation s (assemble Q (binaryEmbed s ᵥ* U)) a))) -
      score (Tangent.Twin.fixed η m s) (reader t U (RadixDrift.simulate r z F))| ≤
      Reduction.loss m r z (n+(t+t*B+n*t)+1) := by
  rw [evaluate,← expectation_const (ProbComp.sampleIID m η)
    (𝔼 a, yes (RadixDrift.sample q m r z F
      (RadixDrift.equation s (assemble Q (binaryEmbed s ᵥ* U)) a)))]
  refine NativeBias.iid_average _ _ _ fun e hf ↦ ?_
  rw [← Fintype.expect_equiv (RadixDrift.uniformMasks hQ)
    (fun A ↦ yes (RadixDrift.sample q m r z F (RadixDrift.equation s
      (assemble Q (binaryEmbed s ᵥ* U)) (RadixDrift.vector Q A)))) _ (fun _ ↦ rfl),
    ← masks hq U]
  refine uniform_average _ _ fun x ↦ uniform_average _ _ fun a ↦ ?_
  unfold PrefixPrivacy.translate
  rw [phase hq]
  exact RadixDrift.fixed hQ r z s _ _ _ (drift hq s x e fun j ↦ he _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hf j)) F

end

end FormalProof4FHE.LWE.GSWOneCircular.WiderRow
