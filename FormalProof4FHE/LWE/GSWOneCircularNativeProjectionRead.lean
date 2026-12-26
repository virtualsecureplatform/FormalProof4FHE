import FormalProof4FHE.LWE.GSWOneCircularNativeCoupledGates

/-! # A public projection of the two linear LWE batches -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeProjection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open NativeExtend (medium)
open NativeTranspose (times transposed exchange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeCoupled (index unwrap mirror response layout unfoldMask form joint)
open NativeTranspose (gadget point signed gadget_mul)
open Sketch (accept)

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Wide" => Matrix (Fin n) (Fin ((n+1)*m)) (ZMod q)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "IID" => ProbComp.sampleIID ((n+1)*m)
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Inputs" =>
  BatchTranscript (ZMod q) n ((n+1)*m) × BatchTranscript (ZMod q) n ((n+1)*m)

/-- Subtract the top masks and take opposite differences in
the top and lower responses. -/
def read (H : Mask) (X : Inputs) : Raw :=
  ((unfoldMask X.1.1).1 - (unfoldMask X.2.1).1 - H +
    (unwrap X.2.2).1 - (unwrap X.1.2).1,
    (unwrap X.1.2).2 - (unwrap X.2.2).2)

def trial (χ : ProbComp Q) (H : Mask) (F : Test) (X : Inputs) : ProbComp Bool := do
  let η ← ProbComp.sampleIID m χ
  F (read H X + (0,η))

def perturb (s : K) (e f : Long) : Body :=
  (unwrap e).2 - (unwrap f).2 - binaryEmbed s ᵥ* ((unwrap f).1 - (unwrap e).1)

def increment (H B : Mask) (T : Box) (s : K) (e f : Long) : Mask :=
  -B - H + transposed T s - NativeTranspose.times T s + ((unwrap f).1 - (unwrap e).1)

def message (E : Box) (H : Mask) (s : K) : Raw :=
  (NativeTranspose.times E s,binaryEmbed s ᵥ* H)

theorem read_eq (E : Box) (H : Mask) (s : K) (A B : Mask) (T : Box)
    (e f : Long) (η : Body) :
    read H (response T A s e,response (mirror E T) B s f) + (0,η) =
      ((A + increment H B T s e f,
          binaryEmbed s ᵥ* (A + increment H B T s e f) + perturb s e f + η) : Raw) +
        message E H s := by
  apply Prod.ext
  · simp only [read,response,NativeCoupled.expose,NativeCoupled.linear,form,
      NativeCoupled.mirror_times,message,increment,Prod.fst_add]
    abel
  simp only [read,response,NativeCoupled.linear,form,message,increment,perturb,
    Prod.snd_add,vecMul_add,vecMul_sub,vecMul_neg,NativeTranspose.exchange]
  abel

def translate (A : Mask) (z η : Body) : Raw ≃ Raw where
  toFun Y := (A-Y.1,Y.2-z+η)
  invFun Y := (A-Y.1,Y.2-η+z)
  left_inv Y := by simp
  right_inv Y := by simp

theorem free (H : Mask) (X Y : Wide) (z : Long) (η : Body) (v : Long) :
    read H ((X,v),(Y,z)) + (0,η) =
      translate ((unfoldMask X).1-(unfoldMask Y).1-H+(unwrap z).1) (unwrap z).2 η (unwrap v) := by
  simp only [read,Prod.mk_add_mk,add_zero,translate,Equiv.coe_fn_mk]

variable [NeZero q]

theorem free_mean (χ : ProbComp Q) (H : Mask) (F : Test) (X Y : Wide) (z : Long) :
    (𝔼 v : Long, accept (trial χ H F ((X,v),(Y,z)))) = score ($ᵗ Raw) F := by
  simp only [trial,Sketch.accept,score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← HelperEntropy.exchange]
  refine Eq.trans ?_ (expectation_const (ProbComp.sampleIID m χ) _)
  refine congrArg (expectation _) (funext fun η ↦ ?_)
  simp only [free]
  exact Fintype.expect_equiv (NativeCoupled.flat.symm.trans
    (translate ((unfoldMask X).1-(unfoldMask Y).1-H+(unwrap z).1) (unwrap z).2 η)) _ _
      fun _ ↦ rfl

theorem fair (χ : ProbComp Q) (E : Box) (H : Mask) (F : Test) :
    NativeCoupled.uniform E (trial χ H F) = score ($ᵗ Raw) F := by
  unfold NativeCoupled.uniform
  have h (A : Mask) :
      (𝔼 v : Long, 𝔼 T : Box, 𝔼 B : Mask, 𝔼 z : Long,
        accept (trial χ H F ((layout (A,T),v),(layout (B,mirror E T),z)))) =
        score ($ᵗ Raw) F := by
    rw [Finset.expect_comm]
    conv_lhs => arg 2; ext T; rw [Finset.expect_comm]
    conv_lhs => arg 2; ext T; arg 2; ext B; rw [Finset.expect_comm]
    simp only [free_mean,Finset.expect_const Finset.univ_nonempty]
  simp only [h,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Smoothing the two noise vectors -/

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "IID" => ProbComp.sampleIID ((n+1)*m)
variable [NeZero q]
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "mag" => LatticeCrypto.centeredRepr
open FiniteProduct

def bound (n b : ℕ) := (b+b) + n*(b+b)

theorem perturb_le (s : K) (e f : Long) {b : ℕ}
    (he : ∀ i, (mag (e i)).natAbs ≤ b) (hf : ∀ i, (mag (f i)).natAbs ≤ b) (c : Fin m) :
    (mag (perturb s e f c)).natAbs ≤ bound n b := by
  simp only [perturb,Pi.sub_apply]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (he _) (hf _))
  apply HelperEntropy.inner_bound
  intro i j
  rw [Matrix.sub_apply]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hf _) (he _))

variable (R t : ℕ)
local notation "µ" => UniformInterval.sample q R t

theorem shift_mean (s : K) (F : Test) (Z : Raw) (v : Body) (D : Mask) {b : ℕ}
    (h : ∀ c, (mag (v c)).natAbs ≤ b) :
    |(𝔼 A : Mask, expectation (ProbComp.sampleIID m µ) fun η ↦
      accept (F ((A+D,binaryEmbed s ᵥ* (A+D)+v+η) + Z))) -
      NativePublic.run µ s Z F| ≤ Reduction.loss m R t b := by
  have hh (A : Mask) := Affine.Lossy.flood R t b (binaryEmbed s ᵥ* A) v h
    (fun y ↦ F ((A,y) + Z))
  rw [← NativeTranspose.shifted_eq]
  unfold NativeTranspose.shifted
  let J (A : Mask) := expectation (ProbComp.sampleIID m µ) fun η ↦
    accept (F ((A,binaryEmbed s ᵥ* A+v+η) + Z))
  have he : (𝔼 A, J (A+D)) = 𝔼 A, J A :=
    Fintype.expect_equiv (Equiv.addRight D) _ _ (fun _ ↦ rfl)
  change |(𝔼 A, J (A+D)) - _| ≤ _
  rw [he]
  apply uniform_average
  intro A
  have ha := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (hh A)
  simpa only [J,Sketch.accept,NativeParity.accept,PartialSearch.event] using! ha

theorem at_mask (E : Box) (H : Mask) (s : K) (T : Box) (B : Mask)
    (e f : Long) {b : ℕ} (he : ∀ i, (mag (e i)).natAbs ≤ b)
    (hf : ∀ i, (mag (f i)).natAbs ≤ b) (F : Test) :
    |(𝔼 A : Mask, accept (trial µ H F
      (response T A s e,response (mirror E T) B s f))) -
      NativePublic.run µ s (message E H s) F| ≤ Reduction.loss m R t (bound n b) := by
  simp only [trial,Sketch.accept,PartialSearch.event,read_eq]
  exact shift_mean R t s F (message E H s) _ _ (perturb_le s e f he hf)

theorem comparison (E : Box) (H : Mask) (s : K) (χ : ProbComp Q)
    {b : ℕ} (hb : ∀ x ∈ support χ, (mag x).natAbs ≤ b) (F : Test) :
    |NativeCoupled.sample χ E (trial µ H F) s s - NativePublic.run µ s (message E H s) F| ≤
      Reduction.loss m R t (bound n b) := by
  let S := NativePublic.run µ s (message E H s) F
  have hs (B : Mask) (T : Box) (f : Long) (hf : f ∈ support (IID χ)) :
      |(𝔼 A : Mask, expectation (IID χ) fun e ↦ accept (trial µ H F
        (response T A s e,response (mirror E T) B s f))) - S| ≤ Reduction.loss m R t (bound n b) := by
    rw [← HelperEntropy.exchange,← expectation_const (IID χ) S]
    exact iid_average _ _ _ fun e he ↦ at_mask R t E H s T B e f
      (fun j ↦ hb _ (mem_support_fin_mOfFn_apply _ _ _ he j))
      (fun j ↦ hb _ (mem_support_fin_mOfFn_apply _ _ _ hf j)) F
  unfold NativeCoupled.sample
  change |_ - S| ≤ _
  rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty S]
  refine uniform_average _ _ fun B ↦ ?_
  rw [← expectation_const (IID χ) S]
  refine iid_average _ _ _ fun f hf ↦ ?_
  rw [← Finset.expect_const (ι := Box) Finset.univ_nonempty S]
  exact uniform_average _ _ fun T ↦ hs B T f hf

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeProjection
