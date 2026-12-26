import FormalProof4FHE.LWE.GSWOneCircularNativeExtendSamples
import FormalProof4FHE.LWE.GSWOneCircularNativeTransposeGame

/-! # Two ordinary LWE batches with transposed interior masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCoupled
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

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Pos" => Option (Fin n)
local notation "L" => (n+1)*m
local notation "Wide" => Matrix (Fin n) (Fin ((n+1)*m)) (ZMod q)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Batch" => BatchTranscript (ZMod q) n ((n+1)*m)
local notation "IID" => ProbComp.sampleIID ((n+1)*m)

/-- Group the samples into the top response and n further responses per column. -/
def index (n m : ℕ) : Option (Fin n) × Fin m ≃ Fin ((n+1)*m) :=
  (Equiv.prodCongr (finSuccEquiv n).symm (Equiv.refl _)).trans finProdFinEquiv

def value (Z : Raw) (p : Pos × Fin m) : Q := p.1.elim (Z.2 p.2) (fun i ↦ Z.1 i p.2)

def unwrap (z : Long) : Raw :=
  (Matrix.of (fun i c ↦ z (index n m (some i,c))),fun c ↦ z (index n m (none,c)))

def flat : Raw ≃ (Long) where
  toFun Z j := value Z ((index n m).symm j)
  invFun := unwrap
  left_inv Z := by simp [unwrap,value]; rfl
  right_inv z := by
    funext j
    obtain ⟨⟨a,c⟩,rfl⟩ := (index n m).surjective j
    cases a <;> simp [value,unwrap]

def entry (A : Mask) (T : Box) (i : Fin n) (p : Pos × Fin m) : Q :=
  p.1.elim (A i p.2) (fun j ↦ T j i p.2)

def unfoldMask (X : Wide) : Mask × (Box) :=
  (Matrix.of (fun i c ↦ X i (index n m (none,c))),
    fun j ↦ Matrix.of fun i c ↦ X i (index n m (some j,c)))

def layout : Mask × (Box) ≃ Wide where
  toFun X := Matrix.of fun i j ↦ entry X.1 X.2 i ((index n m).symm j)
  invFun := unfoldMask
  left_inv X := by simp [unfoldMask,entry]; rfl
  right_inv X := by
    ext i j
    obtain ⟨⟨a,c⟩,rfl⟩ := (index n m).surjective j
    cases a <;> simp [unfoldMask,entry]

def form (A : Mask) (T : Box) (s : K) : Raw := (times T s,binaryEmbed s ᵥ* A)

theorem linear (A : Mask) (T : Box) (s : K) (e : Long) :
    unwrap (binaryEmbed s ᵥ* layout (A,T) + e) = form A T s + unwrap e := by
  apply Prod.ext
  · ext i c
    simp [form,unwrap,vecMul,dotProduct,layout,entry,NativeTranspose.times]
  funext c
  simp [form,unwrap,vecMul,dotProduct,layout,entry]

/-- The interior on the second side is a public bijection of the first. -/
def mirror (E : Box) : (Box) ≃ (Box) where
  toFun T i := Matrix.of fun j c ↦ T j i c + E i j c
  invFun Y i := Matrix.of fun j c ↦ Y j i c - E j i c
  left_inv T := by funext i; ext j c; simp
  right_inv T := by funext i; ext j c; simp

theorem mirror_times (E T : Box) (s : K) :
    times (mirror E T) s = transposed T s + times E s := by
  ext i c
  simp [NativeTranspose.times,mirror,transposed,vecMul,dotProduct,mul_add,Finset.sum_add_distrib]

/-- First and second ordinary samples, grouped by columns. -/
def response (T : Box) (A : Mask) (s : K) (e : Long) : Batch :=
  (layout (A,T),binaryEmbed s ᵥ* layout (A,T) + e)

def simulated (E : Box) (B : Mask) (t : K) (f : Long) (X : Batch) : Batch :=
  response (mirror E (unfoldMask X.1).2) B t f

def recover (E : Box) (A : Mask) (v : Long) (Y : Batch) : Batch :=
  (layout (A,(mirror E).symm (unfoldMask Y.1).2),v)

theorem expose (A : Mask) (T : Box) : unfoldMask (layout (A,T)) = (A,T) :=
  layout.symm_apply_apply _

theorem simulated_eq (E T : Box) (A B : Mask) (s t : K) (e f : Long) :
    simulated E B t f (response T A s e) = response (mirror E T) B t f := by
  simp only [simulated,response,expose]

theorem recover_eq (E T : Box) (A B : Mask) (v z : Long) :
    recover E A v (layout (B,mirror E T),z) = (layout (A,T),v) := by
  simp only [recover,expose,Equiv.symm_apply_apply]

end

/-! ## Viewing one of the two batches as an ordinary challenge -/

section

variable {n m q : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Box" => Fin n → Matrix (Fin n) (Fin m) (ZMod q)
local notation "L" => (n+1)*m
local notation "Wide" => Matrix (Fin n) (Fin ((n+1)*m)) (ZMod q)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Batch" => BatchTranscript (ZMod q) n ((n+1)*m)
local notation "IID" => ProbComp.sampleIID ((n+1)*m)
variable [NeZero q]
local notation "Test" =>
  BatchTranscript (ZMod q) n ((n+1)*m) × BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
open Sketch (accept)

def first (E : Box) (D : Test) (B : Mask) (t : K) (f : Long) (X : Batch) :=
  D (X,simulated E B t f X)

def second (E : Box) (D : Test) (A : Mask) (v : Long) (Y : Batch) :=
  D (recover E A v Y,Y)

/-- Both masks are public. The top mask rows A and B are independent.
The remaining rows use T on one side and its shifted transpose on the other. -/
noncomputable def sample (χ : ProbComp Q) (E : Box) (D : Test) (s t : K) :=
  𝔼 B : Mask, expectation (IID χ) fun f ↦
    𝔼 T : Box, 𝔼 A : Mask, expectation (IID χ) fun e ↦
      accept (D (response T A s e,response (mirror E T) B t f))

noncomputable def intermediate (χ : ProbComp Q) (E : Box) (D : Test) (t : K) :=
  𝔼 B : Mask, expectation (IID χ) fun f ↦
    𝔼 T : Box, 𝔼 A : Mask, 𝔼 v : Long,
      accept (D ((layout (A,T),v),response (mirror E T) B t f))

noncomputable def uniform (E : Box) (D : Test) :=
  𝔼 A : Mask, 𝔼 v : Long, 𝔼 T : Box, 𝔼 B : Mask, 𝔼 z : Long,
    accept (D ((layout (A,T),v),(layout (B,mirror E T),z)))

theorem split_avg (J : Wide → ℝ) :
    (𝔼 X, J X) = 𝔼 T : Box, 𝔼 A : Mask, J (layout (A,T)) := by
  have h := Fintype.expect_equiv layout (fun p ↦ J (layout p)) J (fun _ ↦ rfl)
  rw [← h,NativePad.avg_prod,Finset.expect_comm]

theorem ordinary (χ : ProbComp Q) (F : Batch → ProbComp Bool) (s : K) :
    score (Tangent.Twin.fixed χ L s) F =
      𝔼 T : Box, 𝔼 A : Mask, expectation (IID χ) fun e ↦ accept (F (response T A s e)) := by
  simp only [score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [split_avg]
  rfl

theorem fair (F : Batch → ProbComp Bool) :
    score ($ᵗ Batch) F =
      𝔼 T : Box, 𝔼 A : Mask, 𝔼 v : Long, accept (F (layout (A,T),v)) := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [NativePad.avg_prod (X := Wide)]
  rw [split_avg]
  rfl

theorem sample_eq (χ : ProbComp Q) (E : Box) (D : Test) (s t : K) :
    sample χ E D s t =
      𝔼 B : Mask, expectation (IID χ) fun f ↦
        score (Tangent.Twin.fixed χ L s) (first E D B t f) := by
  simp only [ordinary,first,simulated_eq,sample]

theorem intermediate_first (χ : ProbComp Q) (E : Box) (D : Test) (t : K) :
    intermediate χ E D t =
      𝔼 B : Mask, expectation (IID χ) fun f ↦ score ($ᵗ Batch) (first E D B t f) := by
  simp only [intermediate,fair,first,simulated,expose]

theorem intermediate_second (χ : ProbComp Q) (E : Box) (D : Test) (t : K) :
    intermediate χ E D t =
      𝔼 A : Mask, 𝔼 v : Long, score (Tangent.Twin.fixed χ L t) (second E D A v) := by
  simp only [intermediate,HelperEntropy.exchange,ordinary]
  rw [NativeBias.swap_pairs]
  refine Finset.expect_congr rfl fun A _ ↦ Finset.expect_congr rfl fun v _ ↦ ?_
  rw [Finset.expect_comm]
  refine Fintype.expect_equiv (mirror E) _ _ fun T ↦ ?_
  simp only [second,response,recover_eq]

theorem uniform_eq (E : Box) (D : Test) :
    uniform E D = 𝔼 A : Mask, 𝔼 v : Long, score ($ᵗ Batch) (second E D A v) := by
  simp only [uniform,fair]
  refine Finset.expect_congr rfl fun A _ ↦ Finset.expect_congr rfl fun v _ ↦ ?_
  refine Fintype.expect_equiv (mirror E) _ _ fun T ↦ ?_
  simp only [second,recover_eq]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCoupled
