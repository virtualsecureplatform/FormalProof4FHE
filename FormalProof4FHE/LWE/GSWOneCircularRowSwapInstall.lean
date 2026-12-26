import FormalProof4FHE.LWE.GSWOneCircularWordSwapRelease
import FormalProof4FHE.LWE.GSWOneCircularNativeScaleSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeAuxSplice

/-! # One order bit for all columns of a mask row -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowSwap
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open WordSwap (Apart side opposite)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## A single order bit across a pair of mask rows -/

section

variable {n m u q r b k w : ℕ}
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Sel" => Fin u ↪ Fin n
local notation "Tickets" => Bits u
local notation "Block" => Matrix (Fin u) (Fin m) (ZMod q)

variable {l : ℕ}

def place (e f : Sel) (A : Mask) (T : Block) (x : Tickets) : Mask :=
  fun i j ↦ WordSwap.install j e f 0 A (fun a ↦ T a j) x i j

theorem first (e f : Sel) (h : Apart e f) (A : Mask) (T : Block)
    (x : Tickets) (i : Fin u) (j : Pos) :
    place e f A T x (e i) j = A (e i) j + (if x i then T i j else 0) :=
  WordSwap.at_first j e f h 0 A (fun a ↦ T a j) x i

theorem second (e f : Sel) (h : Apart e f) (A : Mask) (T : Block)
    (x : Tickets) (i : Fin u) (j : Pos) :
    place e f A T x (f i) j = A (e i) j + (if x i then 0 else T i j) := by
  simpa only [Matrix.zero_apply,add_zero,sub_zero] using!
    WordSwap.at_second j e f h (0 : Mask) A (fun a ↦ T a j) x i

theorem other (e f : Sel) (A : Mask) (T : Block) (x : Tickets)
    (i : Fin n) (hi : ∀ a, i ≠ e a ∧ i ≠ f a) (j : Pos) :
    place e f A T x i j = A i j :=
  WordSwap.stationary j e f 0 A (fun a ↦ T a j) x i j (fun a _ ↦ hi a)

def change (e f : Sel) (x : Tickets) (z : (Mask) × (Block)) : (Mask) × (Block) :=
  (place e f z.1 z.2 x,fun i j ↦ z.1 (f i) j)

theorem inject (e f : Sel) (h : Apart e f) (x : Tickets) :
    Function.Injective (change (m := m) (q := q) e f x) := by
  rintro ⟨A,T⟩ ⟨B,U⟩ he
  obtain ⟨hm,hk⟩ := Prod.mk.inj he
  have read (i : Fin u) (j : Pos) : A (e i) j = B (e i) j ∧ T i j = U i j := by
    have ha := congrArg (fun M ↦ M (e i) j) hm
    have hb := congrArg (fun M ↦ M (f i) j) hm
    simp only [first e f h,second e f h] at ha hb
    cases hx : x i <;> simp [hx] at ha hb <;> simp_all only [add_right_inj,and_self]
  refine Prod.ext ?_ (Matrix.ext fun i j ↦ (read i j).2)
  apply Matrix.ext
  intro i j
  by_cases hi : ∃ a, i = e a
  · obtain ⟨a,rfl⟩ := hi
    exact (read a j).1
  by_cases ht : ∃ a, i = f a
  · obtain ⟨a,rfl⟩ := ht
    exact congrArg (fun M ↦ M a j) hk
  have hh (a) := And.intro (not_exists.mp hi a) (not_exists.mp ht a)
  simpa only [other e f _ _ x i hh] using congrArg (fun M ↦ M i j) hm

theorem uniform [NeZero q] (e f : Sel) (h : Apart e f) (x : Tickets) (J : (Mask) → ℝ) :
    (𝔼 A, 𝔼 T, J (place e f A T x)) = 𝔼 A, J A := by
  have hi := inject (m := m) (q := q) e f h x
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  have he := Fintype.expect_equiv p (fun a ↦ J (place e f a.1 a.2 x))
    (fun a ↦ J a.1) (fun _ ↦ rfl)
  rw [WordSwap.mean_prod,WordSwap.mean_prod] at he
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

theorem effect (s : K) (e f : Sel)
    (he : ∀ i, s (e i) = true) (hf : ∀ i, s (f i) = false)
    (A : Mask) (T : Block) (x : Tickets) :
    binaryEmbed s ᵥ* place e f A T x = binaryEmbed s ᵥ* A + binaryEmbed x ᵥ* T := by
  funext j
  change (binaryEmbed s ᵥ* WordSwap.install j e f 0 A (fun a ↦ T a j) x) j = _
  simp only [WordSwap.install,vecMul_add,NativeWord.image s e he,WordSwap.inactive s f hf,
    Pi.add_apply,Pi.single_eq_same]
  simp [binarySubsetSum,vecMul,dotProduct,binaryEmbed,ite_mul]

end

/-! ## The two laws for a block of ordered pairs -/

section

variable {n m u q r b k w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
local notation "Tickets" => Bits u
local notation "Block" => Matrix (Fin u) (Fin m) (ZMod q)
local notation "SmallBatch" => BatchTranscript (ZMod q) u m
local notation "SmallTest" => BatchTranscript (ZMod q) u m → ProbComp Bool
local notation "IID" => ProbComp.sampleIID m

variable {l : ℕ}

def pack (s : K) (e f : Sel) (A : Mask) (v : Body) (x : Tickets) (Y : SmallBatch) : Raw :=
  (place e f A Y.1 x,Y.2 + (binaryEmbed s ᵥ* A + v))

def test (s : K) (e f : Sel) (A : Mask) (v : Body) (x : Tickets) (F : Test) : SmallTest :=
  F ∘ pack s e f A v x

theorem pack_eq (s : K) (e f : Sel)
    (he : ∀ i, s (e i) = true) (hf : ∀ i, s (f i) = false)
    (A : Mask) (v : Body) (x : Tickets) (T : Block) (z : Body) :
    pack s e f A v x (T,binaryEmbed x ᵥ* T + z) =
      ((place e f A T x,binaryEmbed s ᵥ* place e f A T x + z) + ((0,v) : Raw)) := by
  simp only [pack,Prod.mk_add_mk,add_zero,effect s e f he hf]
  congr 1
  abel

variable [NeZero q]
local notation "fair" => ($ᵗ (BatchTranscript (ZMod q) n m))
local notation "smallFair" => ($ᵗ (BatchTranscript (ZMod q) u m))

theorem matched (χ : ProbComp Q) (s : K) (e f : Sel) (h : Apart e f)
    (he : ∀ i, s (e i) = true) (hf : ∀ i, s (f i) = false)
    (v : Body) (x : Tickets) (F : Test) :
    (𝔼 A, score (Tangent.Twin.fixed χ m x) (test s e f A v x F)) = run χ s (0,v) F := by
  simp only [score,run,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,test,
    Function.comp_apply,pack_eq s e f he hf]
  exact uniform e f h x (fun A ↦ expectation (IID χ)
    (fun z ↦ accept F ((A,binaryEmbed s ᵥ* A + z) + ((0,v) : Raw))))

theorem independent (s : K) (e f : Sel) (h : Apart e f)
    (v : Body) (x : Tickets) (F : Test) :
    (𝔼 A, score smallFair (test s e f A v x F)) = score fair F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,test,Function.comp_apply,pack]
  rw [WordSwap.mean_prod]
  refine Eq.trans ?_ (uniform e f h x (fun A ↦ 𝔼 z, accept F (A,z)))
  apply Finset.expect_congr rfl
  intro A _
  rw [WordSwap.mean_prod]
  apply Finset.expect_congr rfl
  intro T _
  exact Fintype.expect_equiv (Equiv.addRight (binaryEmbed s ᵥ* A + v)) _ _ fun _ ↦ rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.RowSwap
