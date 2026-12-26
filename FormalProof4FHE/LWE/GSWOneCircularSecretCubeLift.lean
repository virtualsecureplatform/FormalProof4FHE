import FormalProof4FHE.LWE.GSWOneCircularRowSwapRelease
import FormalProof4FHE.LWE.GSWOneCircularHiddenSwapCriterion

/-! # Binary LWE for families of keys with affine phases -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretCube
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
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## Lifting a hidden binary secret along a family with affine phases -/

section

variable {n m u q w : ℕ}
local notation "Q" => ZMod q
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
/-- Each unknown coordinate is present at a designated row. Other
coordinates may repeat it or its complement. For every fixed mask
the complete phase, including the offset, must be affine. -/
structure Chart (n m u q : ℕ) where
  key : Bits u → Bits n
  shift : Bits u → Fin m → ZMod q
  slots : Fin u ↪ Fin n
  read : ∀ x i, key x (slots i) = x i
  translate : Matrix (Fin n) (Fin m) (ZMod q) → Matrix (Fin u) (Fin m) (ZMod q)
  center : Matrix (Fin n) (Fin m) (ZMod q) → Fin m → ZMod q
  law : ∀ A x, binaryEmbed (key x) ᵥ* A + shift x =
    center A + binaryEmbed x ᵥ* translate A

def deposit (e : Sel) (T : Block) : Mask :=
  fun i j ↦ (∑ a, Pi.single (e a) (T a j) : Fin n → Q) i

theorem entry (e : Sel) (T : Block) (a : Fin u) (j : Fin m) :
    deposit e T (e a) j = T a j := by
  rw [deposit,Finset.sum_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _),Pi.single_eq_same]
  intro b _ hb
  exact Pi.single_eq_of_ne (e.injective.ne (Ne.symm hb)) _

theorem outside (e : Sel) (T : Block) (i : Fin n) (hi : ∀ a, i ≠ e a) (j : Fin m) :
    deposit e T i j = 0 := by
  rw [deposit,Finset.sum_apply]
  exact Finset.sum_eq_zero fun a _ ↦ Pi.single_eq_of_ne (hi a) _

variable (C : Chart n m u q)

def fill (A : Mask) (T : Block) : Mask :=
  A + deposit C.slots (T - C.translate A)

def build (A : Mask) (Y : SmallBatch) : Raw :=
  (fill C A Y.1,Y.2 + C.center A)

def test (A : Mask) (F : Test) : SmallTest := F ∘ build C A

theorem effect (x : Tickets) (T : Block) :
    binaryEmbed (C.key x) ᵥ* deposit C.slots T = binaryEmbed x ᵥ* T := by
  funext j
  change binaryEmbed (C.key x) ⬝ᵥ (∑ a, Pi.single (C.slots a) (T a j) : Fin n → Q) =
    ∑ a, binaryEmbed x a * T a j
  simp only [dotProduct_sum,dotProduct_single,binaryEmbed,C.read]

theorem build_eq (A : Mask) (x : Tickets) (T : Block) (z : Body) :
    build C A (T,binaryEmbed x ᵥ* T + z) =
      (fill C A T,binaryEmbed (C.key x) ᵥ* fill C A T + z) + ((0,C.shift x) : Raw) := by
  simp only [build,Prod.mk_add_mk,add_zero]
  congr 1
  rw [fill,vecMul_add,effect,vecMul_sub]
  have he := C.law A x
  rw [show C.center A = binaryEmbed (C.key x) ᵥ* A + C.shift x -
    binaryEmbed x ᵥ* C.translate A by rw [he]; abel]
  abel

variable [NeZero q]

theorem uniform (J : (Mask) → ℝ) :
    (𝔼 A, 𝔼 T, J (fill C A T)) = 𝔼 A, J A := by
  have he (A : Mask) : (𝔼 T, J (fill C A T)) = 𝔼 T, J (A + deposit C.slots T) :=
    Fintype.expect_equiv (Equiv.subRight (C.translate A)) _ _ fun _ ↦ rfl
  simp only [he]
  rw [Finset.expect_comm]
  have ht (T : Block) : (𝔼 A, J (A + deposit C.slots T)) = 𝔼 A, J A :=
    Fintype.expect_equiv (Equiv.addRight (deposit C.slots T)) _ _ fun _ ↦ rfl
  simp only [ht,Finset.expect_const Finset.univ_nonempty]

local notation "fair" => ($ᵗ (BatchTranscript (ZMod q) n m))
local notation "smallFair" => ($ᵗ (BatchTranscript (ZMod q) u m))

theorem matched (χ : ProbComp Q) (x : Tickets) (F : Test) :
    (𝔼 A, score (Tangent.Twin.fixed χ m x) (test C A F)) =
      run χ (C.key x) (0,C.shift x) F := by
  simp only [score,run,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,test,
    Function.comp_apply,build_eq]
  exact uniform C (fun A ↦ expectation (IID χ)
    (fun z ↦ accept F ((A,binaryEmbed (C.key x) ᵥ* A + z) + ((0,C.shift x) : Raw))))

theorem independent (F : Test) :
    (𝔼 A, score smallFair (test C A F)) = score fair F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,test,Function.comp_apply,build]
  rw [WordSwap.mean_prod]
  refine Eq.trans ?_ (uniform C (fun A ↦ 𝔼 z, accept F (A,z)))
  apply Finset.expect_congr rfl
  intro A _
  rw [WordSwap.mean_prod]
  apply Finset.expect_congr rfl
  intro T _
  exact Fintype.expect_equiv (Equiv.addRight (C.center A)) _ _ fun _ ↦ rfl

end

/-! ## Uniform comparison compiled with one word addition per entry -/

section

variable {n m u q w : ℕ}
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Tickets" => Bits u
local notation "SmallBatch" => BatchTranscript (ZMod q) u m
local notation "gateSet" => batch q u m w
theorem build_size (hq : q = 2^w) (C : Chart n m u q) (A : Mask) :
    BatchSize gateSet w (build C A) (adder w) := by
  constructor
  · intro i j
    change Has gateSet w (fun Y ↦ fill C A Y.1 i j) _
    by_cases hi : ∃ a, i = C.slots a
    · obtain ⟨a,rfl⟩ := hi
      have he (Y : SmallBatch) : fill C A Y.1 (C.slots a) j =
          Y.1 a j + (A (C.slots a) j - C.translate A a j) := by
        rw [fill,Matrix.add_apply,entry,Matrix.sub_apply]
        abel
      simp only [he]
      exact (plus hq (input.mask a j) (constant _)).budget (by omega)
    simp only [fill,Matrix.add_apply,outside C.slots _ i (not_exists.mp hi),add_zero]
    exact (constant _).budget (Nat.zero_le _)
  intro j
  exact (plus hq (input.body j) (constant (C.center A j))).budget (by omega)

end

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Tickets" => Bits u
local notation "smallGate" => batch (modulus k) u (count k) (width k)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

local notation "Patch" => Chart (dimension k) (count k) u (modulus k)

theorem compile (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k))
    (C : Patch) (A : Mask) :
    Mixture smallGate (test C A (rawTest D)) ((queryPoly P).eval k) := by
  let G := fun Y ↦ save (build C A Y)
  have hp : pull G S = pull (build C A) (batch q N M W) := by
    unfold StoredParity.Circuit.wires stored pull G
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  obtain ⟨I,hI,p,F,ha,hb,hc,he⟩ := hd
  refine ⟨I,hI,p,fun i ↦ F i ∘ G,ha,hb,?_,fun _ ↦ he _⟩
  intro i
  have hg := (hc i).subst G
  rw [hp,show pull G {F i} = {F i ∘ G} from Set.image_singleton] at hg
  have hq : q = 2^W := by unfold modulus; rfl
  rw [IntervalCover.Circuit.Gates.Decode.query_eval]
  exact ((bundle (build_size hq C A)).series hg).budget (Nat.le_succ _)

/-- A short externally chosen label can select the circuit. The
bound is uniform over the family of secrets and the affine offsets. -/
theorem compare (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (C : Patch) (z : Tickets → Fin b) (D : Fin b → offer)
    (hd : ∀ a, Mixture S (D a) (P.eval k)) :
    (𝔼 x, |run (fresh k) (C.key x) (0,C.shift x) (rawTest (D (z x))) -
      score fair (rawTest (D (z x)))|) ≤ δ := by
  have ha := Finset.expect_le Finset.univ_nonempty fun A _ ↦
    hp z (fun a ↦ test C A (rawTest (D a))) (fun a ↦ compile k P (D a) (hd a) C A)
  rw [Finset.expect_comm] at ha
  refine le_trans (Finset.expect_le_expect ?_) ha
  intro x _
  rw [← matched C (fresh k) x,← independent C,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem compare_one (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ)
    (C : Patch) (D : offer) (hd : Mixture S D (P.eval k)) :
    (𝔼 x, |run (fresh k) (C.key x) (0,C.shift x) (rawTest D) - score fair (rawTest D)|) ≤ δ :=
  compare k P hp C (fun _ ↦ 0) (fun _ ↦ D) (fun _ ↦ hd)

end

end FormalProof4FHE.LWE.GSWOneCircular.SecretCube
