import FormalProof4FHE.LWE.GSWOneCircularNativeTableBaseline

/-! # A fresh sample with genuine products on a graph with a small vertex cover -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTable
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
open Recycle (rows encode mix recycle pack)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open NativeTriangle (DimFamily dim)
open NativeColumn (Tests Inputs chosen)

/-! ## Writing the comparison as a phase function -/

section

variable {n q : ℕ} [NeZero q]
local notation "N" => n.choose 2
local notation "Pos" => Triangle.Index n
local notation "Keys" => Bits n
local notation "Q" => ZMod q
local notation "Body" => Fin (n.choose 2) → ZMod q
local notation "Tri" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Test" => BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool

local notation "fixed" => Tangent.Twin.fixed
open NativeColumn (change hide shifted)

open NativeColumn (mean omitted)

def phase (s : Keys) (Z : Tri) : Body := Z.2 - binaryEmbed s ᵥ* Z.1

theorem score_shift (χ : ProbComp Q) (s : Keys) (Z : Tri) (F : Test) :
    score (fixed χ N s) (shifted F Z) =
      expectation (ProbComp.sampleIID N χ) fun e ↦ mean s (e + phase s Z) F := by
  simp only [score,Tangent.Twin.fixed,NativeColumn.shifted,NativeColumn.mean,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [← HelperEntropy.exchange]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  refine Fintype.expect_equiv ((Equiv.addRight Z.1).trans rows.symm) _ _ (fun A ↦ ?_)
  have he : (A,binaryEmbed s ᵥ* A + e) + Z =
      encode (binaryEmbed s) (rows.symm (A + Z.1)) (e + phase s Z) := by
    apply Prod.ext
    · simp [encode,Recycle.batch]
    simp only [encode,Recycle.batch,Prod.snd_add,phase,Equiv.apply_symm_apply,vecMul_add]
    abel
  rw [he]
  rfl

noncomputable def response (χ : ProbComp Q) (c : Pos) (s : Keys) (Y : Body) (F : Test) :=
  bias χ c (0,Y) F s

theorem phase_eq (χ : ProbComp Q) (c : Pos) (s : Keys) (Z : Tri) (F : Test) :
    response χ c s (phase s Z) F = bias χ c Z F s := by
  simp only [response,bias,score_shift,phase,vecMul_zero,sub_zero]

theorem exact_score (a : ℕ) (χ : ProbComp Q) (c : Pos) (F : Test) :
    score (NativeColumn.ordinary a χ c) F =
      𝔼 s, score (fixed χ N s) (shifted F (0,omitted a s c)) := by
  simp only [NativeColumn.ordinary_eq,score_shift,phase,vecMul_zero,sub_zero]

theorem advantage_eq (a : ℕ) (χ : ProbComp Q) (D : Pos → Test) :
    NativeColumn.advantage a χ D =
      |𝔼 c, 𝔼 s, response χ c s (omitted a s c) (D c)| := by
  simp only [NativeColumn.advantage,NativeColumn.genuine_score,NativeColumn.independent_score,
    NativeColumn.random_eq,exact_score,response,bias,Finset.expect_sub_distrib]

end

/-! ## Replacing the whole hint table by a list of affine tables -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable (k : ℕ)
local notation "b" => width (atRoot k) - 2*scale k

variable {n : ℕ}
local notation "Pos" => Triangle.Index n
local notation "Tri" => Table k n
local notation "K" => Bits n
local notation "χ" => narrow (atRoot k)
local notation "S" => Inputs k n
local notation "len" => root.len k

abbrev Phases (i n : ℕ) :=
  Triangle.Index n → Bits n → Fin (n.choose 2) → ZMod (modulus (atRoot i))

def Listed (Y : Phases k n) (l : ℕ) :=
  ∀ c, ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ l ∧
    ∃ (z : K → L) (Z : L → Tri), ∀ s, phase s (Z (z s)) = Y c s

noncomputable def signed (Y : Phases k n) (F : Tests k n) :=
  𝔼 c, 𝔼 s, response χ c s (Y c s) (F c)

def hints (n : ℕ) : Phases k n := fun c s ↦ NativeColumn.omitted b s c

theorem gap_eq (F : Tests k n) :
    NativeColumn.gap k F = |signed k (hints k n) F| :=
  advantage_eq b χ F

theorem listed_bound {Y : Phases k n} {l r : ℕ} {ε : ℝ}
    (h : Safe k n r l ε) (hy : Listed k Y l) (F : Tests k n)
    (hf : ∀ c, Mixture S (F c) r) (c : Pos) :
    (𝔼 s, |response χ c s (Y c s) (F c)|) ≤ ε := by
  obtain ⟨L,inst,hL,z,Z,hz⟩ := hy c
  simp only [← hz,phase_eq]
  exact h c L hL z Z (fun _ ↦ F c) (fun _ ↦ hf c)

theorem listed_secure (hl : Hard dimension) (P J : Polynomial ℕ)
    (Y : ∀ i, Phases i (root.len i)) (F : ∀ i, Tests i (root.len i))
    (hy : ∀ᶠ i in atTop, Listed i (Y i) (J.eval i))
    (hf : ∀ᶠ i in atTop, ∀ c, Mixture (Inputs i (root.len i)) (F i c) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |signed i (Y i) (F i)|) := by
  obtain ⟨ε,he,h⟩ := secure hl P J
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hy,hf,NativeColumn.dim_bound root] with i hi hy hf hm
  have : NeZero ((root.len i).choose 2) := ⟨(Nat.choose_pos hm.1).ne'⟩
  apply ENNReal.ofReal_le_ofReal
  unfold signed
  refine (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans (listed_bound i hi hy _ hf c)

theorem empty_list (n : ℕ) : Listed k (0 : Phases k n) 1 := by
  intro c
  refine ⟨Unit,inferInstance,by simp,fun _ ↦ (),fun _ ↦ 0,fun s ↦ ?_⟩
  simp [phase]

theorem ordinary_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (F : ∀ i, Tests i (root.len i))
    (hf : ∀ᶠ i in atTop, ∀ c, Mixture (Inputs i (root.len i)) (F i c) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |signed i 0 (F i)|) := by
  refine listed_secure hl P 1 (fun _ ↦ 0) F ?_ hf
  exact Eventually.of_forall fun i ↦ by rw [Polynomial.eval_one]; exact empty_list i _

/-- Isolates the change of the fresh-sample gap when all other columns
receive their true products instead of the specified affine comparison. -/
theorem circular_iff_change (hl : Hard dimension) (J : Polynomial ℕ)
    (Y : ∀ i, Phases i (root.len i)) (hy : ∀ᶠ i in atTop, Listed i (Y i) (J.eval i)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal
        |signed i (hints i (root.len i)) (test i (D i)) - signed i (Y i) (test i (D i))|) := by
  rw [circular_iff hl]
  refine forall_congr' fun P ↦ forall_congr' fun D ↦ forall_congr' fun hd ↦ ?_
  have hs := listed_secure hl (budget P) J Y (fun i ↦ test i (D i)) hy
    (smaller.mono fun i hi ↦ efficient i hi P _ (hd i))
  simp only [gap_eq]
  constructor
  · intro h
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (abs_sub _ _))
      (negligible_ofReal_add h hs)
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h hs)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simpa using abs_add_le (signed i (hints i (root.len i)) (test i (D i)) -
    signed i (Y i) (test i (D i))) (signed i (Y i) (test i (D i)))

end

/-! ## All genuine products incident to a short list of vertices -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable (k : ℕ)
local notation "p" => modulus (atRoot k)
local notation "b" => width (atRoot k) - 2*scale k

variable {n : ℕ}
local notation "Pos" => Triangle.Index n
local notation "K" => Bits n
local notation "len" => root.len k

open NativeColumn (pair)
local notation "Edges" => Triangle.Index n → Finset (Triangle.Index n)
local notation "Vertices" => Triangle.Index n → Finset (Fin n)
local notation "Vec" => Recycle.Vec (modulus (atRoot k)) n

def Covers (E : Edges) (T : Vertices) :=
  ∀ c, ∀ u ∈ E c, u ≠ c → (pair u).1 ∈ T c ∨ (pair u).2 ∈ T c

def partialHints (E : Edges) : Phases k n :=
  fun c s u ↦ if u ∈ E c then hints k n c s u else 0

theorem represent {E : Edges} {T : Vertices} (h : Covers E T) (c u : Pos) :
    ∃ V : (↥(T c) → Bool) → Vec, ∀ s : K,
      -(binaryEmbed s ⬝ᵥ V (fun i ↦ s i)) = partialHints k E c s u := by
  by_cases hu : u ∈ E c ∧ u ≠ c
  · obtain ⟨h₀,he⟩ := NativeColumn.pair_spec u
    have h₁ (s : K) : partialHints k E c s u =
        -(2^b * binaryEmbed s (pair u).1 * binaryEmbed s (pair u).2) := by
      have hs := Triangle.signal_rank (q := p) b s _ _ h₀
      rw [he] at hs
      simp only [partialHints,hu.1,ite_true,hints,NativeColumn.omitted_eq,ite_eq_right hu.2,hs]
    rcases h c u hu.1 hu.2 with hi|hj
    · refine ⟨fun y ↦ Pi.single (pair u).2 (if y ⟨_,hi⟩ then 2^b else 0),fun s ↦ ?_⟩
      rw [h₁,dotProduct_single]
      cases hs : s (pair u).1 <;> simp [binaryEmbed,hs,mul_comm]
    refine ⟨fun y ↦ Pi.single (pair u).1 (if y ⟨_,hj⟩ then 2^b else 0),fun s ↦ ?_⟩
    rw [h₁,dotProduct_single]
    cases hs : s (pair u).2 <;> simp [binaryEmbed,hs,mul_comm]
  refine ⟨fun _ ↦ 0,fun s ↦ ?_⟩
  by_cases hx : u ∈ E c
  · have he : u = c := by by_contra hn; exact hu ⟨hx,hn⟩
    simp [partialHints,hints,NativeColumn.omitted_eq,he]
  simp [partialHints,hx]

theorem listed_of_cover {E : Edges} {T : Vertices} (h : Covers E T) {l : ℕ}
    (hl : ∀ c, 2^(T c).card ≤ l) : Listed k (partialHints k E) l := by
  intro c
  choose V hv using represent k h c
  refine ⟨↥(T c) → Bool,inferInstance,?_,fun s i ↦ s i,
    fun y ↦ (rows (fun u ↦ V u y),0),fun s ↦ funext fun u ↦ ?_⟩
  · simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool] using hl c
  change 0 - binaryEmbed s ⬝ᵥ V u (fun i ↦ s i) = _
  rw [zero_sub]
  exact hv u s

abbrev Graph (i : ℕ) := Triangle.Index (root.len i) → Finset (Triangle.Index (root.len i))
abbrev Cover (i : ℕ) := Triangle.Index (root.len i) → Finset (Fin (root.len i))

/-- The graph may depend on the public challenge index. Each retained
edge carries the true product, with the challenge itself left ordinary. -/
theorem covered_secure (hl : Hard dimension) (P J : Polynomial ℕ)
    (E : ∀ i, Graph i) (T : ∀ i, Cover i)
    (h : ∀ᶠ i in atTop, Covers (E i) (T i) ∧ ∀ c, 2^(T i c).card ≤ J.eval i)
    (F : ∀ i, Tests i (root.len i))
    (hf : ∀ᶠ i in atTop, ∀ c, Mixture (Inputs i (root.len i)) (F i c) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |signed i (partialHints i (E i)) (F i)|) :=
  listed_secure hl P J (fun i ↦ partialHints i (E i)) F
    (h.mono fun i hi ↦ listed_of_cover i hi.1 hi.2) hf

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTable
