import FormalProof4FHE.LWE.GSWOneCircularCarryActionTransformation
import FormalProof4FHE.LWE.GSWOneCircularPairGatesCircuit

/-! # Compiling the public transformations and computing the score -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CarryAction
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Correction (multiply mulCost)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Compiling the conditional matrix multiplication on all columns -/

section

variable {p m v y z d : ℕ} [NeZero p] [NeZero m] [NeZero v] [NeZero y] [NeZero z]
local notation "C" => Fin (Nat.choose d 2)
local notation "N" => Nat.choose d 2
local notation "Pair" => Report m v d × BatchTranscript (ZMod v) d (Nat.choose d 2)

local notation "Top" => Report m v d → BatchTranscript (ZMod v) d (Nat.choose d 2)
local notation "Maps" => Report m v d → Matrix (Fin (Nat.choose d 2)) (Fin (Nat.choose d 2)) (ZMod v)

variable {w r a : ℕ}
local notation "S" => RoundCarry.wires m v d w r
local notation "extra" => RoundTriangle.wires v v d r r

def Feasible (w r a : ℕ) (R : Maps) (U : Top) : Prop :=
  fullRank R ∧
    (∀ i j, Has (RoundCarry.wires m v d w r) r (fun X : Pair ↦ R X.1 i j) a) ∧
    BatchSize (RoundCarry.wires m v d w r) r (fun X : Pair ↦ U X.1) a

def wordCost (n r a : ℕ) := n * (mulCost r 0 a + adder r) + a + adder r
def bill (d r a : ℕ) := (d+1)*d.choose 2*r*wordCost (d.choose 2) r a

omit [NeZero m] [NeZero v] in
theorem incoming : BatchSize S r (fun X : Pair ↦ X.2) 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨c,rfl⟩
    exact Or.inr ⟨_,Or.inl ⟨(i,j,c),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨c,rfl⟩
  exact Or.inr ⟨_,Or.inr ⟨(j,c),rfl⟩,rfl⟩

omit [NeZero m] in
theorem products (hv : v = 2^r) (R : Maps) (U : Top) (h : Feasible w r a R U) :
    BatchSize S r (fun X : Pair ↦ (convert R U X).2) (wordCost N r a) := by
  constructor
  · intro i j
    have hm (t : C) := multiply hv (incoming.mask i t) (h.2.1 t j)
    have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hv _ hm Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at ht
    exact plus hv ht (h.2.2.mask i j)
  intro j
  have hm (t : C) := multiply hv (incoming.body t) (h.2.1 t j)
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hv _ hm Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ht
  exact plus hv ht (h.2.2.body j)

omit [NeZero v] in
theorem includes : extra ⊆ batch v d N r := by
  rintro _ (⟨⟨i,j,c⟩,rfl⟩|⟨⟨j,c⟩,rfl⟩)
  · exact ⟨(some i,j,c),rfl⟩
  exact ⟨(none,j,c),rfl⟩

omit [NeZero m] in
theorem size_bound (hv : v = 2^r) (R : Maps) (U : Top) (h : Feasible w r a R U) :
    Builds S (pull (convert R U) S) (bill d r a) := by
  rw [pull,RoundCarry.wires,Set.image_union,← zero_add (bill d r a)]
  apply Builds.parallel
  · apply Builds.wires
    rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
    exact Or.inl ⟨f,hf,rfl⟩
  have ht := bundle (products hv R U h)
  refine (ht.series (n := 0) (Builds.wires ?_)).budget (Nat.add_zero _).le
  rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨f,includes hf,rfl⟩

end

/-! ## Acceptance after replacing the carries -/

section

variable (f : DimFamily) (k : ℕ)
local notation "i₀" => atRoot k
local notation "r" => scale k + atRoot k
local notation "w" => tail k + (scale k + atRoot k)
local notation "v" => 2^(scale k + atRoot k)
local notation "z" => 2^(tail k)
local notation "d" => f.len k
local notation "Keys" => Bits (f.len k)
local notation "L" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (f.len k))
  (Nat.choose (f.len k) 2)

local notation "Test" => RoundCarry.Input f k → ProbComp Bool
local notation "First" => Report (2^(tail k + (scale k + atRoot k))) (2^(scale k + atRoot k)) (f.len k)
local notation "Second" => BatchTranscript (ZMod (2^(scale k + atRoot k))) (f.len k)
  (Nat.choose (f.len k) 2)
local notation "Mix" => Matrix (Fin (Nat.choose (f.len k) 2)) (Fin (Nat.choose (f.len k) 2))
  (ZMod (2^(scale k + atRoot k)))
local notation "fair" F:arg => score ($ᵗ RoundCarry.Input f k) F
local notation "Wire" => RoundCarry.signals f k

abbrev Source := First
abbrev MatrixRule := First → Mix
abbrev OffsetRule := First → Second

noncomputable def budget (P Q : Polynomial ℕ) :=
  let w₀ := (Polynomial.X+1)^2
  let t := w₀ * (4*w₀+2)
  let b := w₀ * (w₀*(Q + w₀*(2*t) + 1) + t)
  (size+1)*size^2*w₀*(size^2*(b+t)+Q+t) + P

def Ready (a : ℕ) (R : MatrixRule f k) (U : OffsetRule f k) :=
  Feasible w r a R U

theorem efficient (hk : i₀ ≤ k) (P Q : Polynomial ℕ) {R : MatrixRule f k}
    {U : OffsetRule f k} (h : Ready f k (Q.eval k) R U) {F : Test}
    (hf : Mixture Wire F (P.eval k)) :
    Mixture Wire (F ∘ convert R U) ((budget P Q).eval k) := by
  obtain ⟨I,hI,x,g,hx,ht,hf',ha⟩ :=
    NativeCoupled.compose _ (size_bound (show v = 2^r from rfl) R U h) hf
  refine ⟨I,hI,x,g,hx,ht,fun i ↦ (hf' i).budget ?_,ha⟩
  have hd := f.upper k
  have hn := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left hd _)
  obtain ⟨h₀,h₁,h₂⟩ := NativeTriangle.bits_fit k hk
  have hw : r ≤ (k+1)^2 := h₀.trans (h₁.trans h₂)
  simp only [budget,wordCost,bill,mulCost,scaleCost,adder,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_X,
    Polynomial.eval_ofNat,size_eq,zero_add]
  gcongr

noncomputable def response (s : Keys) (R : MatrixRule f k) (U : OffsetRule f k) (F : Test) :=
  𝔼 X : L, eval z s X (phase z R U s X) F

noncomputable def error (s : Keys) (R : MatrixRule f k) (U : OffsetRule f k) (F : Test) :=
  |response f k s R U F - fair F|

theorem secure_law (s : Keys) {R : MatrixRule f k} (U : OffsetRule f k) (hr : fullRank R)
    (F : Test) :
    |RoundCarry.at_key f k s false (F ∘ convert R U) - fair (F ∘ convert R U)| =
      error f k s R U F := by
  rw [CarryAction.fair R U hr,error,response,RoundCarry.at_key]
  simp only [real z R U hr]

theorem goal_law (s : Keys) (F : Test) :
    RoundCarry.at_key f k s true F =
      𝔼 X : L, eval z s X (carry v s (rows X) + Triangle.signal 0 s) F := by
  simp only [RoundCarry.at_key,RoundCarry.view,ite_true,eval,CarryAction.input]

end

end FormalProof4FHE.LWE.GSWOneCircular.CarryAction
