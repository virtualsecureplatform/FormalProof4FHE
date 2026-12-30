import FormalProof4FHE.LWE.GSWOneCircularBinaryGateSecurity

/-! # One encrypted bit recoded under the same binary LWE key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BitScale
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (encode)
open RecycleVariance (error)
open FreeSet (aux)

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (target Cost)
open ExactFamily (limit)

open OnePairPhase (error)

open PairSyndrome (halfStep)
open BinaryGate (fail)

/-! ## A plaintext at the top bit and the required smaller scale -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Plain" => Bool × Bool

def half : R := 2^(w-1)

theorem twice : half k + half k = 0 := by
  have hw : 0 < w := by unfold width scale; positivity
  rw [← two_mul,half,← pow_succ',Nat.sub_add_cancel hw]
  simpa only [modulus,width,Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self p

def message (T : Finset Col) (x : Bool) : Ys :=
  fun c ↦ if c ∈ T ∧ x = true then half k else 0

def encode (T : Finset Col) (x : Plain) : Ys := message k T (x.1 ^^ x.2)

def result (x : Bool) : R := if x then halfStep k else 0

def gate (x : Plain) := result k (x.1 ^^ x.2)

theorem linear (T : Finset Col) : BinaryGate.Linear k (encode k T) := by
  intro c
  by_cases hc : c ∈ T
  · simp only [BinaryGate.cross,encode,message,Bool.true_xor,Bool.false_xor,
      Bool.not_true,Bool.not_false,hc,true_and,Bool.false_eq_true,↓reduceIte]
    rw [← sub_add_eq_sub_sub,twice]
    simp
  simp [BinaryGate.cross,encode,message,hc]

theorem target : BinaryGate.Target k (gate k) := by
  simp only [BinaryGate.Target,BinaryGate.cross,gate,result,Bool.true_xor,Bool.false_xor,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  rw [← sub_add_eq_sub_sub,PairSyndrome.twice]
  simp

end

/-! ## Only one uniform random plaintext bit is needed -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "n" => Nat.choose (aux k) 2
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

/-- In columns in T the input encrypts the random bit at weight q/2.
All other columns are ordinary zero samples with the same secret. -/
def input (T : Finset Col) (u : Bool) (X : Tr) : Tr :=
  (X.1,X.2 + message k T u)

noncomputable def loss (T : Finset Col) (U : Map) (s : Ks) (u : Bool) :=
  expectation (trial s) fun X ↦ fail k s (U (input k T u X)) (result k u)

noncomputable def risk (T : Finset Col) (U : Map) :=
  𝔼 s : Ks, 𝔼 u, loss k T U s u

theorem average (T : Finset Col) (U : Map) :
    BinaryGate.failure k (encode k T) (gate k) U = risk k T U := by
  unfold BinaryGate.failure risk
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [NativePad.avg_prod]
  conv_rhs => rw [← Finset.expect_const (ι := Bool) Finset.univ_nonempty (𝔼 u, loss k T U s u)]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  let e : Equiv.Perm Bool :=
    ⟨(x ^^ ·),(x ^^ ·),fun _ ↦ by simp,fun _ ↦ by simp⟩
  exact Fintype.expect_equiv e _ _ fun _ ↦ rfl

def Works (z u : ℕ) (T : Finset Col) (U : Map) :=
  Cost k U u ∧ 2 * ((n:ℝ) * risk k T U) ≤ (limit z k : ℝ)+1

def Feasible (z u : ℕ) := ∃ (T : Finset Col) (U : Map), Works k z u T U

def Single (z u : ℕ) := ∃ (c : Col) (U : Map), Works k z u {c} U

theorem sufficient {z u : ℕ} (h : Feasible k z u) : BinaryGate.ExistsGate k z u := by
  obtain ⟨T,U,hu,he⟩ := h
  refine ⟨_,_,U,linear k T,target k,hu,?_⟩
  rwa [BinaryGate.Accurate,average]

theorem one {z u : ℕ} (h : Single k z u) : Feasible k z u := by
  obtain ⟨c,U,hu⟩ := h
  exact ⟨{c},U,hu⟩

end

/-! ## Correctness of one recoded bit suffices for the stored-key game -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

/-- Public randomness need only satisfy the error bound on average. -/
def Mixed (z u : ℕ) :=
  ∃ (T : Finset Col) (A : Type) (_ : Fintype A) (P : ProbComp A) (U : A → Map),
    (∀ x, Cost k (U x) u) ∧
      2 * ((n:ℝ) * expectation P (fun x ↦ risk k T (U x))) ≤ (limit z k : ℝ)+1

theorem fixed {z u : ℕ} (h : Mixed k z u) : Feasible k z u := by
  obtain ⟨T,A,hA,P,U,hg,hh⟩ := h
  have hn : Nonempty A := by
    by_contra! he
    have h₁ := sum_probOutput_eq_one (mx := P) (by simp)
    simp at h₁
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ
    (fun x ↦ risk k T (U x)) Finset.univ_nonempty
  have ht : risk k T (U x) ≤ expectation P (fun y ↦ risk k T (U y)) := by
    rw [← expectation_const P (risk k T (U x))]
    exact UniversalShuffle.integrate _ (fun y ↦ hx _ (Finset.mem_univ y))
  exact ⟨T,U x,hg x,(mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) (by norm_num)).trans hh⟩

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem family (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (hs : ∀ᶠ i in atTop, Feasible i z (P.eval i)) : Operational.Reusable noise ∧ Full :=
  BinaryGate.family hl z P (hs.mono fun i hi ↦ sufficient i hi)

theorem randomized (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (hs : ∀ᶠ i in atTop, Mixed i z (P.eval i)) : Operational.Reusable noise ∧ Full :=
  family hl z P (hs.mono fun i hi ↦ fixed i hi)

theorem single (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (hs : ∀ᶠ i in atTop, Single i z (P.eval i)) : Operational.Reusable noise ∧ Full :=
  family hl z P (hs.mono fun i hi ↦ one i hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.BitScale
