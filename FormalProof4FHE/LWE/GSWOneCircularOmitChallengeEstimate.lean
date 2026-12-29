import FormalProof4FHE.LWE.GSWOneCircularResponsePadUniform

/-! # Generating the subset masks without the challenge column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OmitChallenge
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open TFHE.NoiseBounds
open Recycle (encode)
open NativeTriangle (move)

open NativeBias (uniform_average iid_average)

/-! ## Omitting the first column only when sampling new masks -/

section

variable {p d r : ℕ}
local notation "Tr" => BatchTranscript (ZMod p) d r
local notation "Tail" => BatchTranscript (ZMod p) d (r-1)
local notation "Mask" => Recycle.Table (Recycle.Vec p d) r
local notation "Body" => Fin r → ZMod p

def skip (j : Fin (r-1)) : Fin r := ⟨j.val+1,by omega⟩

def drop (X : Tr) : Tail := (fun i j ↦ X.1 i (skip j),X.2 ∘ skip)

theorem encode_drop (s : Recycle.Vec p d) (A : Mask) (f : Body) :
    drop (encode s A f) = encode s (A ∘ skip) (f ∘ skip) := rfl

theorem unchanged (c : Fin r) (hc : c.val = 0) (u : ZMod p) (X : Tr) :
    drop (X + NativePublic.bump c u) = drop X := by
  refine Prod.ext (Matrix.ext fun i j ↦ add_zero _) (funext fun j ↦ ?_)
  have ht : skip j ≠ c := by
    intro h
    have hh : j.val+1 = c.val := congrArg Fin.val h
    omega
  simp [drop,NativePublic.bump,ht]

theorem marginal {α : Type} [Fintype α] [Nonempty α] (F : (Fin (r-1) → α) → ℝ) :
    (𝔼 X : Fin r → α, F (X ∘ skip)) = 𝔼 Y, F Y := by
  cases r with
  | zero =>
    have he (X : Fin 0 → α) : X ∘ skip = X := funext fun i ↦ Fin.elim0 i
    exact Finset.expect_congr rfl fun X _ ↦ congrArg F (he X)
  | succ r =>
    let E : α × (Fin r → α) ≃ (Fin (r+1) → α) := Fin.consEquiv (fun _ ↦ α)
    have he (X : α × (Fin r → α)) : (E X) ∘ skip = X.2 := by
      funext j
      exact Fin.cons_succ (α := fun _ ↦ α) X.1 X.2 j
    refine (Fintype.expect_equiv E.symm _ (fun X ↦ F X.2) fun X ↦ ?_).trans ?_
    · exact congrArg F (((by rw [E.apply_symm_apply]) : X ∘ skip = E (E.symm X) ∘ skip).trans
        (he (E.symm X)))
    rw [NativePad.avg_prod]
    exact Finset.expect_const (ι := α) Finset.univ_nonempty (𝔼 Y, F Y)

end

/-! ## Fresh conditional comparison without reusing the challenge -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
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
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr
local notation "part" => NativeTriangle.correction e g pub a l

def compile (l u v : ℕ) [NeZero u] [NeZero v] (R t : ℕ) (F : Funs) (X : Tri) :=
  NativeTriangle.test u v (W R t) (fun _ ↦ NativeTriangle.correction e g pub a l X) F (drop X)

noncomputable def realCost (v u d m R t B a : ℕ) [NeZero v] :=
  (Reduction.loss m R t (NativeResize.movement d (d.choose 2-1) u B) +
    Recycle.cost (d.choose 2-1) m (Fintype.card (Recycle.Vec v d))) + Reduction.loss m R t (2^a)

theorem point (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (F : Funs) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    |(𝔼 A : Mask, Pr[= true | compile e g pub a l u v R t F
      (encode (binaryEmbed s) A (f + Triangle.signal b s))].toReal) -
      score (Reduction.draw G R t s 0) F| ≤ realCost v u d M R t B a := by
  let T := f + Triangle.signal (q := p) b s
  let Z := fun A : Mask ↦ part (encode (binaryEmbed s) A T)
  let J := fun A : Mask ↦ score (Tangent.Twin.fixed (W R t) M s) (move F (Z A))
  refine (abs_sub_le _ (𝔼 A, J A) _).trans (add_le_add ?_ ?_)
  · rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans ?_
    have he (j : Fin (N-1)) : (mag (NativeTriangle.low hp ((T ∘ skip) j))).natAbs ≤ B := by
      simp only [Function.comp_apply,T,Pi.add_apply,map_add,NativeTriangle.low_signal hp s hb,add_zero]
      exact (NativeTriangle.low_small hp _).trans (hf _)
    have ht (A : Mask) := TableSeed.real hp hq R t (fun _ ↦ Z A) F s
      (A ∘ skip) (T ∘ skip) B he
    simp only [compile,encode_drop]
    refine (Finset.expect_le_expect fun A _ ↦ ht A).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      marginal (r := N) (TableSeed.realCost v M)]
    exact add_le_add le_rfl (TableSeed.mask_mean hp)
  rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty (score (Reduction.draw G R t s 0) F)]
  refine uniform_average _ _ fun A ↦ ?_
  unfold J Z T NativeTriangle.correction
  rw [NativeTriangle.raise_source hl s ha]
  refine NativeTriangle.compiled_bound K G R t F s _ (2^a) ?_
  apply Core.compile_bound _ _ _ _ _ _ _ _ hg hs
  exact fun i ↦ (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hf i))

end

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "G" => Restriction.internal e g pub
local notation "mag" => LatticeCrypto.centeredRepr

theorem block (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (χ : ProbComp (ZMod p)) (hf : ∀ x ∈ support χ, (mag x).natAbs ≤ B) (F : Funs) :
    |score (Triangle.source b χ d) (compile e g pub a l u v R t F) -
      score (Core.block e g pub R t) F| ≤ realCost v u d M R t B a := by
  simp only [score,Triangle.source,Core.block,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun s ↦ ?_
  rw [← expectation_const (ProbComp.sampleIID N χ)
    (expectation (Reduction.draw G R t s 0) fun x ↦ Pr[= true | F x].toReal)]
  refine iid_average _ _ _ fun f h ↦ ?_
  have hy := point e g pub a hp hq hl ha hb hg R t B hs F s f
    (fun i ↦ hf _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f h i))
  simpa only [score,PartialSearch.event] using hy

end

end FormalProof4FHE.LWE.GSWOneCircular.OmitChallenge
