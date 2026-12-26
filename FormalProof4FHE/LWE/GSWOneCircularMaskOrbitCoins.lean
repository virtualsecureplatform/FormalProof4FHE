import FormalProof4FHE.LWE.GSWOneCircularPermutationSpanSecurity

/-! # Reordering the upper mask rows together with their errors -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskOrbit
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open PermutationSpan (moves Code code_card orbit rankMean)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)
open NativeWindow (prepare sample post_score)
open HelperEntropy (padding exchange)
open NativeBias (coins pay takeRows)
open ProjectionSize (payoff simulate low)
open FormalProof4FHE.BlockBinary

/-! ## Permuting only the narrow errors of the compressed masks -/

section

open FiniteProduct

variable {n m d r u v q : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "seed" => Bits d × (Fin r → ZMod v) × (Fin r → ZMod v)
local notation "Seeds" => Fin m → Bits d × (Fin r → ZMod v) × (Fin r → ZMod v)
local notation "move" => Equiv.Perm (Fin r)

theorem iid {X : Type} [Fintype X] (p : move) (η : ProbComp X) :
    evalDist ((fun a ↦ a ∘ p) <$> ProbComp.sampleIID r η) = evalDist (ProbComp.sampleIID r η) := by
  let e := Equiv.arrowCongr p.symm (Equiv.refl X)
  apply evalDist_ext
  intro y
  change Pr[= y | e <$> ProbComp.sampleIID r η] = _
  rw [probOutput_map_equiv]
  simp only [ProbComp.sampleIID,probOutput_fin_mOfFn]
  refine Fintype.prod_equiv p.symm _ _ ?_
  intro i
  rfl

def permSeed (p : move) (a : seed) : seed := (a.1,a.2.1 ∘ p,a.2.2)

theorem coin_law (p : move) (η : ProbComp V) :
    evalDist (permSeed p <$> coins d r η) = evalDist (coins d r η) := by
  simp only [coins,map_eq_bind_pure_comp,bind_assoc]
  apply evalDist_bind_congr
  intro a _
  let f (x : Fin r → V) : ProbComp (seed) := do
    let z ← $ᵗ (Fin r → V)
    return (a,x,z)
  have hh : evalDist (((fun x ↦ x ∘ p) <$> ProbComp.sampleIID r η) >>= f) =
      evalDist (ProbComp.sampleIID r η >>= f) := by rw [evalDist_bind,iid,evalDist_bind]
  simpa only [map_eq_bind_pure_comp,bind_assoc,Function.comp_apply,pure_bind] using! hh

def permSeeds (p : move) (x : Seeds) : Seeds := fun j ↦ permSeed p (x j)

theorem seeds_mean (p : move) (η : ProbComp V) (F : (Seeds) → ℝ) :
    (expectation (ProbComp.sampleIID m (coins d r η)) fun x ↦ F (permSeeds p x)) =
      expectation (ProbComp.sampleIID m (coins d r η)) F := by
  have h : evalDist (permSeeds p <$> ProbComp.sampleIID m (coins d r η)) =
      evalDist (ProbComp.sampleIID m (coins d r η)) := by
    unfold permSeeds
    rw [ProbComp.sampleIID,map_fin_mOfFn _ _ (fun _ ↦ permSeed p)]
    exact evalDist_fin_mOfFn_congr _ _ _ fun _ ↦ coin_law p η
  simpa only [map_eq_bind_pure_comp,Span.bind_E,Function.comp_apply,expectation_pure] using
    expectation_congr_evalDist h F

end

/-! ## The upper mask rows move and the response vector stays fixed -/

section

open FiniteProduct

variable {n m d r u v q : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Low" => Matrix (Fin n) (Fin m) (ZMod u)
local notation "A" => Matrix (Fin n) (Fin m) (ZMod v)
local notation "Seeds" => Fin m → Bits d × (Fin r → ZMod v) × (Fin r → ZMod v)
local notation "rows" => Fin n → Fin d → ZMod v
local notation "perms" => Equiv.Perm (Fin n)
local notation "move" => Equiv.Perm (Fin r)

open NativeBias (shortMask body lifted)

def reorder (e : perms) (B : A) : A := Matrix.of fun i ↦ B (e i)

omit [NeZero v] in
theorem short_eq (ι : Fin n ↪ Fin r) (e : perms) (x : Seeds) (T : rows) :
    shortMask ι (permSeeds (e.viaFintypeEmbedding ι) x) (T ∘ e) =
      reorder e (shortMask ι x T) := by
  ext i j
  change ((∑ l, if (x j).1 l then (fun k ↦ T (e k) l) else 0) i) +
      (x j).2.1 (e.viaFintypeEmbedding ι (ι i)) =
    ((∑ l, if (x j).1 l then (fun k ↦ T k l) else 0) (e i)) + (x j).2.1 (ι (e i))
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
  simp only [Finset.sum_apply,ite_apply,Pi.zero_apply]

theorem body_eq (hq : q = u*v) (p : move) (x : Seeds) (z : Fin d → V) :
    body hq (permSeeds p x) z = body hq x z := rfl

theorem lifted_eq (ι : Fin n ↪ Fin r) (hq : q = u*v) (p : perms) (x : Seeds)
    (T : rows) (e : Fin m → ZMod q) (z : Fin d → V) (c : Low) :
    lifted ι hq c (permSeeds (p.viaFintypeEmbedding ι) x) (T ∘ p) e z =
      (HelperEntropy.join q c (reorder p (shortMask ι x T)),body hq x z + e) := by
  rw [lifted,short_eq,body_eq]

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskOrbit
