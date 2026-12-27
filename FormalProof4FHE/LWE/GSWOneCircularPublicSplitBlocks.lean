import FormalProof4FHE.LWE.GSWOneCircularJointCompressionSecurity

/-! # Independent public and control blocks at a fixed secret -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PublicSplit

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)

/-! ## Two independent blocks conditional on the same binary key -/

section
variable {q n p m : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (s : Bits n)
local notation "Raw" j:arg => BatchTranscript (ZMod q) n j
local notation "cut" => splitEquiv (ZMod q) n p m
local notation "sample" j:arg => Tangent.Twin.fixed χ j s

theorem blocks (K : Raw p → Raw m → ProbComp Bool) :
    evalDist (sample (p+m) >>= fun X ↦ K (cut X).1 (cut X).2) =
      evalDist (do
        let A ← sample p
        let B ← sample m
        K A B) := by
  have hs := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist n p m (pure s) binaryEmbed χ)
    (fun x ↦ K (TwoBlock.toTranscriptPair x).1 (TwoBlock.toTranscriptPair x).2)
  simp only [LearningWithErrors.distr, TwoBlock.problem, TwoBlock.heterogeneousProblem,
    embeddedBatchProblem, bind_assoc, LawfulMonad.pure_bind] at hs
  simp only [Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind]
  refine hs.trans ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  simp only [bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  rfl

theorem duplicate (K : Raw p → Raw m → ProbComp Bool) :
    evalDist (sample (p+m) >>= fun X ↦ K (cut X).1 (cut X).2) =
      evalDist (do
        let X ← sample (p+m)
        let Y ← sample (p+m)
        K (cut X).1 (cut Y).2) := by
  refine (blocks χ s K).trans ?_
  symm
  refine (blocks χ s (fun A _ ↦ sample (p+m) >>= fun Y ↦ K A (cut Y).2)).trans ?_
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp)]
  refine (blocks χ s (fun _ B ↦ K A B)).trans ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

end

/-! ## Independence of the stored blocks given the key -/

section

variable {q n p m : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (s : Bits n)
local notation "Raw" => BatchTranscript (ZMod q) n (p+m)
local notation "cut" => splitEquiv (ZMod q) n p m
local notation "sample" => Tangent.Twin.fixed χ (p+m) s

theorem separate {A B : Type} (F : Raw → A) (G : Raw → B) (D : A → B → ProbComp Bool)
    (hf : ∀ X Y, (cut X).1 = (cut Y).1 → F X = F Y)
    (hg : ∀ X Y, (cut X).2 = (cut Y).2 → G X = G Y) :
    evalDist (sample >>= fun X ↦ D (F X) (G X)) =
      evalDist (do
        let X ← sample
        let Y ← sample
        D (F X) (G Y)) := by
  let K := fun u v ↦ D (F ((cut).symm (u,v))) (G ((cut).symm (u,v)))
  have h := duplicate χ s K
  have he (X Y : Raw) : K (cut X).1 (cut Y).2 = D (F X) (G Y) := by
    dsimp only [K]
    rw [hf _ X (by rw [Equiv.apply_symm_apply]),hg _ Y (by rw [Equiv.apply_symm_apply])]
  simp_rw [he] at h
  exact h

end

open GSWPublicKey GSWGadget GSWAccumulator

section

variable {q n p : ℕ} (g : Parameters q)
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "H" => n * ((n+1)*g.levels)
local notation "cut" => splitEquiv (ZMod q) n p (n*((n+1)*g.levels))
local notation "save" => storeTranscript g (n := n) (p := p)

theorem public_eq {X Y : Raw} (h : (cut X).1 = (cut Y).1) : (save X).1 = (save Y).1 :=
  congrArg (fun z ↦ storePublicKey (GSWOperations.ciphertextMatrix z)) h

theorem controls {X Y : Raw} (z : Raw) (h : (cut X).2 = (cut Y).2) :
    (save (X+z)).2 = (save (Y+z)).2 := by
  let U (u : BatchTranscript (ZMod q) n H) :=
    Vector.ofFn fun i : Fin n ↦ storeCiphertext g (GSWOperations.ciphertextMatrix
      (fun r c ↦ u.1 r (finProdFinEquiv (i,c)),
       fun c ↦ u.2 (finProdFinEquiv (i,c))))
  exact congrArg U (congrArg (· + (cut z).2) h)

end

end FormalProof4FHE.LWE.GSWOneCircular.PublicSplit
