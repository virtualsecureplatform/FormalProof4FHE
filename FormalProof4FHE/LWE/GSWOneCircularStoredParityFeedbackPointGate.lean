import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackPointUnique

/-! # A verification filter for corrected recovery circuits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Validation

def gate (f : Guess k) (v : View k) : Secret k :=
  if Rigidity.Public.verify k f v then f v else Eliminate.origin N

noncomputable def budget (P : Polynomial ℕ) := checkPoly P + P + 1

theorem builds (P : Polynomial ℕ) (f : Guess k)
    (hf : ∀ i, Builds (wires k) {fun v ↦ f v i} (P.eval k)) (i : Fin N) :
    Builds (wires k) {fun v ↦ gate k f v i} ((budget P).eval k) := by
  have hv := deterministic (native k) (publicSamples k)
    (show modulus k = 2^width k by unfold modulus; rfl) (wideRadius k) hf
  rw [budget,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one,check_eval]
  have he : (fun v ↦ gate k f v i) = fun v ↦ Rigidity.Public.verify k f v && f v i := by
    funext v
    unfold gate
    cases h : Rigidity.Public.verify k f v <;> simp [Eliminate.origin]
  rw [he]
  exact combine hv (hf i) (· && ·)

theorem response (f : Guess k) (x : Sample k) (a : Secret k) :
    step k (orient k) (gate k f) (save x.2) a =
      if passes k x a (step k (orient k) f (save x.2) a)
      then step k (orient k) f (save x.2) a else Eliminate.origin N := by
  simp only [step,query,gate,unpack,Rigidity.Public.verify,readView_storeTranscript,moved,passes]

theorem pointwise (hk : 2 ≤ k) (f : Guess k) (x : Sample k)
    (hx : x ∈ support (source k)) (hs : Sound k x) (a : Secret k) :
    step k (orient k) (gate k f) (save x.2) a =
      if a = x.1 ∧ step k (orient k) f (save x.2) x.1 = x.1
      then x.1 else Eliminate.origin N := by
  rw [response]
  split
  next hp =>
    have ht := hs _ _ hp
    rw [ht] at hp ⊢
    by_cases hz : x.1 = Eliminate.origin N
    · simp [hz]
    have ha := separate k hk x hx a hz hp
    subst a
    simp [ht]
  next hp =>
    split
    next h =>
      rw [h.1,h.2] at hp
      exact (hp (diagonal k x hx)).elim
    rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Point
