import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountPairs

/-! # Joint mask and body translations on successful paths -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)



open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
variable {L : Type} [Fintype L] (path : Batch k → L)

def phaseMove (Z : Table k) (b : Body k) (X : Batch k) : Batch k :=
  (X.1 + Z, X.2 + binaryEmbed s ᵥ* Z + b)

theorem phase_law (Z : Table k) (b : Body k) (D : Batch k → ℝ) :
    (expectation (key s) fun X ↦ D (phaseMove k s Z b X)) =
    (expectation (key s) fun X ↦ D (X + (0,b))) := by
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure]
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  refine Fintype.sum_equiv (Equiv.addRight Z) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  apply congrArg D
  refine Prod.ext ?_ ?_
  · simp [phaseMove]
  simp only [phaseMove,Prod.snd_add,Equiv.coe_addRight,vecMul_add]
  abel

def protects (t : L) (b : Body k) : Prop :=
  ∃ Z : Table k, ∀ X, path X = t → f (save X) = s →
    path (phaseMove k s Z b X) = t ∧ f (save (phaseMove k s Z b X)) = s

def returns (b : Body k) (X : Batch k) : Prop :=
  f (save X) = s ∧ protects k f s path (path X) b

theorem return_bound (b : Body k) :
    (expectation (key s) fun X ↦ if returns k f s path b X then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if f (save (X + (0,b))) = s then (1:ℝ) else 0) := by
  let obs := fun X : Batch k ↦ (path X,f (save X))
  let E := fun t : L × Secret k ↦ t.2 = s ∧ protects k f s path t.1 b
  let _ : DecidablePred E := fun a ↦ Classical.propDecidable (E a)
  let Y := fun X : Batch k ↦ X + (0,b)
  refine le_trans (b := expectation (key s) (fun X ↦
    @ite ℝ (E ((obs ∘ Y) X)) (Classical.propDecidable _) 1 0)) ?_ ?_
  · change (expectation (key s) (fun X ↦ @ite ℝ (E (obs X)) (Classical.propDecidable _) 1 0)) ≤ _
    rw [Disclosure.partition k obs _ E,Disclosure.partition k (obs ∘ Y) _ E]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht
    obtain ⟨he,Z,hz⟩ := ht.2
    have hu := phase_law k s Z b (fun X ↦ @ite ℝ (obs X = t) (Classical.propDecidable _) 1 0)
    refine le_trans ?_ hu.le
    apply Span.mono_E
    intro X
    split
    next hx =>
      obtain ⟨ha,hb⟩ := hz X (congrArg Prod.fst hx) ((congrArg Prod.snd hx).trans he)
      have ht' : obs (phaseMove k s Z b X) = t := Prod.ext ha (hb.trans he.symm)
      rw [ite_eq_left ht']
    split <;> norm_num
  apply Span.mono_E
  intro X
  split
  next h => rw [ite_eq_left (show f (save (X + (0,b))) = s from h.1)]
  split <;> norm_num

def offset (b : Body k) : Guess k := fun v ↦
  f (save (unpack (native k) (publicSamples k) v + (0,b)))

theorem offset_fits (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) (b : Body k) :
    Fits k (offset k f b) ((queryPoly B).eval k) := by
  intro a
  rw [query_eval]
  exact (Correction.translate (native k) (publicSamples k)
    (show modulus k = 2^width k by unfold modulus; rfl) _ (hf a) (0,b)).budget (Nat.le_succ _)

def baseChange : Body k := (removed k (grid k i) s).2

theorem offset_bound (b : Body k) :
    (expectation (key s) fun X ↦
      if returns k f s path (b - baseChange k i s) X then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if Fragile.near k (offset k f b) 0 s X then (1:ℝ) else 0) := by
  refine (return_bound k f s path _).trans ?_
  apply Span.mono_E
  intro X
  split
  next h =>
    have hz : Fragile.near k (offset k f b) 0 s X := by
      refine ⟨i,?_⟩
      have he : X - removed k (grid k i) s + (0,b) = X + (0,b - baseChange k i s) := by
        rw [baseChange,Fragile.removed_eq]
        exact Prod.ext (by simp) (by simp only [Prod.snd_add,Prod.snd_sub]; abel)
      simp [offset,unpack,altered,readView_storeTranscript,he,h,Fragile.distance]
    rw [ite_eq_left hz]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
