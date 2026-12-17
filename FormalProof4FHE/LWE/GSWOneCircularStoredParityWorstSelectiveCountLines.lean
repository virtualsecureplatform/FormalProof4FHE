import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountEffects

/-! # Many distinct effects on every line -/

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


abbrev Changes (j : ℕ) := Fin (Fragile.prime j ^ 2) → AddSubgroup (Body j)

def lineGroup : AddSubgroup (Body k) :=
  AddSubgroup.closure (Set.range (baseChange k i))

theorem line_contains : baseChange k i s ∈ lineGroup k i :=
  AddSubgroup.subset_closure ⟨s,rfl⟩

variable (G : Changes k) (m : ℕ)

def someLight (X : Batch k) : Prop :=
  ∃ j, light k f s path (G j) m X


theorem any_light_bound (hc : ∀ j u, baseChange k j u ∈ G j) (ε : ℝ)
    (he : ∀ b, Fragile.mass k (Fragile.near k (offset k f b) 0) ≤ ε) :
    Fragile.mass k (fun u ↦ someLight k f u path G m) ≤
    ((Fragile.prime k ^ 2 : ℕ) : ℝ) * ((m:ℝ) * ε) := by
  refine (Fragile.union_bound k _ (fun j u ↦ light k f u path (G j) m) (fun _ _ _ h ↦ h)).trans ?_
  calc
    _ ≤ ∑ _ : Fin (Fragile.prime k ^ 2), (m:ℝ) * ε :=
      Finset.sum_le_sum (fun j _ ↦ light_bound k f j path (G j) m (hc j) ε he)
    _ = _ := by simp

theorem light_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    {T : ℕ → Type} [∀ j, Fintype (T j)] (p : ∀ j, Batch j → T j)
    (H : ∀ j, Changes j) (hc : ∀ j a u, baseChange j a u ∈ H j a) :
    negligible (fun j ↦ ENNReal.ofReal (Fragile.mass j
      (fun u ↦ someLight j (F j) u (p j) (H j) (Q.eval j)))) := by
  choose b _ hb using fun j ↦ Finset.exists_max_image Finset.univ
    (fun x ↦ Fragile.mass j (Fragile.near j (offset j (F j) x) 0)) Finset.univ_nonempty
  have hn := Fragile.near_secure hl (queryPoly B) (fun j ↦ offset j (F j) (b j))
    (fun j ↦ offset_fits j (F j) B (hf j) (b j)) 0
  refine negligible_of_le ?_ (scaled ((2 * (Polynomial.X+1)^3)^2) (scaled Q hn))
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (any_light_bound j (F j) (p j) (H j) (Q.eval j) (hc j) _
    (fun x ↦ hb j x (Finset.mem_univ _))).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact Nat.cast_le.mpr (Fragile.prime_bounds j).2
  apply mul_nonneg (by positivity)
  apply Finset.expect_nonneg
  intro t _
  exact nonneg_mean _ fun _ ↦ by split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
