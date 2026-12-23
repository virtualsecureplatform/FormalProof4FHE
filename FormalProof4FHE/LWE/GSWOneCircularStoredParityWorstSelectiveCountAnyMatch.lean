import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountMatching

/-! # Simultaneous bounds for noisy offsets on all lines -/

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


abbrev LinesAt (j : ℕ) := Fin (Fragile.prime j ^ 2)
variable {Y : LinesAt k → Type} [∀ a, Fintype (Y a)] [∀ a, Nonempty (Y a)]
    (b : ∀ a, Y a → Body k) (m : ℕ)

def someMatch (X : Batch k) : Prop :=
  ∃ j, matchesOften k f j s path (b j) m X

theorem any_match_bound (ε : ℝ)
    (he : ∀ z, Fragile.mass k (Fragile.near k (offset k f z) 0) ≤ ε) :
    Fragile.mass k (fun u ↦ someMatch k f u path b m) ≤
    ((Fragile.prime k ^ 2 : ℕ) : ℝ) * ((m:ℝ) * (ε + slack k)) := by
  refine (Fragile.union_bound k _ (fun j u ↦ matchesOften k f j u path (b j) m)
    (fun _ _ _ h ↦ h)).trans ?_
  calc
    _ ≤ ∑ _ : LinesAt k, (m:ℝ) * (ε + slack k) :=
      Finset.sum_le_sum (fun j _ ↦ matching_bound k f j path (b j) m ε he)
    _ = _ := by simp [LinesAt]

theorem matching_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    {T : ℕ → Type} [∀ j, Fintype (T j)] (p : ∀ j, Batch j → T j)
    {U : ∀ j, LinesAt j → Type} [∀ j l, Fintype (U j l)] [∀ j l, Nonempty (U j l)]
    (z : ∀ j l, U j l → Body j) :
    negligible (fun j ↦ ENNReal.ofReal (Fragile.mass j
      (fun u ↦ someMatch j (F j) u (p j) (z j) (Q.eval j)))) := by
  choose t _ ht using fun j ↦ Finset.exists_max_image Finset.univ
    (fun x ↦ Fragile.mass j (Fragile.near j (offset j (F j) x) 0)) Finset.univ_nonempty
  have hn := Fragile.near_secure hl (queryPoly B) (fun j ↦ offset j (F j) (t j))
    (fun j ↦ offset_fits j (F j) B (hf j) (t j)) 0
  refine negligible_of_le ?_ (scaled ((2 * (Polynomial.X+1)^3)^2)
    (scaled Q (negligible_ofReal_add hn slack_small)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (any_match_bound j (F j) (p j) (z j) (Q.eval j) _
    (fun x ↦ ht j x (Finset.mem_univ _))).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact Nat.cast_le.mpr (Fragile.prime_bounds j).2
  apply mul_nonneg (by positivity)
  apply add_nonneg _ (slack_pos j)
  apply Finset.expect_nonneg
  intro u _
  exact nonneg_mean _ fun _ ↦ by split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
