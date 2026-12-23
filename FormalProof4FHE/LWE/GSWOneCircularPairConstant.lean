import FormalProof4FHE.LWE.GSWOneCircularPairSeed

/-! # One helper block has the same success probability at every secret and pair -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
open Product GSWSelfKey Prediction Tangent

variable {q n r : ℕ} [NeZero q] (hq : 2 ∣ q) (χ : ProbComp (ZMod q)) (s : Bits n)
  (u v : Fin n) (a T : ℕ) (S : Solver q n r)

def seeded : Solver q n (1+r) := fun X ↦ solve (split X).1 u v a S (split X).2

def pass (i j : Fin n) (x : Term q n) :=
  (LatticeCrypto.centeredRepr (value (binaryEmbed s) x +
    2^a * binaryEmbed s i * binaryEmbed s j)).natAbs ≤ T

noncomputable def rate :=
  Pr[fun x ↦ ¬ fails u v S a T x | instanceDraw n r χ]

include hq in
theorem constant :
    Pr[fun X ↦ pass s a T u v (seeded u v a S X) | Twin.fixed χ (1+r) s] =
      rate χ u v a T S := by
  let F := fun z : Bits n × BatchTranscript (ZMod q) n r ↦
    (GSWBinaryRandomization.flip z.1 s, change z.1 z.2)
  have he := evalDist_map_eq_of_evalDist_eq (split_law (r := r) hq χ s) F
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at he
  have hh : evalDist ((F ∘ split) <$> Twin.fixed χ (1+r) s) =
      evalDist (instanceDraw n r χ) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine he.trans ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, F]
      using uniform_secret (r := r) χ s
  unfold rate
  rw [← probEvent_congr' (p := fun x ↦ ¬ fails u v S a T x)
    (q := fun x ↦ ¬ fails u v S a T x) (fun _ _ ↦ Iff.rfl) hh, probEvent_map]
  refine probEvent_congr' (fun X _ ↦ ?_) rfl
  rw [Function.comp_apply]
  dsimp only [F]
  rw [← fail_iff]
  simp only [fails, seeded, pass, not_lt]

theorem permute (σ : Equiv.Perm (Fin n)) :
    evalDist (act σ <$> Twin.fixed χ r s) = evalDist (Twin.fixed χ r (s ∘ σ)) := by
  simp only [Twin.fixed, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross (rows σ) (rows σ).bijective]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun f ↦ ?_
  erw [mask_eq σ s A]
  rfl

include hq in
theorem at_pair (hu : u ≠ v) (i j : Fin n) (hij : i ≠ j) :
    Pr[fun X ↦ pass s a T i j (expand u v (seeded u v a S) X i j) |
      Twin.fixed χ (1+r) s] = rate χ u v a T S := by
  let σ := move u v i j
  have he := probEvent_congr'
    (p := fun X ↦ pass (s ∘ σ) a T u v (seeded u v a S X))
    (q := fun X ↦ pass (s ∘ σ) a T u v (seeded u v a S X))
    (fun _ _ ↦ Iff.rfl) (permute (r := 1+r) χ s σ)
  rw [probEvent_map, constant hq] at he
  rw [← he]
  obtain ⟨h₁,h₂⟩ := move_apply u v i j hu hij
  simp only [pass, expand, pull_value, binaryEmbed, Function.comp_apply, σ, h₁, h₂]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
