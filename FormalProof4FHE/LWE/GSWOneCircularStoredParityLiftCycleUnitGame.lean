import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleTradeoff

/-! # One hidden unit cycle on the genuine view -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne

noncomputable def unitGap (D : ViewObserver k) :=
  |drift (direction k) (test k D) 0|

theorem unit_game (D : ViewObserver k) :
    unitGap k D = |(𝔼 p : I × I, Sketch.accept (K >>= alter k (direction k p) D)) -
      Sketch.accept (K >>= D)| := by
  rw [unitGap,drift,test_zero,key_law]
  simp only [zero_add,test_eq,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,sub_sub_sub_cancel_right]

theorem unit_alter (D : ViewObserver k) (z : Piv) :
    unitGap k (alter k z D) = |drift (direction k) (test k D) z| := by
  simp only [unitGap,drift,test_alter,zero_add,add_zero]

def UnitSecurity : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O B →
    negligible (fun j ↦ ENNReal.ofReal (unitGap j (O j)))

theorem unit_of_pseudo (hp : Pseudorandom) : UnitSecurity := by
  intro B O ho
  let F := fun j (z : Edges j) ↦ |test j (O j) z|
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (F j) Finset.univ_nonempty
  have ht := (pseudo_iff.mp hp) _ _ (translated_size ho a)
  refine negligible_of_le ?_ (negligible_ofReal_add ht ((pseudo_iff.mp hp) _ _ ho))
  intro j
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  rw [unitGap,← test_zero,← test_zero,test_alter,add_zero]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ le_rfl
  apply (Finset.abs_expect_le _ _).trans
  exact Finset.expect_le Finset.univ_nonempty fun c _ ↦ ha j _ (Finset.mem_univ _)

theorem test_bound (D : ViewObserver k) (z : Piv) : |test k D z| ≤ 2 := by
  have ha (X : ProbComp Bool) : |Sketch.accept X| ≤ 1 := by
    rw [Sketch.accept,abs_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [test_eq]
  apply (abs_sub _ _).trans
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (ha _) (ha _)

abbrev Choice (j : ℕ) := (Fin (dimension j) × Fin (dimension j)) × Edges j

noncomputable def variation (D : ViewObserver k) (a : Choice k) :=
  |test k D (a.2 + direction k a.1) - test k D a.2|

def Robust (O : ∀ j, ViewObserver j) : Prop :=
  ∀ t : ∀ j, Edges j, negligible (fun j ↦ ENNReal.ofReal
    (unitGap j (alter j (t j) (O j))))

theorem small_variation (O : ∀ j, ViewObserver j) (hs : Robust O) (a : ∀ j, Choice j) :
    negligible (fun j ↦ ENNReal.ofReal (variation j (O j) (a j))) := by
  let F := fun j (z : Edges j) ↦ unitGap j (alter j z (O j))
  choose t _ ht using fun j ↦ Finset.exists_max_image Finset.univ (F j) Finset.univ_nonempty
  have hn := quadratic _ (hs t)
  have hz : negligible (fun _ : ℕ ↦ ENNReal.ofReal (0:ℝ)) := by
    exact negligible_of_le (fun j ↦ by simp) hn
  refine tradeoff 1 (fun _ ↦ abs_nonneg _) hn hz ?_
  intro j _ L hL
  have hh (z) : |drift (direction j) (test j (O j)) z| ≤ F j (t j) := by
    rw [← unit_alter]
    exact ht j z (Finset.mem_univ _)
  have hb := gradient _ _ hh (test_bound j (O j)) (a j).1 (a j).2 L hL
  simp only [Fintype.card_prod,Fintype.card_fin,Polynomial.eval_one,Nat.cast_one,
    one_mul,add_zero] at hb ⊢
  exact hb

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem gap_of_unit (hl : Hard dimension) (B : Polynomial ℕ) (O : ∀ j, ViewObserver j)
    (ho : Small O B) (hs : Robust O) :
    negligible (fun j ↦ ENNReal.ofReal |Leakage.gap j
      (StoredParity.signal (native j) (publicSamples j)) (readout j (O j))|) := by
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ
    (variation j (O j)) Finset.univ_nonempty
  have ht := small_variation O hs a
  have hv := quadratic _ (negligible_ofReal_add (negligible_ofReal_add ht ht) ht)
  obtain ⟨ε,he,hu⟩ := simultaneous hl B
  refine tradeoff (size*size) (fun _ ↦ abs_nonneg _) hv (scaled (size+1) he) ?_
  intro j hj L hL
  let : NeZero L := ⟨hL.ne'⟩
  let d := variation j (O j) (a j)
  have hd : 0 ≤ d := abs_nonneg _
  have hg (p z) : |test j (O j) (z + direction j p) - test j (O j) z| ≤ d :=
    ha j (p,z) (Finset.mem_univ _)
  have hb := unit_bound j (O j) hj L (hu j _ (ho j)) (δ := d+d+d) (by positivity)
    (atom_bound j _ hj hd hg)
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq,mul_left_comm (L:ℝ)]
  exact hb

theorem pseudo_of_unit (hl : Hard dimension) (hs : UnitSecurity) : Pseudorandom := by
  apply pseudo_iff.mpr
  intro B O ho
  exact gap_of_unit hl B O ho (fun t ↦ hs _ _ (translated_size ho t))

theorem circular_iff_unit (hl : Hard dimension) : Circular ↔ UnitSecurity :=
  ⟨fun hc ↦ unit_of_pseudo (pseudorandom_of_oneWay ((circular_iff_oneWay hl).mp hc)),
    fun hs ↦ (circular_iff_oneWay hl).mpr (pseudorandom_iff_oneWay.mp (pseudo_of_unit hl hs))⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
