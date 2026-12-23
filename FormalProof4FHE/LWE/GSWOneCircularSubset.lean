import FormalProof4FHE.LWE.GSWOneCircularInteraction
import Mathlib.Data.Finset.Sort

/-! # A uniform subset of independent messages in the original layout -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Interaction
open Restriction Prediction GSWSampling GSWStoredSecurityView Extrapolate

variable {n d q : ℕ} [NeZero q]

def inside {S : Groups n} (h : d ≤ S.card) :=
  Finset.univ.map ((Fin.castLEEmb h).trans (S.orderEmbOfFin rfl).toEmbedding)

theorem inside_card {S : Groups n} (h : d ≤ S.card) : (inside h).card = d := by
  simp [inside]

theorem inside_sub {S : Groups n} (h : d ≤ S.card) : inside h ⊆ S := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact (S.orderIsoOfFin rfl (Fin.castLE h i)).property

def layout {S : Groups n} (h : d ≤ S.card) : Fin d ⊕ Fin (n-d) ≃ Fin n :=
  let T := inside h
  let hT : Tᶜ.card = n-d := by simp [Finset.card_compl, T, inside_card]
  let right : Fin (n-d) ≃ {i : Fin n // i ∉ T} :=
    (Tᶜ.orderIsoOfFin hT).toEquiv.trans (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl))
  (Equiv.sumCongr (T.orderIsoOfFin (inside_card h)).toEquiv right).trans
    (Equiv.sumCompl (fun i ↦ i ∈ T))

def replace (S : Groups n) (s r : Bits n) := fun i ↦ if i ∈ S then r i else s i

theorem independent {S : Groups n} (h : d ≤ S.card)
    (a : Bits d) (b : Bits (n-d)) (r : Bits n) :
    replace S (join (layout h) Bool (a,b)) r =
      replace S (join (layout h) Bool (fun _ ↦ false,b)) r := by
  funext i
  obtain ⟨t, rfl⟩ := (layout h).surjective i
  cases t with
  | inl u =>
    have hu : layout h (.inl u) ∈ S :=
      inside_sub h (((inside h).orderIsoOfFin (inside_card h)) u).property
    simp [replace, hu]
  | inr u => simp [replace, join]

variable (h : d ≤ n) (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q) (p : ℕ)
  (D : Observer g n p)
local notation "M" => errorCount g n p

def control (S : Groups n) (s : Bits n) (X : BatchTranscript (ZMod q) n M) : ProbComp Bool := do
  let r ← $ᵗ Bits n
  D (storeTranscript g (X + stamp g p (replace S s r)))

def hybrid (S : Groups n) :=
  Pair.instanceDraw n M χ >>= fun x ↦ control g p D S x.1 x.2

noncomputable def gap (S : Groups n) :=
  (Pr[= true | hybrid χ g p D S]).toReal - (Pr[= true | zero g n p χ >>= D]).toReal

theorem initial_gap : |mean (gap χ g p D) 0| = advantage g n p χ D := by
  have he : hybrid χ g p D ∅ = sequence g p χ D 0 := by
    have hz (s r : Bits n) : replace ∅ s r = mix 0 s r := by funext i; simp [replace, mix]
    simp only [hybrid, Prediction.sequence, Prediction.stage, view, control, hz]
  simp [mean, layer, gap, he, advantage, ProbComp.boolDistAdvantage,
    probOutput_congr (rfl : true = true) (initial g p χ D)]

def single (S : Groups n) : Prefix.Test q d M :=
  if hs : d ≤ S.card then Prefix.padWith (layout hs) (control g p D S)
  else base h g p D

set_option maxHeartbeats 600000 in
theorem single_eq (S : Groups n) (hs : d ≤ S.card) :
    let L := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    delta L U (single h g p D S) - delta L U (base h g p D) = gap χ g p D S := by
  have hr := Prefix.realWith (layout hs) χ (control g p D S) (by
    intro a b
    funext X
    unfold control
    congr 1
    funext r
    rw [independent hs a b r])
  have hu : evalDist (LearningWithErrors.randomExperiment (binary d M χ)
      (single h g p D S)) = evalDist (LearningWithErrors.randomExperiment
        (binary d M χ) (base h g p D)) := by
    rw [single, dite_eq_left hs, base, Prefix.uniformWith, Prefix.uniform_law]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    unfold control
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bits n) (by simp)]
    refine evalDist_bind_congr' _ fun r ↦ ?_
    let E := Equiv.addRight (stamp g p (replace S (join (layout hs) Bool (fun _ ↦ false,b)) r))
    exact evalDist_bind_bijective_uniform_cross E E.bijective (liftObserver g n p D)
  have hb := Prefix.plain h χ g p D
  unfold LearningWithErrors.realExperiment at hr hb
  unfold LearningWithErrors.randomExperiment at hu
  dsimp only
  unfold delta score
  rw [probOutput_congr rfl hu, single, dite_eq_left hs, probOutput_congr rfl hr,
    base, probOutput_congr rfl hb]
  rw [sub_sub_sub_cancel_right]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Interaction
