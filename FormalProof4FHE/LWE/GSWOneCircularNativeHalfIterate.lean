import FormalProof4FHE.LWE.GSWOneCircularNativeHalfCircuit

/-! # Reducing every response translation to addition of half the modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)
open NativePublic (bump)

/-! ## Doubling a public response offset -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
variable (R : ℕ)

variable {n m : ℕ}
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

open NativePublic (run)
variable (t : ℕ)
local notation "Marks" => Bits n → BatchTranscript (ZMod q) n m
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => loss R t n

noncomputable def value (Z : Marks) (F : Test) :=
  𝔼 s, run µ s (Z s) F

noncomputable def distance (Z : Marks) (F : Test) (j : Pos) (u : Q) :=
  |value R t Z F - value R t Z (after F j u)|

theorem step_cost (he : q = 2 * H) (j : Pos) (Z : Marks)
    (hz : ∀ s, clean j (Z s)) (F : Test) :
    |value R t Z (applyStep R j F) - value R t Z (applyTop j F)| ≤ δ :=
  uniform_average _ _ fun s ↦ whole R he j s (Z s) (hz s) F t

theorem top_value (j : Pos) (Z : Marks) (F : Test) :
    value R t Z (applyTop j F) =
      (value R t Z F + value R t Z (after F j highBit)) / 2 := by
  have ha (X : Raw) : Pr[= true | applyTop j F X].toReal =
      (Pr[= true | F X].toReal + Pr[= true | after F j highBit X].toReal) / 2 := by
    simp only [applyTop,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rw [NativeColumn.fair_coin false]
    have hb : (bump j (0:Q) : Raw) = 0 := by simp [bump]
    simp [hb,after]
  simp only [value,run,score,PartialSearch.event,ha,← Finset.expect_add_distrib,
    Finset.expect_div]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [div_eq_inv_mul,expectation_const_mul,expectation_add]

theorem step_change (he : q = 2 * H) (j : Pos) (Z : Marks)
    (hz : ∀ s, clean j (Z s)) (F : Test) :
    |value R t Z F - value R t Z (applyStep R j F)| ≤
      distance R t Z F j highBit / 2 + δ := by
  refine (abs_sub_le _ (value R t Z (applyTop j F)) _).trans (add_le_add ?_ ?_)
  · rw [top_value,distance,show ∀ a b : ℝ, a-(a+b)/2=(a-b)/2 by intros; ring,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_sub_comm]
  exact step_cost R t he j Z hz F

theorem step_offset (he : q = 2 * H) (j : Pos) (Z : Marks) (u : Q) (F : Test) :
    value R t Z (after (applyStep R j F) j (2*u)) =
      value R t Z (applyStep R j (after F j u)) := by
  simp only [value,run,score,PartialSearch.event]
  refine Finset.expect_congr rfl fun s _ ↦ congrArg (expectation _) (funext fun X ↦ ?_)
  exact equivariant R he j u F _

theorem recurrence (he : q = 2 * H) (j : Pos) (Z : Marks)
    (hz : ∀ s, clean j (Z s)) (u : Q) (F : Test) :
    distance R t Z F j u ≤
      (distance R t Z F j highBit + distance R t Z (after F j u) j highBit) / 2 +
      2*δ + distance R t Z (applyStep R j F) j (2*u) := by
  have h := step_change R t he j Z hz
  have hm := abs_sub_le (value R t Z F) (value R t Z (applyStep R j F))
    (value R t Z (after F j u))
  have hn := abs_sub_le (value R t Z (applyStep R j F))
    (value R t Z (applyStep R j (after F j u))) (value R t Z (after F j u))
  rw [abs_sub_comm (value R t Z (applyStep R j (after F j u)))] at hn
  unfold distance
  rw [step_offset R t he]
  unfold distance at h
  linarith [h F,h (after F j u)]

end

/-! ## Only the most significant response bit needs to be hidden -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
variable (R : ℕ)

variable {n m : ℕ}
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

open NativePublic (run)
variable (t : ℕ)
local notation "Marks" => Bits n → BatchTranscript (ZMod q) n m
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => loss R t n
local notation "wire" w:arg => batch q n m w

variable {w r : ℕ}

theorem enlarge {X : Type} {W : Signals X} {F : X → ProbComp Bool} {a b : ℕ}
    (hf : Mixture W F a) (h : a ≤ b) : Mixture W F b := by
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := hf
  exact ⟨I,hI,p,f,hp,ht,fun i ↦ (hf i).budget h,he⟩

theorem common {X : Type} (P : X → Prop) (f : X → ℝ) {x y z : X}
    (hx : P x) (hy : P y) (hz : P z) :
    ∃ a, P a ∧ f x ≤ f a ∧ f y ≤ f a ∧ f z ≤ f a := by
  rcases le_total (f x) (f y) with h|h
  · rcases le_total (f y) (f z) with h'|h'
    · exact ⟨z,hz,h.trans h',h',le_rfl⟩
    exact ⟨y,hy,h,le_rfl,h'⟩
  rcases le_total (f x) (f z) with h'|h'
  · exact ⟨z,hz,h',h.trans h',le_rfl⟩
  exact ⟨x,hx,le_rfl,h,h'⟩

theorem iterate_preserving (hq : q = 2^w) (hw : 0 < w) (j : Pos) (Z : Marks)
    (hz : ∀ s, clean j (Z s)) (l : ℕ) (u : Q) (hu : 2^l*u = 0)
    (F : Test) (hf : Mixture (wire w) F r)
    (I : Test → Prop) (hI : ∀ F, I F → I (applyStep R j F))
    (hA : ∀ F u, I F → I (after F j u)) (hF : I F) :
    ∃ G, I G ∧ Mixture (wire w) G (l*cost n m w + r) ∧
      distance R t Z F j u ≤ (l:ℝ) * (distance R t Z G j highBit + 2*δ) := by
  induction l generalizing r u F with
  | zero =>
    simp only [pow_zero,one_mul] at hu
    have ha : after F j (0:Q) = F := by
      funext X
      have hh : (bump j (0:Q) : Raw) = 0 := by simp [bump]
      simp [after,hh]
    exact ⟨F,hF,by simpa using hf,by simp [distance,hu,ha]⟩
  | succ l ih =>
    have hu' : 2^l*(2*u) = 0 := by rw [← mul_assoc,← pow_succ,hu]
    obtain ⟨G,hG,hg,hb⟩ := ih (2*u) hu' _ (step_size R hq hw j F hf) (hI _ hF)
    let B := (l+1)*cost n m w + r
    have hc : cost n m w + r ≤ B := by unfold B; rw [Nat.succ_mul]; omega
    have hh : Mixture (wire w) G B := enlarge hg (by unfold B; rw [Nat.succ_mul]; omega)
    obtain ⟨Y,hy,h₁,h₂,h₃⟩ := common (fun X ↦ I X ∧ Mixture (wire w) X B)
      (fun X ↦ distance R t Z X j highBit) ⟨hF,enlarge hf (by omega)⟩
      ⟨hA _ _ hF,enlarge (after_size hq j u F hf) hc⟩ ⟨hG,hh⟩
    refine ⟨Y,hy.1,hy.2,?_⟩
    have hd := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg l)
    rw [Nat.cast_succ]
    linarith [recurrence R t (even_of_width hq hw).1 j Z hz u F]

theorem iterate (hq : q = 2^w) (hw : 0 < w) (j : Pos) (Z : Marks)
    (hz : ∀ s, clean j (Z s)) (l : ℕ) (u : Q) (hu : 2^l*u = 0)
    (F : Test) (hf : Mixture (wire w) F r) :
    ∃ G, Mixture (wire w) G (l*cost n m w + r) ∧
      distance R t Z F j u ≤ (l:ℝ) * (distance R t Z G j highBit + 2*δ) := by
  obtain ⟨G,_,hG⟩ := iterate_preserving R t hq hw j Z hz l u hu F hf
    (fun _ ↦ True) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) trivial
  exact ⟨G,hG⟩

theorem random_bound (Z : Marks) (j : Pos) (F : Test) :
    ∃ u : Q, |NativePublic.difference µ Z j F| ≤ distance R t Z F j u := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun x : Q ↦ distance R t Z F j x) Finset.univ_nonempty
  refine ⟨u,?_⟩
  rw [NativePublic.difference,Finset.expect_comm]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  refine le_trans ?_ (hu x (Finset.mem_univ _))
  simp only [distance,value,NativePublic.gap,run,after,add_assoc,Finset.expect_sub_distrib]
  exact le_rfl

theorem finite_preserving (hq : q = 2^w) (hw : 0 < w) (j : Pos) (Z : Marks)
    (hz : ∀ s, clean j (Z s)) (F : Test) (hf : Mixture (wire w) F r)
    (I : Test → Prop) (hI : ∀ F, I F → I (applyStep R j F))
    (hA : ∀ F u, I F → I (after F j u)) (hF : I F) :
    ∃ G, I G ∧ Mixture (wire w) G (w*cost n m w + r) ∧
      |NativePublic.difference µ Z j F| ≤
        (w:ℝ) * (distance R t Z G j highBit + 2*δ) := by
  obtain ⟨u,hu⟩ := random_bound R t Z j F
  have hh : (2:Q)^w = 0 := by
    have h : ((2^w : ℕ) : Q) = 0 := by rw [← hq,ZMod.natCast_self]
    simpa using h
  obtain ⟨G,hG,hg,hb⟩ := iterate_preserving R t hq hw j Z hz w u (by rw [hh,zero_mul]) F hf
    I hI hA hF
  exact ⟨G,hG,hg,hu.trans hb⟩

theorem finite (hq : q = 2^w) (hw : 0 < w) (j : Pos) (Z : Marks)
    (hz : ∀ s, clean j (Z s)) (F : Test) (hf : Mixture (wire w) F r) :
    ∃ G, Mixture (wire w) G (w*cost n m w + r) ∧
      |NativePublic.difference µ Z j F| ≤
        (w:ℝ) * (distance R t Z G j highBit + 2*δ) := by
  obtain ⟨G,_,hG⟩ := finite_preserving R t hq hw j Z hz F hf
    (fun _ ↦ True) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) trivial
  exact ⟨G,hG⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
