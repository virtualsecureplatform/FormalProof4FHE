import FormalProof4FHE.LWE.GSWOneCircularSharedMomentSecurity

/-! # Fixing a block of secret bits by public circuit transformations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FixedBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open FirstParity (given)
open FirstSample (off restore gap)
open FirstMask (Moves)
open Tangent.Clique.Direct.Square (mix_score)
open IntervalCover.Circuit.Gates.Decode (budget)

/-! ## Fixing another coordinate without changing the error law -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Block" => Finset (Fin d)
local notation "source" => PackedTriangle.source

def clear (U : Block) (s : Ks) : Ks := fun i ↦ if i ∈ U then false else s i

theorem zero (U : Block) (s : Ks) {i : Fin d} (hi : i ∈ U) : clear U s i = false :=
  ite_eq_left hi

theorem insert_off (U : Block) (i : Fin d) (s : Ks) :
    clear (insert i U) s = clear U (off i s) := by
  funext j
  by_cases h : j = i <;> simp [clear,off,h]

theorem split (U : Block) {i : Fin d} (hi : i ∉ U) (f : Ks → ℝ) :
    (𝔼 s, f (clear U s)) = 𝔼 s,
      (f (clear (insert i U) s) + f (Prediction.toggle i (clear (insert i U) s))) / 2 := by
  have ht (s : Ks) : clear U (Prediction.toggle i s) = Prediction.toggle i (clear U s) := by
    funext j
    by_cases h : j = i <;> simp [Prediction.toggle,h,hi,clear]
  rw [← FirstSample.fair i (fun s ↦ f (clear U s))]
  simp only [insert_off,ht]

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

def fixed (U : Block) : ProbComp Tr := do
  let s ← $ᵗ Ks
  given χ Z (clear U s)

theorem marginal (U : Block) (F : Test) :
    score (fixed χ Z U) F = 𝔼 s, score (given χ Z (clear U s)) F := by
  rw [score,fixed,bind_assoc,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rfl

theorem empty (F : Test) : score (fixed χ Z ∅) F = score (source χ Z) F := by
  rw [marginal,FirstParity.marginal]
  exact Finset.expect_congr rfl fun s _ ↦ by
    rw [show clear ∅ s = s by funext t; simp [clear]]

variable {Z} {U : Finset (Fin d)} {i : Fin d}

theorem step (hi : i ∉ U) {C : As} (hc : Moves i Z C) (F : Test) :
    score (fixed χ Z (insert i U)) (FirstSample.view i C F) = score (fixed χ Z U) F := by
  rw [marginal,marginal,split U hi (fun s ↦ score (given χ Z s) F)]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [FirstSample.view,mix_score,NativeColumn.fair_coin false]
  simp only [Bool.false_eq_true,ite_false,Bool.not_false,ite_true,FirstSample.with_bit i χ hc _
    (zero _ s (Finset.mem_insert_self i U))]

theorem other (hi : i ∉ U) (F : Test) :
    score (fixed χ Z U) (FirstSample.average i F) =
      (score (fixed χ Z (insert i U)) F + score ideal F) / 2 := by
  rw [marginal,split U hi (fun s ↦ score (given χ Z s) (FirstSample.average i F)),marginal]
  have ho (s : Ks) := zero (insert i U) s (Finset.mem_insert_self i U)
  have ht (s : Ks) : Prediction.toggle i (clear (insert i U) s) i = true := by
    simp [Prediction.toggle,ho s]
  simp only [FirstSample.keep i χ Z _ (ho _),FirstSample.vanish i χ Z _ (ht _),
    ← Finset.expect_div,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]

theorem one (hi : i ∉ U) {C : As} (hc : Moves i Z C) (v : Ys) (F : Test) :
    gap (fixed χ Z (insert i U)) v (FirstSample.view i C F) = gap (fixed χ Z U) v F := by
  rw [gap,gap,FirstSample.commutes,step χ hi hc,step χ hi hc]

theorem double (hi : i ∉ U) (v : Ys) (F : Test) :
    gap (fixed χ Z (insert i U)) v F = 2 * gap (fixed χ Z U) v (FirstSample.average i F) := by
  rw [gap,gap,FirstSample.commute,other χ hi,other χ hi,TableParity.translated]
  conv_rhs => lhs; rw [← abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← abs_mul]
  congr 1
  ring

end

/-! ## Linear growth of both transformations in the block size -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Block" => Finset (Fin d)
local notation "price" => FirstMask.price d n (width k)
local notation "source" => PackedTriangle.source

theorem cost {a : ℕ} {F : Test} (i : Fin d) (C : As) (hf : Mixture S F a) :
    Mixture S (FirstSample.view i C F) (price + a) := by
  refine JointCompression.mixture ($ᵗ Bool)
    (D := fun b ↦ if b then F ∘ restore i C else F) ?_
  intro b
  cases b
  · exact budget hf (Nat.le_add_left _ _)
  exact NativeCoupled.compose _ (bundle (FirstSample.size i C)) hf

theorem cost_back {a : ℕ} {F : Test} (i : Fin d) (hf : Mixture S F a) :
    Mixture S (FirstSample.average i F) (price + a) := by
  let h := fun y : Ys ↦ fun X ↦ F (X + FirstParity.bump y (FirstSample.pick i) 0 0)
  exact JointCompression.mixture ($ᵗ Ys) (D := h) (fun y ↦ NativeCoupled.compose _
    (bundle (FirstMask.plus_size (FirstParity.bump y (FirstSample.pick i) 0 0))) hf)

theorem uniform (i : Fin d) (C : As) (F : Test) :
    score ideal (FirstSample.view i C F) = score ideal F := by
  have h : score ideal (F ∘ restore i C) = score ideal F := by
    let E : Tr ≃ Tr := ⟨restore i C,FirstMask.remove i C,fun X ↦ by
      simp [restore,FirstMask.remove],FirstSample.insert i C⟩
    simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    exact Fintype.expect_equiv E _ _ fun _ ↦ rfl
  rw [FirstSample.view,mix_score,NativeColumn.fair_coin false]
  simp [h]

theorem uniform_back (i : Fin d) (F : Test) :
    score ideal (FirstSample.average i F) = score ideal F := by
  simp only [FirstSample.average,mix_score,TableParity.translated,
    Finset.expect_const Finset.univ_nonempty]

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

noncomputable def distance (P : ProbComp Tr) (F : Test) :=
  |score P F - score ideal F|

theorem unshifted {U : Block} {i : Fin d} (hi : i ∉ U) (F : Test) :
    distance (fixed χ Z (insert i U)) F =
      2 * distance (fixed χ Z U) (FirstSample.average i F) := by
  rw [distance,distance,uniform_back,other χ hi]
  conv_rhs => lhs; rw [← abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← abs_mul]
  congr 1
  ring

theorem forward (U : Block) (hc : ∀ i, ∃ C, Moves i Z C)
    (F : Test) :
    ∃ G : Test, (∀ a, Mixture S F a → Mixture S G (U.card * price + a)) ∧
      distance (fixed χ Z U) G = TableParity.dist χ Z F ∧
      ∀ v : Ys, gap (fixed χ Z U) v G = gap (source χ Z) v F := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨F,fun _ h ↦ by simpa,by rw [distance,TableParity.dist,empty],fun v ↦ by rw [gap,gap,empty,empty]⟩
  | @insert i U hi ih =>
    obtain ⟨G,hg,hd,hv⟩ := ih
    obtain ⟨C,hm⟩ := hc i
    refine ⟨FirstSample.view i C G,?_,?_,fun v ↦ (one χ hi hm v G).trans (hv v)⟩
    · intro a hf
      rw [Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm (_ * price),add_assoc]
      exact cost i C (hg a hf)
    rw [← hd,distance,distance,uniform,step χ hi hm]

theorem backward (U : Block) {a : ℕ} {F : Test} (hf : Mixture S F a) :
    ∃ G : Test, Mixture S G (U.card * price + a) ∧
      distance (fixed χ Z U) F = (2:ℝ)^U.card * TableParity.dist χ Z G ∧
      ∀ v : Ys, gap (fixed χ Z U) v F = (2:ℝ)^U.card * gap (source χ Z) v G := by
  induction U using Finset.induction_on generalizing a F with
  | empty =>
    refine ⟨F,by simpa,?_,?_⟩
    · rw [distance,TableParity.dist,empty,Finset.card_empty,pow_zero,one_mul]
    intro v
    rw [gap,gap,empty,empty,Finset.card_empty,pow_zero,one_mul]
  | @insert i U hi ih =>
    obtain ⟨G,hg,hd,hv⟩ := ih (cost_back i hf)
    rw [Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul,add_assoc,pow_succ']
    refine ⟨G,hg,?_,?_⟩
    · rw [unshifted χ Z hi,hd,mul_assoc]
    intro v
    rw [double χ hi,hv,mul_assoc]

end

end FormalProof4FHE.LWE.GSWOneCircular.FixedBlock
