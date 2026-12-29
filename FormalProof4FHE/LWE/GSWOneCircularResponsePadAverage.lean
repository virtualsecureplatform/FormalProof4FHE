import FormalProof4FHE.LWE.GSWOneCircularFixedBlockSecurity

/-! # Public response pads and ordinary column permutations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponsePad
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
open FirstSample (gap)
open Tangent.Clique.Direct.Square (mix_score)

open NativePublic (run permute move bump move_run)
open FixedBlock (fixed clear)

/-! ## Uniformly shifting a response by a multiple of a public power -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "price" => FirstMask.price d n (width k)
local notation "Col" => Fin n

def translated (c : Col) (u : R) (F : Test) : Test := fun X ↦ F (X + bump c u)

def blind (h : R) (c : Col) (F : Test) : Test :=
  Color.mix fun u : R ↦ translated c (h*u) F

noncomputable def distance (P : ProbComp Tr) (h : R) (c : Col) (F : Test) :=
  |score P F - score P (blind h c F)|

theorem add (c : Col) (u v : R) (F : Test) :
    translated c u (translated c v F) = translated c (u+v) F := by
  have ht : (bump c u : Tr) + bump c v = bump c (u+v) :=
    Prod.ext (zero_add _) (Pi.single_add _ _ _).symm
  funext X
  simp only [translated,add_assoc,ht]

theorem invariant (P : ProbComp Tr) (h : R) (c : Col) (F : Test) (u : R) :
    score P (blind h c (translated c (h*u) F)) = score P (blind h c F) := by
  simp only [blind,mix_score,add,← mul_add]
  exact Fintype.expect_equiv (Equiv.addRight u) _ _ fun _ ↦ rfl

theorem pulse (P : ProbComp Tr) (h : R) (c : Col) (F : Test) (u : R) :
    gap P (Pi.single c (h*u)) F ≤ distance P h c F + distance P h c (translated c (h*u) F) := by
  rw [distance,distance,invariant,abs_sub_comm (score P (translated c (h*u) F))]
  exact abs_sub_le _ _ _

theorem to_average (P : ProbComp Tr) (h : R) (c : Col) (F : Test) {δ : ℝ}
    (hd : ∀ u : R, gap P (Pi.single c (h*u)) F ≤ δ) : distance P h c F ≤ δ := by
  rw [distance,blind,mix_score]
  conv_lhs =>
    arg 1
    lhs
    rw [← Finset.expect_const (ι := R) Finset.univ_nonempty (score P F)]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ hd u)

theorem insert_cost (z : Tr) {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture S (fun X ↦ F (X+z)) (price+a) :=
  NativeCoupled.compose _ (bundle (FirstMask.plus_size z)) hf

theorem blind_cost (h : R) (c : Col) {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture S (blind h c F) (price+a) :=
  JointCompression.mixture ($ᵗ R) (D := fun u ↦ translated c (h*u) F)
    (fun _ ↦ insert_cost _ hf)

end

/-! ## Switching the challenge between two ordinary positions -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "Block" => Finset (Fin d)
local notation "Col" => Fin n

def swap (a j : Col) (F : Test) : Test := F ∘ permute (Equiv.swap a j)

theorem permute_cost (a j : Col) {r : ℕ} {F : Test} (hf : Mixture S F r) :
    Mixture S (swap a j F) r := by
  let π := Equiv.swap a j
  have hw : Builds S (pull (permute π) S) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨o,c,t⟩,rfl⟩,rfl⟩
    refine ⟨(o,π c,t),?_⟩
    cases o <;> rfl
  have hh := NativeCoupled.compose (permute π) hw hf
  rw [zero_add] at hh
  exact hh

theorem given_run (χ : ProbComp R) (Z : Tag) (s : Ks) (F : Test) :
    score (given χ Z s) F = run χ s (0,Z s) F := by
  have hz (X : Tr) : X + (0,Z s) = PackedOrdinary.shift (Z s) X := Prod.ext (add_zero _) rfl
  simp only [score,given,map_eq_bind_pure_comp,bind_assoc,LawfulMonad.pure_bind,
    Function.comp_def,NativePublic.run,hz]

theorem replace (χ : ProbComp R) (Z : Tag) (U : Block) (a j : Col) (F : Test)
    (ha : ∀ s, Z (clear U s) a = 0) (hj : ∀ s, Z (clear U s) j = 0) :
    score (fixed χ Z U) (swap a j F) = score (fixed χ Z U) F := by
  rw [FixedBlock.marginal,FixedBlock.marginal]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  let π := Equiv.swap a j
  let t := clear U s
  have he : permute π (0,Z t) = ((0,Z t) : Tr) := by
    refine Prod.ext rfl (funext fun c ↦ ?_)
    change Z t (π c) = Z t c
    by_cases h : c = a
    · simp [π,h,t,ha,hj]
    by_cases h' : c = j
    · simp [π,h',t,ha,hj]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have hm := move_run χ t (0,Z t) F π 0
  rw [he,add_zero] at hm
  rw [show move π 0 F = swap a j F by funext X; simp [move,swap,π]] at hm
  rw [given_run,given_run]
  exact hm

theorem switched (χ : ProbComp R) (Z : Tag) (U : Block) (a j : Col) (u : R) (F : Test)
    (ha : ∀ s, Z (clear U s) a = 0) (hj : ∀ s, Z (clear U s) j = 0) :
    gap (fixed χ Z U) (Pi.single a u) (swap a j F) =
      gap (fixed χ Z U) (Pi.single j u) F := by
  have ht : (fun X ↦ swap a j F (X + (0,Pi.single a u))) =
      swap a j (fun X ↦ F (X + (0,Pi.single j u))) := by
    funext X
    change F (permute (Equiv.swap a j) (X+bump a u)) =
      F (permute (Equiv.swap a j) X + bump j u)
    rw [NativePublic.permute_add,NativePublic.permute_bump]
  rw [gap,gap,replace χ Z U a j F ha hj,ht,replace χ Z U a j _ ha hj]

end

/-! ## Masking all corrections by independent high shifts -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "price" => FirstMask.price d n (width k)
local notation "source" => PackedTriangle.source
local notation "Col" => Fin n

open NativePublic (front front_succ)

def all (h : R) (F : Test) : Test := Color.mix fun v : Ys ↦ fun X ↦ F (X+(0,h • v))

def part (h : R) (F : Test) (t : ℕ) (v : Ys) : Test :=
  fun X ↦ F (X + front t (h • v))

noncomputable def stage (P : ProbComp Tr) (h : R) (F : Test) (t : ℕ) :=
  𝔼 v : Ys, score P (part h F t v)

theorem step (P : ProbComp Tr) (h : R) (F : Test) (c : Col) :
    stage P h F c.val - stage P h F (c.val+1) =
      𝔼 v : Ys, 𝔼 u : R, (score P (part h F c.val v) -
        score P (translated c (h*u) (part h F c.val v))) := by
  have ht (v : Ys) (u : R) :
      translated c (h*u) (part h F c.val v) =
        part h F (c.val+1) (Function.update v c u) := by
    have hh : h • Function.update v c u = Function.update (h • v) c (h*u) := by
      funext j
      by_cases hj : j = c <;> simp [hj]
    funext X
    simp only [translated,part,add_assoc,front_succ,hh]
  simp only [stage,ht,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [NativeColumn.update_mean c (fun v ↦ score P (part h F (c.val+1) v))]

theorem start (P : ProbComp Tr) (h : R) (F : Test) :
    stage P h F 0 = score P F := by
  have hv (v : Ys) : part h F 0 v = F := by
    funext X
    simp [part,show (front 0 (h • v) : Tr) = 0 by
      exact Prod.ext rfl (funext fun j ↦ by simp [front])]
  simp only [stage,hv,Finset.expect_const Finset.univ_nonempty]

theorem last (P : ProbComp Tr) (h : R) (F : Test) :
    stage P h F n = score P (all h F) := by
  rw [stage,all,mix_score]
  exact Finset.expect_congr rfl fun v _ ↦ by
    unfold part front
    simp only [Fin.isLt,ite_true]

theorem telescope (P : ProbComp Tr) (h : R) (F : Test) {δ : ℝ}
    (hd : ∀ (c : Col) (v : Ys) (u : R), gap P (Pi.single c (h*u)) (part h F c.val v) ≤ δ) :
    |score P F - score P (all h F)| ≤ (n:ℝ)*δ := by
  have he := Finset.sum_range_sub' (stage P h F) n
  rw [← Fin.sum_univ_eq_sum_range,start,last] at he
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ δ) ?_).trans_eq (by simp))
  intro c _
  rw [step]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ hd c v u)

theorem all_cost (h : R) {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture S (all h F) (price+a) :=
  JointCompression.mixture ($ᵗ Ys) (D := fun v X ↦ F (X+(0,h • v)))
    (fun _ ↦ insert_cost _ hf)

theorem untag (χ : ProbComp R) (Z : Tag) (h : R)
    (hz : ∀ s, ∃ v : Ys, Z s = h • v) (F : Test) :
    score (source χ Z) (all h F) = score (source χ (0 : Tag)) (all h F) := by
  rw [FirstParity.marginal,FirstParity.marginal]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  obtain ⟨v,hv⟩ := hz s
  rw [all,mix_score,mix_score]
  refine Fintype.expect_equiv (Equiv.addLeft v) _ _ fun u ↦ ?_
  simp only [given_run,NativePublic.run,Pi.zero_apply,hv,Equiv.coe_addLeft,add_assoc,
    Prod.mk_add_mk,add_zero,zero_add,smul_add]

theorem uniform (h : R) (F : Test) : score ideal (all h F) = score ideal F := by
  simp only [all,mix_score,TableParity.translated,Finset.expect_const Finset.univ_nonempty]

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponsePad
