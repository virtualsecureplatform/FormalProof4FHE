import FormalProof4FHE.LWE.GSWOneCircularFirstParityColumn

/-! # Parity success and the gate budget including the public subset -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstParity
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

open NativeMeasure (countAt parity)

/-! ## The exact excess probability for the parity of any selected coordinates -/

section

open Tangent.Clique.Direct.Square (mix_score)

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "W" => width k
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
variable (c : Fin n)

local instance : NeZero (width k) := ⟨by unfold width scale; positivity⟩

def guess (F : Test) (v : R) (x : Ks) :=
  Color.mix fun j : Fin W ↦ query c x j F v

noncomputable def correctly {X : Type} (P : ProbComp X) (F : X → ProbComp Bool) (a : Bool) :=
  Pr[= a | P >>= F].toReal

theorem correct_eq {X : Type} (P : ProbComp X) (F : X → ProbComp Bool) (a : Bool) :
    correctly P F a = if a then score P F else 1 - score P F := by
  cases a
  · exact IntervalCover.Circuit.Gates.Decode.complement _
  rfl

theorem sign (s x : Ks) : (-1:ℝ)^countAt x s = if parity x s then -1 else 1 := by
  rw [← NativeDiagonal.signs]
  simp only [Parity.walsh,Int.cast_prod,countAt,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i
  cases s i <;> cases x i <;> simp [Parity.bitSign]

theorem average (χ : ProbComp R) (Z : Tag) (s x : Ks) (F : Test) (v : R) :
    score (given χ Z s) (guess c F v x) =
      1/2 + (-1:ℝ)^countAt x s * ((profile c χ Z s F v - profile c χ Z s F 0)/(2*W)) := by
  rw [guess,mix_score]
  simp only [query_eq,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect,← Finset.expect_div,Fintype.expect_eq_sum_div_card,total,
    Fintype.card_fin]
  ring

theorem at_secret (χ : ProbComp R) (Z : Tag) (s x : Ks) (F : Test) (v : R) :
    correctly (given χ Z s) (guess c F v x) (parity x s) = 1/2 +
      (score (given χ Z s) F - score (given χ Z s) (fun X ↦ F (X + offset c v)))/(2*W) := by
  have h₀ : profile c χ Z s F 0 = score (given χ Z s) F := by
    have hh : (offset c (0:R) : Tr) = 0 := Prod.ext rfl (by simp [offset])
    simp [profile,hh]
  rw [correct_eq,average,h₀,sign,profile]
  cases parity x s <;> simp <;> ring

noncomputable def success (χ : ProbComp R) (Z : Tag) (D : Ks → Tr → ProbComp Bool) :=
  𝔼 x, 𝔼 s, correctly (given χ Z s) (D x) (parity x s)

theorem excess (χ : ProbComp R) (Z : Tag) (F : Test) (v : R) :
    success χ Z (guess c F v) - 1/2 =
      (score (PackedTriangle.source χ Z) F -
        score (PackedTriangle.source χ Z) (fun X ↦ F (X + offset c v)))/(2*W) := by
  rw [success,marginal,marginal]
  simp only [at_secret,Finset.expect_const Finset.univ_nonempty,Finset.expect_add_distrib,
    ← Finset.expect_div,Finset.expect_sub_distrib,add_sub_cancel_left]

end

end

/-! ## One circuit for a public subset and a table -/

section

variable {X : Type} {A : Signals X} {a : ℕ} {F G : X → ProbComp Bool}

theorem applied {Y : Type} (p q : X → Y → ProbComp Bool) (y : X → Y) :
    (fun x ↦ blend (p x) (q x) (y x)) = blend (fun x ↦ p x (y x)) (fun x ↦ q x (y x)) := by
  funext x
  unfold blend Color.mix
  apply congrArg (Bind.bind ($ᵗ Bool))
  funext b
  cases b <;> rfl

theorem blend_cost (hf : Mixture A F a) (hg : Mixture A G a) :
    Mixture A (blend F G) (a+1) := by
  refine JointCompression.mixture ($ᵗ Bool)
    (D := fun b ↦ if b then F else FirstStable.no G) ?_
  intro b
  cases b
  · exact FirstStable.flip hg
  obtain ⟨I,hI,p,f,hp,ht,hs,he⟩ := hf
  exact ⟨I,hI,p,f,hp,ht,fun i ↦ (hs i).budget (Nat.le_succ _),he⟩

end

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
variable (c : Fin n)
local notation "In" => Bits d × BatchTranscript (ZMod (modulus k)) d n
local notation "cost" => scaleCost (width k) + adder (width k)

def joint (k d n : ℕ) : Signals (Bits d × BatchTranscript (ZMod (modulus k)) d n) :=
  pull Prod.snd (batch (modulus k) d n (width k)) ∪ Set.range (fun i ↦ fun y ↦ y.1 i)
local notation "A" => joint k d n

theorem load : BatchSize A W Prod.snd 0 := by
  constructor
  · intro i t
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact Or.inl ⟨_,⟨(some i,t,u),rfl⟩,rfl⟩
  intro t
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  exact Or.inl ⟨_,⟨(none,t,u),rfl⟩,rfl⟩

theorem bump_cost (j : ℕ) (z : R) :
    BatchSize A W (fun y : In ↦ y.2 + bump c y.1 j z) (cost) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hw : W ≤ scaleCost W := Nat.le_mul_of_pos_right _ (by unfold adder width scale; positivity)
  constructor
  · intro i t
    have hb : Builds A {fun y : In ↦ y.1 i} 0 := single (Or.inr ⟨i,rfl⟩)
    have ht := IntervalCover.Circuit.Gates.Validation.select hb
      (constant (w := W) ((Pi.single c ((2:R)^j) : Ys) t))
    have he (y : In) : (bump c y.1 j z).1 i t =
        if y.1 i then (Pi.single c ((2:R)^j) : Ys) t else 0 := by
      cases hx : y.1 i <;> simp [bump,binaryEmbed,hx]
    simp only [Prod.fst_add,Matrix.add_apply,he]
    exact (plus hq (load.mask i t) ht).budget (by omega)
  intro t
  exact (plus hq (load.body t) (constant ((Pi.single c z : Ys) t))).budget (by omega)

variable {a : ℕ} {F : BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool}
local notation "fee" => FirstMask.price d n (width k) + a

theorem shifted_cost (hf : Mixture S F a) (j : ℕ) (z : R) :
    Mixture A (fun y : In ↦ shifted c y.1 j F z y.2) (fee) := by
  let h := fun u : R ↦ fun y : In ↦ F (y.2 + bump c y.1 j (z + 2^(j+1)*u))
  exact JointCompression.mixture ($ᵗ R) (D := h) fun u ↦
    NativeCoupled.compose _ (bundle (bump_cost c j (z + 2^(j+1)*u))) hf

theorem one_cost (hf : Mixture S F a) (j : ℕ) (z : R) :
    Mixture A (fun y : In ↦ one c y.1 j F z y.2) ((fee)+1) := by
  rw [show (fun y : In ↦ one c y.1 j F z y.2) = _ from applied
    (fun y : In ↦ shifted c y.1 j F z) (fun y ↦ shifted c y.1 j F (z + 2^j)) Prod.snd]
  exact blend_cost (shifted_cost c hf j z) (shifted_cost c hf j (z + 2^j))

theorem query_cost (hf : Mixture S F a) (j : ℕ) (v : R) :
    Mixture A (fun y : In ↦ query c y.1 j F v y.2) ((fee)+1+1) := by
  rw [show (fun y : In ↦ query c y.1 j F v y.2) = _ from applied
    (fun y : In ↦ one c y.1 j F v) (fun y ↦ one c y.1 j F 0) Prod.snd]
  exact blend_cost (one_cost c hf j v) (one_cost c hf j 0)

local instance : NeZero (width k) := ⟨by unfold width scale; positivity⟩

theorem guess_cost (hf : Mixture S F a) (v : R) :
    Mixture A (Function.uncurry (guess c F v)) (FirstMask.gates d n W a) := by
  let h := fun j : Fin W ↦ fun y : In ↦ query c y.1 j F v y.2
  obtain ⟨I,hI,p,f,hp,ht,hs,he⟩ := JointCompression.mixture ($ᵗ Fin W)
    (D := h) (fun j ↦ query_cost c hf j v)
  exact ⟨I,hI,p,f,hp,ht,fun i ↦ (hs i).budget (by unfold FirstMask.gates; omega),he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstParity
