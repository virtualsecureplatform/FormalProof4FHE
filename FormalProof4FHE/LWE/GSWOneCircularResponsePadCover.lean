import FormalProof4FHE.LWE.GSWOneCircularResponsePadAverage

/-! # Transferring the first challenge to every column at bounded cost -/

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

open FirstSample (gap)
open FirstMask (Moves)
open Tangent.Clique.Direct.Square (mix_score)
open IntervalCover.Circuit.Gates.Decode (budget)

open NativePublic (bump)
open FixedBlock (fixed clear)

/-! ## The first padded column controls all the others -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "Block" => Finset (Fin d)
local notation "price" => FirstMask.price d n (width k)
local notation "source" => PackedTriangle.source
local notation "Col" => Fin n

def Protected (P : ProbComp Tr) (h : R) (c : Col) (r : ℕ) (δ : ℝ) :=
  ∀ F : Test, Mixture S F r → distance P h c F ≤ δ

def Joint (Z : Tag) (a : Col) :=
  ∀ j : Col, ∃ U : Block, U.card ≤ 2 ∧ (∀ s, Z (clear U s) a = 0) ∧
    ∀ s, Z (clear U s) j = 0

theorem covering (h : ℕ) (a : Triangle.Index d) :
    Joint (k := k) (Triangle.signal h) a := by
  intro j
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers a
  obtain ⟨i,t,hit,rfl⟩ := Triangle.covers j
  refine ⟨{x,i},(Finset.card_insert_le _ _).trans (by simp),?_,?_⟩
  · intro s
    simp [Triangle.signal_rank,binaryEmbed,clear]
  intro s
  simp [Triangle.signal_rank,binaryEmbed,clear]

theorem multiple (h : ℕ) (s : Ks) :
    ∃ v : Fin (d.choose 2) → R, Triangle.signal (q := modulus k) h s = (2:R)^h • v := by
  let v := fun c : Triangle.Index d ↦ if ∃ i j : Fin d, ∃ w : i < j, Triangle.rank i j w = c ∧
    s i = true ∧ s j = true then (-1:R) else 0
  refine ⟨v,funext fun c ↦ ?_⟩
  simp only [Triangle.signal,Pi.smul_apply,smul_eq_mul,v]
  split <;> simp

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
  (h : ZMod (modulus k)) (a : Fin n)

theorem single (hm : ∀ i, ∃ C, Moves i Z C) (ha : Joint Z a)
    {r : ℕ} {δ : ℝ} (hp : Protected (source χ Z) h a (5*price+r) δ)
    {F : Test} (hf : Mixture S F r) (j : Col) (u : R) :
    gap (source χ Z) (Pi.single j (h*u)) F ≤ 4*(δ+δ) := by
  obtain ⟨U,hc,h₀,h₁⟩ := ha j
  obtain ⟨G,hg,_,hv⟩ := FixedBlock.forward χ Z U hm F
  obtain ⟨H,hH,_,ht⟩ := FixedBlock.backward χ Z U (permute_cost a j (hg r hf))
  rw [← hv,← switched χ Z U a j _ G h₀ h₁,ht]
  have hl : U.card * price ≤ 2*price := Nat.mul_le_mul_right _ hc
  have hh : gap (source χ Z) (Pi.single a (h*u)) H ≤ δ+δ := by
    refine (pulse _ h _ _ u).trans (add_le_add (hp _ (budget hH ?_)) (hp _ ?_))
    · omega
    exact budget (insert_cost (bump a (h*u)) hH) (by omega)
  have hu : (2:ℝ)^U.card ≤ 4 := (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hc).trans
    (by norm_num)
  exact mul_le_mul hu hh (abs_nonneg _) (by norm_num)

theorem finite (hm : ∀ i, ∃ C, Moves i Z C) (ha : Joint Z a)
    (hz : ∀ s, ∃ v : Ys, Z s = h • v)
    {r : ℕ} {δ ε : ℝ} (hp : Protected (source χ Z) h a (6*price+r) δ)
    (ho : TableParity.Near χ (0 : Tag) (price+r) ε) :
    TableParity.Near χ Z r ((n:ℝ)*(4*(δ+δ)) + ε) := by
  intro F hf
  have hl : |score (source χ Z) F - score (source χ Z) (all h F)| ≤ (n:ℝ)*(4*(δ+δ)) := by
    refine telescope _ _ _ fun c v u ↦ single χ Z h a hm ha ?_
      (insert_cost (NativePublic.front c.val (h • v)) hf) c u
    rwa [show 5*price+(price+r) = 6*price+r by omega]
  refine (abs_sub_le _ (score (source χ Z) (all h F)) _).trans (add_le_add hl ?_)
  have hs := ho _ (all_cost h hf)
  rw [TableParity.dist,uniform,← untag χ Z h hz] at hs
  exact hs

end

/-! ## A high response pad after fixing a block of bits -/

section

variable {k d n : ℕ}
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "price" => FirstMask.price d n (width k)
local notation "source" => PackedTriangle.source

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
  (U : Finset (Fin d)) (h : ZMod (modulus k)) (a : Fin n)

theorem restore (hm : ∀ i, ∃ C, Moves i Z C) {r : ℕ} {δ : ℝ}
    (hp : Protected (fixed χ Z U) h a ((U.card+1)*price+r) δ) :
    Protected (source χ Z) h a r (δ+δ) := by
  intro F hf
  obtain ⟨G,hg,_,hv⟩ := FixedBlock.forward χ Z U hm F
  have hc := hg r hf
  rw [Nat.add_mul,one_mul,add_comm (_*price),add_assoc] at hp
  apply to_average
  intro u
  rw [← hv]
  exact (pulse _ h _ _ u).trans (add_le_add (hp _ (budget hc (Nat.le_add_left _ _)))
    (hp _ (insert_cost (bump a (h*u)) hc)))

theorem fixed_close {r : ℕ} {δ : ℝ} (hp : TableParity.Near χ Z (U.card*price+r) δ) :
    ∀ F : Test, Mixture S F r → FixedBlock.distance (fixed χ Z U) F ≤ (2:ℝ)^U.card * δ := by
  intro F hf
  obtain ⟨G,hg,he,_⟩ := FixedBlock.backward χ Z U hf
  rw [he]
  exact mul_le_mul_of_nonneg_left (hp _ hg) (by positivity)

theorem near {r : ℕ} {δ : ℝ} (hp : TableParity.Near χ Z ((U.card+1)*price+r) δ) :
    Protected (fixed χ Z U) h a r ((2:ℝ)^U.card * (δ+δ)) := by
  intro F hf
  have he : (U.card+1)*price+r = U.card*price+(price+r) := by rw [Nat.add_mul,one_mul,add_assoc]
  rw [he] at hp
  have ht := fixed_close χ Z U hp
  have hb := ht _ (blind_cost h a hf)
  have hi : score ideal (blind h a F) = score ideal F := by
    rw [blind,mix_score]
    exact (Finset.expect_congr rfl fun u _ ↦ TableParity.translated F (bump a (h*u))).trans
      (Finset.expect_const Finset.univ_nonempty _)
  rw [FixedBlock.distance,hi,abs_sub_comm] at hb
  rw [mul_add]
  exact (abs_sub_le _ (score ideal F) _).trans
    (add_le_add (ht _ (budget hf (Nat.le_add_left _ _))) hb)

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponsePad
