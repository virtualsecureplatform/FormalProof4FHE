import FormalProof4FHE.LWE.GSWOneCircularStoredRankSecurity

/-! # Averaging a bounded function on disjoint specified bit patterns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DisjointHits
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## The probability of a specified pattern on previously unused bits -/

section

variable {n : ℕ}
local notation "Key" => Bits n
local notation "Rows" => Finset (Fin n)

def Hit (B : Rows) (s : Key) := ∀ i ∈ B, s i = true

noncomputable def take (B : Rows) (f : Key → ℝ) : Key → ℝ :=
  fun s ↦ if Hit B s then f s else 0

def Free (U : Rows) (f : Key → ℝ) :=
  ∀ i ∉ U, ∀ s, f (Prediction.toggle i s) = f s

theorem stable {B : Rows} {i : Fin n} (hi : i ∉ B) (s : Key) :
    Hit B (Prediction.toggle i s) ↔ Hit B s := by
  unfold Hit
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  have hj' : j ≠ i := by rintro rfl; exact hi hj
  simp [Prediction.toggle,hj']

theorem split_hit (B : Rows) (f : Key → ℝ) (i : Fin n) (hi : i ∉ B)
    (hf : ∀ s, f (Prediction.toggle i s) = f s) (s : Key) :
    take (Insert.insert i B) f s + take (Insert.insert i B) f (Prediction.toggle i s) =
      take B f s := by
  have he (t : Key) : Hit (Insert.insert i B) t ↔ t i = true ∧ Hit B t := by
    simp [Hit]
  simp only [take,he,stable hi,hf]
  cases h : s i <;> simp [Prediction.toggle,h]

theorem probability {U : Rows} {f : Key → ℝ} (hf : Free U f) {B : Rows}
    (hb : Disjoint B U) :
    (𝔼 s, take B f s) = (1/2:ℝ)^B.card * 𝔼 s, f s := by
  induction B using Finset.induction_on with
  | empty => simp [take,Hit]
  | @insert i B hi ih =>
    rw [Finset.disjoint_insert_left] at hb
    have h : (𝔼 s, take (Insert.insert i B) f s) +
        (𝔼 s, take (Insert.insert i B) f (Prediction.toggle i s)) = 𝔼 s, take B f s := by
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_congr rfl fun s _ ↦ split_hit B f i hi (hf i hb.1) s
    have h' : (𝔼 s, take (Insert.insert i B) f s) =
        𝔼 s, take (Insert.insert i B) f (Prediction.toggle i s) := by
      symm
      exact Fintype.expect_equiv (Prediction.toggle i) _ _ fun _ ↦ rfl
    rw [← h',ih hb.2] at h
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    linarith

end

/-! ## Repeated tests on disjoint coordinates -/

section

variable {n : ℕ}
local notation "Key" => Bits n
local notation "Rows" => Finset (Fin n)

noncomputable def miss (B : Rows) (f : Key → ℝ) : Key → ℝ := f - take B f

theorem remains {B U : Rows} {f : Key → ℝ} (hf : Free U f) : Free (B ∪ U) (miss B f) := by
  intro i hi s
  simp only [Finset.mem_union,not_or] at hi
  simp only [miss,Pi.sub_apply,take,stable hi.1,hf i hi.2]

theorem between {B : Rows} {f : Key → ℝ} (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1) (s : Key) :
    miss B f s ∈ Set.Icc (0:ℝ) 1 := by
  simp only [miss,Pi.sub_apply,take]
  split <;> simp [hf s]

theorem contract {h : ℕ} {B U : Rows} {f : Key → ℝ} (hf : Free U f)
    (hn : ∀ s, f s ∈ Set.Icc (0:ℝ) 1) (hb : Disjoint B U) (hs : B.card ≤ h) :
    (𝔼 s, miss B f s) ≤ (1 - (1/2:ℝ)^h) * 𝔼 s, f s := by
  have hv : 0 ≤ 𝔼 s, f s := Finset.expect_nonneg fun s _ ↦ (hn s).1
  have hp : (1/2:ℝ)^h ≤ (1/2:ℝ)^B.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  simp only [miss,Pi.sub_apply,Finset.expect_sub_distrib,probability hf hb,
    sub_mul,one_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hp hv) _

theorem charge {B : Rows} {g f : Key → ℝ} {δ : ℝ} (hg : ∀ s, 0 ≤ g s)
    (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1) (ht : (𝔼 s, take B g s) ≤ δ) :
    (𝔼 s, g s * f s) ≤ δ + 𝔼 s, g s * miss B f s := by
  refine le_trans ?_ (add_le_add ht le_rfl)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  simp only [miss,Pi.sub_apply,take]
  split
  · rw [sub_self,mul_zero,add_zero]
    exact mul_le_of_le_one_right (hg s) (hf s).2
  simp

def Available (g : Key → ℝ) (δ : ℝ) (h t : ℕ) :=
  ∀ U : Rows, U.card ≤ t*h → ∃ B, Disjoint B U ∧ B.card ≤ h ∧ (𝔼 s, take B g s) ≤ δ

theorem accounting {g : Key → ℝ} {δ : ℝ} {h t : ℕ} (hg : ∀ s, g s ∈ Set.Icc (0:ℝ) 1)
    (ha : Available g δ h t) (u : ℕ) (hu : u ≤ t) :
    ∃ (U : Rows) (f : Key → ℝ), U.card ≤ u*h ∧ Free U f ∧ (∀ s, f s ∈ Set.Icc (0:ℝ) 1) ∧
      (𝔼 s, f s) ≤ (1 - (1/2:ℝ)^h)^u ∧
      (𝔼 s, g s) ≤ u*δ + 𝔼 s, g s * f s := by
  induction u with
  | zero =>
    refine ⟨∅,fun _ ↦ 1,by simp,fun _ _ _ ↦ rfl,?_⟩
    simp
  | succ u ih =>
    obtain ⟨U,f,hc,hf,hn,hv,hw⟩ := ih (by omega)
    obtain ⟨B,hb,hs,ht⟩ := ha U (hc.trans (Nat.mul_le_mul_right _ (by omega)))
    refine ⟨B ∪ U,miss B f,?_,remains hf,between hn,?_,?_⟩
    · rw [Nat.succ_mul,add_comm (u*h)]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs hc)
    · have hp : 0 ≤ 1 - (1/2:ℝ)^h :=
        sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      rw [pow_succ']
      exact (contract hf hn hb hs).trans (mul_le_mul_of_nonneg_left hv hp)
    · refine hw.trans ?_
      rw [Nat.cast_succ,add_mul,one_mul,add_assoc]
      exact add_le_add le_rfl (charge (fun s ↦ (hg s).1) hn ht)

theorem covered {g : Key → ℝ} {δ : ℝ} {h t : ℕ} (hg : ∀ s, g s ∈ Set.Icc (0:ℝ) 1)
    (ha : Available g δ h t) :
    (𝔼 s, g s) ≤ t*δ + (1 - (1/2:ℝ)^h)^t := by
  obtain ⟨_,f,_,_,hn,hv,hw⟩ := accounting hg ha t le_rfl
  refine hw.trans (add_le_add le_rfl (le_trans ?_ hv))
  exact Finset.expect_le_expect fun s _ ↦ mul_le_of_le_one_left (hn s).1 (hg s).2

end

/-! ## A polynomial number of trials at logarithmic pattern length -/

section

variable {n : ℕ}
local notation "Key" => Bits n
local notation "Rows" => Finset (Fin n)

theorem amplify {p : ℝ} {b : ℕ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 1 ≤ (b:ℝ)*p) (a : ℕ) :
    (1-p)^(b*a) ≤ (1/2:ℝ)^a := by
  have hv : 0 ≤ (1-p)^b := pow_nonneg (sub_nonneg.mpr hp.2) _
  have h1 : 2 ≤ (1+p)^b :=
    (show (2:ℝ) ≤ 1 + b*p by linarith).trans (one_add_mul_le_pow (by linarith [hp.1]) _)
  rw [pow_mul]
  refine pow_le_pow_left₀ hv ?_ _
  have hs : 2*(1-p)^b ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right h1 hv).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith [hp.1]) (sub_nonneg.mpr hp.2))
      (by nlinarith only [sq_nonneg p])
  linarith

theorem rate {b h : ℕ} (hs : 2^h ≤ b) : (1 - (1/2:ℝ)^h)^(b^2) ≤ (1/2:ℝ)^b := by
  rw [sq]
  refine amplify ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩ ?_ _
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast hs

theorem recode (E : Equiv.Perm (Key)) {g : Key → ℝ} {δ : ℝ} {b h : ℕ} (hs : 2^h ≤ b)
    (hg : ∀ s, g s ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ U : Rows, U.card ≤ b^2*h → ∃ B, Disjoint B U ∧ B.card ≤ h ∧
      (𝔼 s, if Hit B (E s) then g s else 0) ≤ δ) :
    (𝔼 s, g s) ≤ (b:ℝ)^2*δ + (1/2:ℝ)^b := by
  have hb : Available (g ∘ E.symm) δ h (b^2) := by
    intro U hu
    obtain ⟨B,hd,hc,he⟩ := ha U hu
    refine ⟨B,hd,hc,le_trans (le_of_eq ?_) he⟩
    symm
    refine Fintype.expect_equiv E _ _ fun s ↦ ?_
    simp only [take,Function.comp_apply,E.symm_apply_apply]
  rw [← Nat.cast_pow]
  refine le_trans (le_of_eq ?_) ((covered (fun s ↦ hg (E.symm s)) hb).trans (add_le_add le_rfl
    (rate hs)))
  exact Fintype.expect_equiv E _ _ fun s ↦ by simp

end

end FormalProof4FHE.LWE.GSWOneCircular.DisjointHits
