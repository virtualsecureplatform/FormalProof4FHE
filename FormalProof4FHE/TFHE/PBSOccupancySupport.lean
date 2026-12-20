module
public import FormalProof4FHE.TFHE.PBSOccupancyInterval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Occupancy
open Double Triple.Dormant Hybrid
/-! Witnesses and support under projection, including diagonal and primary reads. -/

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

local notation "S" => admit t d bits os o x
local notation "T" => screen t d bits os o x
local notation "Y" => current t bits os o x
local notation "Z" => report t bits os o x
local notation "M" => miss t d bits os o x

theorem realize (k : Response.Fixed) (f : Hybrid.Registers) (W : SwitchMasks) (i : ℕ) :
    ∃ z, represent t k f os i z = Hybrid.run t k f os W i := by
  induction os generalizing i with
  | nil =>
    refine ⟨0,?_⟩
    simp [represent,Hybrid.run,wires,execute]
  | cons a l ih =>
    rw [Hybrid.run_cons]
    cases i with
    | zero =>
      exact ⟨_,first_rep t k f l a (Hybrid.frame t k (Hybrid.run t k f l W) a W)⟩
    | succ i =>
      obtain ⟨z,hz⟩ := ih i
      exact ⟨z,(old_rep t k f l a i z).trans hz⟩

theorem live (hd : 42 ≤ d) {W : SwitchMasks} (h : S W) :
    Hybrid.valid d x.1 (Hybrid.source bits) (Hybrid.input bits x) os
      (Hybrid.run t x.1 (Hybrid.input bits x) os W) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · exact not_not.mp fun he => h.2 ((correct t d bits hd os x W).mpr ⟨i,hi,he⟩)
  have he := read_run t x.1 (Hybrid.input bits x) os W (i-os.length)
  rw [Nat.add_sub_of_le hi] at he
  exact he

theorem represented (W : SwitchMasks) :
    ∃ z y, readA t bits os o x (z,y,W) =
        Hybrid.run t x.1 (Hybrid.input bits x) os W o.1 ∧
      readB t bits os o x (z,y,W) =
        Hybrid.run t x.1 (Hybrid.input bits x) os W o.2 := by
  obtain ⟨z,hz⟩ := realize t os x.1 (Hybrid.input bits x) W o.1
  obtain ⟨y,hy⟩ := realize t os x.1 (Hybrid.input bits x) W o.2
  refine ⟨z,y,hz,?_⟩
  by_cases ho : o.1 = o.2
  · rw [ho] at hz
    simpa only [readB,Hybrid.second,ho,ite_true] using hz
  simpa only [readB,Hybrid.second,ho,ite_false] using hy

theorem witness (hd : 42 ≤ d) (W : SwitchMasks) (h : S W) :
    ∃ z y, T (z,y,W) ∧ Z (z,y,W) = Y W := by
  obtain ⟨z,y,hl,hr⟩ := represented t bits os o x W
  have hv := live t d bits os o x hd h
  obtain ⟨ha,hb⟩ := not_or.mp h.1
  obtain ⟨hi,hj⟩ := not_or.mp hb
  refine ⟨z,y,?_,?_⟩
  · rw [screen,hl,hr]
    exact ⟨not_not.mp ha,read_close d bits os x hv _ hi,read_close d bits os x hv _ hj⟩
  rw [report,hl,hr]
  rfl
end

section
variable {U A D : Type} [Fintype U] [Fintype A] [Nonempty U] (g : U → U → ℝ)

theorem at_index (v : U) (f : U → ℝ) (hf : ∀ u, 0 ≤ f u) :
    f v ≤ Fintype.card U * 𝔼 u, f u := by
  have hc : (Fintype.card U:ℝ) ≠ 0 := by positivity
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,mul_div_cancel₀ _ hc]
  exact Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ v)

theorem at_pair (hg : ∀ u v, 0 ≤ g u v) (u v : U) :
    g u v ≤ (Fintype.card U:ℝ)^2 * 𝔼 i, 𝔼 j, g i j := by
  rw [sq,mul_assoc]
  exact (at_index v (g u) (hg u)).trans
    (mul_le_mul_of_nonneg_left (at_index u _ (fun i => Finset.expect_nonneg fun j _ =>
      hg i j)) (by positivity))

variable (s : A → Prop) (f : A → D)
  (e : U × U × A → Prop) (h : U × U × A → D) (k : ℝ)

omit [Nonempty U] in
theorem swap_mean (q : U × U × A → ℝ) :
    (𝔼 i, q i) = 𝔼 a, 𝔼 u, 𝔼 v, q (u,v,a) := by
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _

omit [Nonempty U] in
theorem compare_mass (hk : 0 ≤ k)
    (hc : ∀ a, s a → ∀ q : U → U → ℝ, (∀ i j, 0 ≤ q i j) →
      (∀ i j, e (i,j,a) ∧ h (i,j,a) = f a → q i j = 1) →
      1 ≤ k * 𝔼 i, 𝔼 j, q i j) (z : D) :
    mass s f z ≤ k * mass e h z := by
  rw [mass,mass,swap_mean,Finset.mul_expect]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases ha : s a ∧ f a = z
  · rw [flag_true ha]
    refine hc a ha.1 _ (fun _ _ => flag_nonneg _) ?_
    exact fun _ _ he => flag_true ⟨he.1,he.2.trans ha.2⟩
  rw [flag_false ha]
  exact mul_nonneg hk (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => flag_nonneg _)
end

section
variable {U : Type} [Fintype U] [Nonempty U]

theorem one_count (v : U) (used : Prop) [Decidable used] (g : U → ℝ)
    (hg : ∀ i, 0 ≤ g i) (c : ℝ) (hc : ∀ i, (used → i = v) → c ≤ g i) :
    c ≤ (if used then (Fintype.card U:ℝ) else 1) * 𝔼 i, g i := by
  split
  · exact (hc v (fun _ => rfl)).trans (at_index _ _ hg)
  next h =>
    rw [one_mul,← Fintype.expect_const (ι := U) c]
    exact Finset.expect_le_expect fun i _ => hc i fun he => (h he).elim

theorem two_count (z y : U) (a b : Prop) [Decidable a] [Decidable b]
    (g : U → U → ℝ) (hg : ∀ i j, 0 ≤ g i j)
    (hc : ∀ i j, (a → i = z) → (b → j = y) → g i j = 1) :
    1 ≤ ((if a then (Fintype.card U:ℝ) else 1) * (if b then (Fintype.card U:ℝ) else 1)) *
      𝔼 i, 𝔼 j, g i j := by
  rw [mul_assoc,Finset.mul_expect (f := fun i => 𝔼 j, g i j)]
  refine one_count z a _ ?_ _ ?_
  · intro i
    exact mul_nonneg (by split <;> positivity)
      (Finset.expect_nonneg fun j _ => hg i j)
  exact fun i hi => one_count y b (g i) (hg i) _ fun j hj => (hc i j hi hj).ge
end

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

local notation "S" => admit t d bits os o x
local notation "T" => screen t d bits os o x
local notation "Y" => current t bits os o x
local notation "Z" => report t bits os o x
local notation "M" => miss t d bits os o x

theorem matchA (z i : Frame) (hi : o.1 < os.length → i = z)
    (y j : Frame) (W : SwitchMasks) :
    readA t bits os o x (i,j,W) = readA t bits os o x (z,y,W) := by
  by_cases ha : o.1 < os.length
  · rw [hi ha]; rfl
  simp only [readA,represent,ha,ite_false]

theorem matchB (z i : Frame) (hi : o.1 < os.length → i = z)
    (y j : Frame) (hj : o.2 < os.length ∧ o.1 ≠ o.2 → j = y) (W : SwitchMasks) :
    readB t bits os o x (i,j,W) = readB t bits os o x (z,y,W) := by
  by_cases ha : o.2 < os.length
  · by_cases ho : o.1 = o.2
    · rw [hi (ho.symm ▸ ha)]
      simp only [readB,Hybrid.second,ho,ite_true]
    rw [hj ⟨ha,ho⟩]
    simp only [readB,Hybrid.second,ho,ite_false]
  simp only [readB,represent,ha,ite_false]

theorem cylinder (W : SwitchMasks) (z y : Frame) (h : T (z,y,W) ∧ Z (z,y,W) = Y W)
    (i j : Frame) (hi : o.1 < os.length → i = z)
    (hj : o.2 < os.length ∧ o.1 ≠ o.2 → j = y) :
    T (i,j,W) ∧ Z (i,j,W) = Y W := by
  simp only [screen,report,matchA t bits os o x z i hi y j W,
    matchB t bits os o x z i hi y j hj W]
  exact h

def size (a : ℝ) :=
  (if o.1 < os.length then a else 1) *
  (if o.2 < os.length ∧ o.1 ≠ o.2 then a else 1)

theorem size_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ size os o a := by
  unfold size; split_ifs <;> positivity

def full := size os o (Fintype.card Frame)

theorem absolute (hd : 42 ≤ d) {D : Type} (g : Frame → D) (z : D) :
    mass S (g ∘ Y) z ≤ full os o * mass T (g ∘ Z) z := by
  refine compare_mass _ _ _ _ _ (size_nonneg os o (Nat.cast_nonneg _)) ?_ z
  intro W hw q hq ht
  obtain ⟨a,b,hab⟩ := witness t d bits os o x hd W hw
  refine two_count a b _ _ q hq fun i j hi hj => ht i j ?_
  have hr := cylinder t d bits os o x W a b hab i j hi hj
  exact ⟨hr.1,congrArg g hr.2⟩

theorem supported (hd : 42 ≤ d) (u : Frame) (h : mass T Z u = 0) :
    mass S Y u = 0 := by
  have he := absolute t d bits os o x hd id u
  rw [Function.id_comp,Function.id_comp,h,mul_zero] at he
  exact le_antisymm he (nonneg _ _ _)

theorem primary (hd : 42 ≤ d) (hl : os.length ≤ o.1) (hr : os.length ≤ o.2)
    (u : Frame) : mass S Y u ≤ mass T Z u := by
  have he := absolute t d bits os o x hd id u
  simpa only [Function.id_comp,full,size,Nat.not_lt_of_le hl,Nat.not_lt_of_le hr,
    false_and,ite_false,one_mul] using he
end
end Circuit.Occupancy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
