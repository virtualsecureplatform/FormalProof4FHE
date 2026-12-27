import FormalProof4FHE.LWE.GSWOneCircularPairWalkEstimate

/-! # From tests on a few positions to the absence of all marked pairs -/

open Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.WalkLocal

open WalkFilter (mass pairing Contracts)
open Function (update)
open PairWalk (clear killed mask walk atSite)
open WalkFilter (sequence scale factor normal)

/-! ## What a fixed list reveals about a varying relation -/

section

variable {A : Type} {r h : ℕ}
local notation "Place" => Fin h
local notation "Letter" => Fin r
local notation "State" => Fin h → Fin r
local notation "Sites" => Finset (Fin r)
local notation "F" => A → ℝ
local notation "Rel" => A → Fin r → Fin r → Prop
local notation "Op" => (A → ℝ) →ₗ[ℝ] ℝ

def Agrees (R : Rel) (U : Sites) (x y : A) :=
  ∀ i ∈ U, ∀ j ∈ U, R x i j ↔ R y i j

def Local (R : Rel) (U : Sites) (f : F) :=
  (∀ x, |f x| ≤ 1) ∧ ∀ x y, Agrees R U x y → f x = f y

def Restricted (L : Op) (R : Rel) (b : ℕ) (ε : ℝ) :=
  ∀ (U : Sites) (f : F), U.card ≤ b → Local R U f → |L f| ≤ ε

def Within (v : State) (U : Sites) := ∀ a, v a ∈ U

theorem expand {v : State} {U : Sites} (hv : Within v U) (u : Place) (i : Letter) :
    Within (update v u i) (insert i U) := by
  intro a
  rw [Function.update_apply]
  split
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (hv _)

theorem same {R : Rel} {v : State} {U : Sites} (hv : Within v U)
    {x y : A} (he : Agrees R U x y) :
    clear (R x) v ↔ clear (R y) v := by
  unfold clear
  exact forall_congr' fun u ↦ forall_congr' fun w ↦ not_congr (he _ (hv u) _ (hv w))

noncomputable def carry (R : Rel) (f : F) (v w : State) (x : A) :=
  if clear (R x) v ∧ clear (R x) w then f x else 0

theorem retain {R : Rel} {v : State} {U : Sites} {f : F} (hv : Within v U)
    (hf : Local R U f) (u : Place) (i : Letter) :
    Local R (insert i U) (carry R f v (update v u i)) := by
  constructor
  · intro x
    unfold carry
    split
    · exact hf.1 x
    norm_num
  intro x y he
  have he' : Agrees R U x y := fun a ha b hb ↦
    he a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
  rw [carry,carry,same hv he',same (expand hv u i) he,hf.2 _ _ he']

theorem move [NeZero r] [NeZero h] (R : Rel) (f : F) (g : A → (State) → ℝ)
    (v : State) (x : A) :
    f x * killed (R x) (g x) v =
      𝔼 u, 𝔼 i, carry R f v (update v u i) x * g x (update v u i) := by
  by_cases hc : clear (R x) v
  · simp only [killed,mask,ite_eq_left hc,walk,atSite,Finset.mul_expect]
    refine Finset.expect_congr rfl fun u _ ↦ Finset.expect_congr rfl fun i _ ↦ ?_
    by_cases hd : clear (R x) (update v u i) <;> simp [carry,hc,hd]
  simp [killed,mask,hc,carry]

end

/-! ## One extra index per step and the growth of the coefficients -/

section

variable {A : Type} {r h : ℕ}
local notation "Letter" => Fin r
local notation "State" => Fin h → Fin r
local notation "Sites" => Finset (Fin r)
local notation "F" => A → ℝ
local notation "Rel" => A → Fin r → Fin r → Prop
local notation "Op" => (A → ℝ) →ₗ[ℝ] ℝ

theorem average {I : Type} [Fintype I] [Nonempty I] (L : Op) (f : I → F) {c : ℝ}
    (hf : ∀ i, |L (f i)| ≤ c) : |L (fun x ↦ 𝔼 i, f i x)| ≤ c := by
  have he : (fun x ↦ 𝔼 i, f i x) = 𝔼 i, f i := by
    funext x
    simp only [Finset.expect,Finset.sum_apply,Pi.smul_apply]
  rw [he,show L (𝔼 i, f i) = 𝔼 i, L (f i) from
    map_expect (L.restrictScalars ℚ≥0) f _]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ hf i)

theorem scalar (L : Op) (a : ℝ) (f : F) : L (fun x ↦ a * f x) = a * L f :=
  L.map_smul a f

theorem subtract (L : Op) (f g : F) : L (fun x ↦ f x - g x) = L f - L g :=
  map_sub L f g

theorem factor_bound (m : ℕ) : |factor m| ≤ 3/2 := by
  have hl : 1 ≤ WalkFilter.base m := by
    unfold WalkFilter.base
    exact le_add_of_nonneg_right (by positivity)
  have hu : WalkFilter.base m ≤ 2 := by
    by_cases he : m = 0
    · norm_num [he,WalkFilter.base]
    have ha : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    have hb := one_div_le_one_div_of_le (by norm_num) ha
    unfold WalkFilter.base
    linarith
  have hi := inv_le_one_of_one_le₀ hl
  have := WalkFilter.pos m
  unfold factor
  rw [abs_of_nonneg (by positivity)]
  linarith

def level (L : Op) (R : Rel) (h b m n : ℕ) (ε : ℝ) :=
  ∀ (U : Sites) (v : Fin h → Letter) (f : F),
    U.card+n ≤ b → Within v U → Local R U f →
    |L (fun x ↦ f x * sequence (scale m (killed (R x))) n v)| ≤ 4^n * ε

variable {R : A → Fin r → Fin r → Prop} {L : (A → ℝ) →ₗ[ℝ] ℝ}
variable {b m n : ℕ} {ε : ℝ}

theorem applyStep [NeZero r] [NeZero h] (hd : level L R h b m n ε)
    {U : Sites} {v : State} {f : F} (hu : U.card+n+1 ≤ b) (hv : Within v U) (hf : Local R U f) :
    |L (fun x ↦ f x * scale m (killed (R x)) (sequence (scale m (killed (R x))) n) v)| ≤
      3/2 * (4^n * ε) := by
  let g (x : A) := sequence (scale m (killed (h := h) (R x))) n
  have hx (x : A) : f x * scale m (killed (R x)) (g x) v =
      factor m * (𝔼 u, 𝔼 i, carry R f v (update v u i) x * g x (update v u i)) := by
    rw [scale,mul_left_comm,move]
  change |L (fun x ↦ f x * scale m (killed (R x)) (g x) v)| ≤ _
  simp_rw [hx]
  rw [scalar,abs_mul]
  refine mul_le_mul (factor_bound _) ?_ (abs_nonneg _) (by norm_num)
  let a := fun u i (x : A) ↦ carry R f v (update v u i) x * g x (update v u i)
  refine average L (fun u x ↦ 𝔼 i, a u i x) fun u ↦ average L (a u) fun i ↦ ?_
  have := Finset.card_insert_le i U
  exact hd _ _ _ (by omega) (expand hv u i) (retain hv hf u i)

theorem levels [NeZero r] (he : 0 ≤ ε) (hd : Restricted L R b ε)
    (h m n : ℕ) [NeZero h] :
    level L R h b m n ε := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro U v f hu _ hf
    simpa only [WalkFilter.sequence,mul_one,pow_zero,one_mul] using hd U f (by omega) hf
  | one =>
    intro U v f hu hv hf
    have h0 : level L R h b m 0 ε := by
      intro T w g ht _ hg
      simpa only [WalkFilter.sequence,mul_one,pow_zero,one_mul] using hd T g (by omega) hg
    have hh := applyStep h0 (v := v) (by omega) hv hf
    simp only [WalkFilter.sequence,pow_zero,one_mul] at hh
    simp only [pow_one,WalkFilter.sequence]
    linarith only [he,hh]
  | more n hj ih =>
    intro U v f hu hv hf
    have hh := applyStep ih (v := v) (by omega) hv hf
    have hg := hj U v f (by omega) hv hf
    simp only [WalkFilter.sequence,mul_sub,mul_left_comm (f _) 2,subtract,scalar]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),pow_succ, pow_succ]
    rw [pow_succ] at hh
    linarith only [he,hh,hg,show 0 ≤ (4:ℝ)^n*ε by positivity]

end

/-! ## Testing all pairs using bounds for functions of short sublists -/

section

variable {A : Type} {r h : ℕ}
local notation "State" => Fin h → Fin r
local notation "F" => A → ℝ
local notation "Op" => (A → ℝ) →ₗ[ℝ] ℝ

def Bounded (L : Op) :=
  ∀ (f : F) (ε : ℝ), 0 ≤ ε → (∀ x, |f x| ≤ ε) → |L f| ≤ ε

theorem combine (L : Op) (f g : F) : L (fun x ↦ f x + g x) = L f + L g :=
  map_add L f g

theorem divide (L : Op) (a : ℝ) (f : F) : L (fun x ↦ f x / a) = L f / a := by
  simp only [div_eq_inv_mul,scalar]

variable [NeZero r] [NeZero h] {R : A → Fin r → Fin r → Prop}
variable {L : (A → ℝ) →ₗ[ℝ] ℝ} {b m j : ℕ} {ε : ℝ}

theorem estimate (he : 0 ≤ ε) (hd : Restricted L R b ε)
    (hm : 0 < m) (hs : h+m*j ≤ b) :
    |L (fun x ↦ PairWalk.estimate (R x) h m j)| ≤ 2 * 4^(m*j) * ε := by
  simp only [PairWalk.estimate,WalkFilter.output,divide,abs_div,abs_of_pos (WalkFilter.positive _ _)]
  refine (div_le_iff₀ (WalkFilter.positive _ _)).mpr ?_
  let vec := fun v : State ↦ fun x ↦ sequence (scale m (killed (R x))) (m*j) v
  refine le_trans (b := 4^(m*j)*ε) ?_ ?_
  · refine average L vec fun v ↦ ?_
    let U := Finset.univ.image v
    have hc : U.card ≤ h := by
      refine Finset.card_image_le.trans ?_
      simp
    have ht := levels he hd h m (m*j) U v (fun _ ↦ 1) (by omega)
      (fun a ↦ Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      ⟨by simp,fun _ _ _ ↦ rfl⟩
    simpa only [vec,one_mul] using ht
  have ht := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)).trans (WalkFilter.growth hm j)
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4^(m*j)*ε by positivity)
  linarith only [hh]

noncomputable def price (m j : ℕ) (ε : ℝ) := WalkFilter.toll m j + 2 * 4^(m*j) * ε

theorem test (hb : Bounded L) (he : 0 ≤ ε) (hd : Restricted L R b ε)
    (hh : 2 ≤ h) (hr : h ≤ r) (hm : 48*r^2 ≤ m^2*h) (hs : h+m*j ≤ b) :
    |L (fun x ↦ if PairWalk.empty (R x) then 1 else 0)| ≤ price m j ε := by
  have hm' : 0 < m := by
    by_contra! hz
    have heq : m = 0 := by omega
    simp [heq] at hm
    omega
  let f := fun x ↦ PairWalk.estimate (R x) h m j
  let g := fun x ↦ if PairWalk.empty (R x) then (1:ℝ) else 0
  have hv := hb (fun x ↦ f x - g x) (WalkFilter.toll m j)
    (by unfold WalkFilter.toll; positivity) (fun x ↦ PairWalk.accuracy (R x) hh hr hm j)
  rw [subtract] at hv
  change |L g| ≤ _
  rw [← sub_zero (L g)]
  refine (abs_sub_le _ (L f) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact hv
  rw [sub_zero]
  exact estimate he hd hm' hs

end

end FormalProof4FHE.LWE.GSWOneCircular.WalkLocal
