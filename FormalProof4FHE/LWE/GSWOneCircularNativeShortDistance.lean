import FormalProof4FHE.LWE.GSWOneCircularNativeXorBlocks

/-! # Weighted collisions for a short binary projection -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeShort
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

/-! ## The weighted count for two Hamming spheres -/

section

theorem merge (r s m : ℕ) :
    ∑ i ∈ Finset.range (m+1), (i+r).choose r * (m-i+s).choose s =
      (m+(r+s)+1).choose (r+s+1) := by
  induction r generalizing m with
  | zero =>
    simp only [Nat.add_zero,Nat.choose_zero_right,one_mul,Nat.zero_add]
    exact (Finset.sum_range_reflect (fun j ↦ (j+s).choose s) (m+1)).trans
      (Nat.sum_range_add_choose m s)
  | succ r ih =>
    induction m with
    | zero => simp
    | succ m hm =>
      have hp (i : ℕ) :
          (i+1+(r+1)).choose (r+1) =
          (i+1+r).choose r + (i+(r+1)).choose (r+1) := by
        rw [← Nat.add_assoc, Nat.choose_succ_succ,show i+1+r = i+(r+1) by omega]
      rw [Finset.sum_range_succ']
      simp_rw [hp,add_mul,Nat.succ_sub_succ_eq_sub]
      rw [Finset.sum_add_distrib,hm,add_right_comm]
      have h := ih (m+1)
      rw [Finset.sum_range_succ'] at h
      simp only [Nat.succ_sub_succ_eq_sub,zero_add,Nat.choose_self,one_mul] at h ⊢
      rw [h,show m+1+(r+s)+1 = m+(r+1+s)+1 by omega,show r+1+s = r+s+1 by omega,
        show m+1+(r+s+1)+1 = m+(r+s+1)+1+1 by omega]
      exact (Nat.choose_succ_succ _ _).symm

theorem split_choose (n r i : ℕ) (hi : i+2*r ≤ n) :
    n.choose (2*r) * (2*r).choose r * (n-2*r).choose i =
      n.choose (i+r) * (i+r).choose r * (n-2*r-i+r).choose r := by
  rw [Nat.choose_mul (show r ≤ 2*r by omega),Nat.choose_mul (Nat.le_add_left r i)]
  rw [show 2*r-r = r by omega, Nat.add_sub_cancel]
  have h := Nat.choose_mul (n := n-r) (show r ≤ i+r by omega)
  have g := Nat.choose_mul (n := n-r) (show i ≤ i+r by omega)
  rw [Nat.add_sub_cancel,show n-r-r = n-2*r by omega] at h
  rw [show i+r-i = r by omega,show n-r-i = n-2*r-i+r by omega] at g
  rw [mul_assoc,← h,← Nat.choose_symm (show r ≤ i+r by omega),Nat.add_sub_cancel,g,mul_assoc]

noncomputable def ratio (n t : ℕ) : ℝ := (n+1:ℝ)/(2*(t+1:ℝ))

theorem collision_sum (r m : ℕ) :
    (∑ i ∈ Finset.range (m+1),
      ((2*r).choose r : ℝ) * m.choose i / (2 * ((m+2*r).choose (i+r):ℝ))) =
      ratio (m+2*r) (2*r) := by
  have h₀ : 0 < ((m+2*r).choose (2*r):ℝ) :=
    by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  calc
    _ = ∑ i ∈ Finset.range (m+1),
        ((i+r).choose r * ((m-i+r).choose r:ℝ)) / (2 * (m+2*r).choose (2*r)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have h₁ : 0 < ((m+2*r).choose (i+r):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have he := split_choose (m+2*r) r i (by omega)
      rw [Nat.add_sub_cancel] at he
      have hh := congrArg (Nat.cast : ℕ → ℝ) he
      simp only [Nat.cast_mul] at hh
      field_simp
      nlinarith only [hh]
    _ = ((m+(r+r)+1).choose (r+r+1) : ℝ) / (2 * (m+2*r).choose (2*r)) := by
      rw [← Finset.sum_div,← merge]
      simp only [Nat.cast_sum,Nat.cast_mul]
    _ = _ := by
      rw [← two_mul,ratio]
      have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (m+2*r) (2*r))
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he ⊢
      field_simp
      nlinarith only [he]

end

/-! ## Joint Hamming distances to a binary mask column -/

section

variable {n : ℕ}
local notation "Words" => Bits n
local notation "Ix" => Fin n
local notation "Cells" => Finset (Fin n)

def dif (s t : Words) : Cells := Finset.univ.filter (fun i ↦ s i ≠ t i)

def dist (s t : Words) := (dif s t).card

theorem dist_le (s t : Words) : dist s t ≤ n := by
  simpa only [dist,Fintype.card_fin] using Finset.card_le_univ (dif s t)

theorem mem_dif (s t : Words) (i : Ix) : i ∈ dif s t ↔ s i ≠ t i := by
  simp [dif]

def edits (s : Words) (p : Cells × Cells) : Words :=
  fun i ↦ if i ∈ p.1 ∪ p.2 then !(s i) else s i

def pieces (s t c : Words) : Cells × Cells :=
  (dif s t ∩ dif s c, (dif s t)ᶜ ∩ dif s c)

theorem ed_pieces (s t c : Words) : edits s (pieces s t c) = c := by
  funext i
  cases hs : s i <;> cases ht : t i <;> cases hc : c i <;>
    simp [edits,pieces,mem_dif,hs,ht,hc]

theorem pieces_ed (s t : Words) (p : Cells × Cells)
    (ha : p.1 ⊆ dif s t) (hb : p.2 ⊆ (dif s t)ᶜ) : pieces s t (edits s p) = p := by
  have hx (i : Ix) : i ∈ dif s (edits s p) ↔ i ∈ p.1 ∨ i ∈ p.2 := by
    simp only [mem_dif,edits,Finset.mem_union]
    split <;> simp_all
  ext i <;> simp only [pieces,Finset.mem_inter,hx]
  · have h := fun a ↦ Finset.mem_compl.mp (hb (x := i) a)
    exact ⟨fun ⟨h₁,h₂⟩ ↦ h₂.resolve_right (fun b ↦ h b h₁),fun a ↦ ⟨ha a,.inl a⟩⟩
  exact ⟨fun ⟨h₁,h₂⟩ ↦ h₂.resolve_left (fun a ↦ Finset.mem_compl.mp h₁ (ha a)),
    fun b ↦ ⟨hb b,.inr b⟩⟩

theorem dist_pieces (s t c : Words) :
    dist s c = (pieces s t c).2.card + (pieces s t c).1.card ∧
    dist t c = (pieces s t c).2.card + (dist s t - (pieces s t c).1.card) := by
  let p := pieces s t c
  have h₁ : dif s c = p.2 ∪ p.1 := by
    ext i
    simp only [p,pieces,Finset.mem_union,Finset.mem_inter,Finset.mem_compl]
    tauto
  have h₂ : dif t c = p.2 ∪ (dif s t \ p.1) := by
    ext i
    cases hs : s i <;> cases ht : t i <;> cases hc : c i <;>
      simp [p,pieces,mem_dif,hs,ht,hc]
  have hd : Disjoint p.2 (dif s t) := by
    rw [Finset.disjoint_left]
    exact fun _ h ↦ Finset.mem_compl.mp (Finset.mem_inter.mp h).1
  have ha : p.1 ⊆ dif s t := Finset.inter_subset_left
  unfold dist
  rw [h₁,h₂,Finset.card_union_of_disjoint (hd.mono_right ha),
    Finset.card_union_of_disjoint (hd.mono_right Finset.sdiff_subset),Finset.card_sdiff_of_subset ha]
  exact ⟨rfl,rfl⟩

theorem count_distances (s t : Words) (F : ℕ → ℕ → ℝ) :
    (∑ c : Words, F (dist s c) (dist t c)) =
      ∑ j ∈ Finset.range (dist s t + 1), ((dist s t).choose j : ℝ) *
        ∑ i ∈ Finset.range (n - dist s t + 1),
         ((n - dist s t).choose i : ℝ) * F (i+j) (i+(dist s t-j)) := by
  let S := dif s t
  let f (b a : ℕ) := F (b+a) (b+(S.card-a))
  calc
    _ = ∑ p ∈ S.powerset ×ˢ Sᶜ.powerset, f p.2.card p.1.card := by
      refine Finset.sum_bij' (fun c _ ↦ pieces s t c) (fun p _ ↦ edits s p)
        (fun c _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
          Finset.mem_powerset.mpr Finset.inter_subset_left⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun c _ ↦ ed_pieces s t c) ?_ ?_
      · intro p hp
        exact pieces_ed s t p (Finset.mem_powerset.mp (Finset.mem_product.mp hp).1)
          (Finset.mem_powerset.mp (Finset.mem_product.mp hp).2)
      · intro c _
        rw [(dist_pieces s t c).1,(dist_pieces s t c).2]
        rfl
    _ = _ := by
      rw [Finset.sum_product,Finset.sum_powerset_apply_card
        (fun j ↦ ∑ b ∈ Sᶜ.powerset, f b.card j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_powerset_apply_card (fun i ↦ f i j),Finset.card_compl,Fintype.card_fin]
      simp only [nsmul_eq_mul]
      rfl

end

/-! ## Collisions of binned Hamming distances at a fixed weight -/

section

variable {n : ℕ}
local notation "Words" => Bits n
local notation "Ix" => Fin n

theorem count_equal (s t : Words) :
    (∑ c : Words, if dist s c = dist t c then 1 / (2 * (n.choose (dist s c):ℝ)) else 0) =
      if Even (dist s t) then ratio n (dist s t) else 0 := by
  rw [count_distances s t (fun i j ↦ if i = j then 1 / (2 * (n.choose i:ℝ)) else 0)]
  split
  next h =>
    obtain ⟨r,hr⟩ := h
    rw [hr,← two_mul,Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
    · have hn : (n - 2*r) + 2*r = n := by have := dist_le s t; omega
      rw [Finset.mul_sum]
      have h := collision_sum r (n - 2*r)
      rw [hn] at h
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro i _
      rw [show 2*r-r = r by omega,ite_eq_left rfl]
      ring
    · intro b hb hne
      have := Finset.mem_range.mp hb
      rw [Finset.sum_eq_zero (fun i _ ↦ ?_),mul_zero]
      rw [ite_eq_right (by omega : ¬ i+b = i+(2*r-b)),mul_zero]
  next h =>
    rw [Nat.even_iff] at h
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [Finset.sum_eq_zero (fun i _ ↦ ?_),mul_zero]
    rw [ite_eq_right (by omega : ¬ i+j = i+(dist s t-j)),mul_zero]

def wt (s : Words) : ℕ := ∑ i, (s i).toNat

def overlap (s c : Words) : ℕ := ∑ i, (s i).toNat * (c i).toNat

theorem wt_le (s : Words) : wt s ≤ n := by
  calc
    _ ≤ ∑ _ : Ix, 1 := Finset.sum_le_sum (fun i _ ↦ by cases s i <;> decide)
    _ = _ := by simp

theorem balance (s c : Words) : dist s c + 2 * overlap s c = wt s + wt c := by
  have he : dist s c = ∑ i, if s i ≠ c i then 1 else 0 := by
    simpa only [dist,dif,Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun i ↦ s i ≠ c i) Finset.univ).symm
  rw [he,overlap,wt,wt,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases s i <;> cases c i <;> decide

abbrev Bin (n : ℕ) := Fin (n+1)

def tag (s c : Words) : Bin n := ⟨dist s c / 2,by have := dist_le s c; omega⟩

def offset (w : ℕ) (c : Words) := (w+wt c)/2

theorem offset_eq (s c : Words) : offset (wt s) c = overlap s c + (tag s c).val := by
  have := balance s c
  unfold offset tag
  dsimp only
  omega

theorem same_tag (s t c : Words) (h : wt s = wt t) :
    tag s c = tag t c ↔ dist s c = dist t c := by
  rw [Fin.ext_iff]
  have := balance s c
  have := balance t c
  simp only [tag]
  omega

noncomputable def cap (j : Bin n) : ℝ :=
  2 * max (n.choose (2*j.val) : ℝ) (n.choose (2*j.val+1) : ℝ)

theorem cap_nn (j : Bin n) : 0 ≤ cap j := by unfold cap; positivity

theorem cap_ge (s c : Words) : 2 * (n.choose (dist s c):ℝ) ≤ cap (tag s c) := by
  unfold cap
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h : dist s c = 2*(tag s c).val ∨ dist s c = 2*(tag s c).val+1 := by
    simp only [tag]
    omega
  rcases h with h|h
  · exact (congrArg (fun j ↦ (n.choose j:ℝ)) h).le.trans (le_max_left _ _)
  exact (congrArg (fun j ↦ (n.choose j:ℝ)) h).le.trans (le_max_right _ _)

theorem cap_pos (s c : Words) : 0 < cap (tag s c) :=
  lt_of_lt_of_le (by have := Nat.choose_pos (dist_le s c); positivity) (cap_ge s c)

noncomputable def hit (s t c : Words) : ℝ :=
  if tag s c = tag t c then 1 / cap (tag s c) else 0

theorem hit_nn (s t c : Words) : 0 ≤ hit s t c := by
  have := cap_pos s c
  unfold hit
  split <;> positivity

theorem hit_sum (s t : Words) (h : wt s = wt t) :
    (∑ c, hit s t c) ≤ ratio n (dist s t) := by
  refine le_trans ?_ ((count_equal s t).le.trans ?_)
  · apply Finset.sum_le_sum
    intro c _
    simp only [hit,same_tag _ _ _ h]
    split
    · exact one_div_le_one_div_of_le (by have := Nat.choose_pos (dist_le s c); positivity)
        (cap_ge s c)
    exact le_rfl
  · split
    · exact le_rfl
    unfold ratio
    positivity

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeShort
