import FormalProof4FHE.LWE.GSWOneCircularFiberSwitchCube

/-! # A comparison on cubes with fixed overlap counts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiberSwitch
open Prediction
open NativeCube (PullsBack)
open BooleanRestriction (Wiring)

/-! ## Cost of singleton labels and exact preservation of total overlaps -/

section

variable {N n h r d : ℕ} {B : Type}
local notation "layout" => (Fin n × Fin h ⊕ Fin r) ≃ Fin N
local notation "labels" => Fin n → Bits h → B
local notation "keys" => Bits N
local notation "free" => Bits n

theorem marginal (e : layout) (i : Fin n) (f : Bits h → ℝ) :
    (𝔼 s, f ((rows e s).1 i)) = 𝔼 a, f a := by
  rw [Fintype.expect_equiv (rows e) _ (fun p ↦ f (p.1 i)) (fun _ ↦ rfl),
    NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]
  rw [Fintype.expect_equiv (Equiv.piSplitAt i (fun _ ↦ Bits h)) (fun a ↦ f (a i))
    (fun p ↦ f p.1) (fun _ ↦ rfl),NativePad.avg_prod]
  simp

noncomputable def defect (e : layout) (c : labels) (s : keys) :=
  if Full e c s then (0:ℝ) else 1

theorem defect_bound [Fintype B] (e : layout) (c : labels) :
    (𝔼 s, defect e c s) ≤ n * ((Fintype.card B : ℝ) / 2^h) := by
  let cost (i : Fin n) (a : Bits h) : ℝ := if step (c i) a = a then 1 else 0
  have hn (i : Fin n) (a : Bits h) : 0 ≤ cost i a := by unfold cost; split <;> norm_num
  calc
    _ ≤ 𝔼 s, ∑ i, cost i ((rows e s).1 i) := by
      apply Finset.expect_le_expect
      intro s _
      unfold defect
      split
      · exact Finset.sum_nonneg fun i _ ↦ hn _ _
      next hbad =>
        unfold Full at hbad
        push Not at hbad
        obtain ⟨i,hi⟩ := hbad
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun j ↦ cost j ((rows e s).1 j)) (fun _ _ ↦ hn _ _) (Finset.mem_univ i))
        simp [cost,hi]
    _ = ∑ i, 𝔼 a, cost i a := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ marginal e i _
    _ ≤ ∑ _ : Fin n, (Fintype.card B : ℝ) / 2^h := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.expect_eq_sum_div_card]
      simp only [cost,Finset.sum_boole,Finset.card_univ,Bits,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      convert count (c i) using 3
    _ = _ := by simp

def colors (e : layout) (C : Fin d → keys) (i : Fin n) :=
  BinaryAux.code (n := h) (d := d) (fun p j ↦ C p (e (.inl (i,j))))

theorem split (e : layout) (s a : keys) :
    NativeShort.overlap s a =
      (∑ i, NativeShort.overlap ((rows e s).1 i) ((rows e a).1 i)) +
      NativeShort.overlap ((rows e s).2) ((rows e a).2) := by
  unfold NativeShort.overlap
  rw [← e.sum_comp, Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

theorem fixed (e : layout) (C : Fin d → keys) (s : keys) (x : free) :
    BinaryAux.code C (cube e (colors e C) s x) = BinaryAux.code C s := by
  funext p
  apply Fin.ext
  change NativeShort.overlap _ _ = NativeShort.overlap _ _
  rw [split e,split e s]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
  · intro i _
    rw [row]
    split
    · exact congrArg Fin.val (congrFun (preserve (colors e C i) ((rows e s).1 i)) p)
    · rfl
  · exact congrArg (NativeShort.overlap · ((rows e (C p)).2))
      (funext fun j ↦ tail e (colors e C) s x j)

end

/-! ## Uniform comparison after fixing every overlap -/

section

variable {N n h r d : ℕ} {B : Type}
local notation "layout" => (Fin n × Fin h ⊕ Fin r) ≃ Fin N
local notation "labels" => Fin n → Bits h → B
local notation "keys" => Bits N
local notation "free" => Bits n

theorem average (e : layout) (c : labels) (F : keys → ℂ) :
    (𝔼 s, F s) = 𝔼 s, 𝔼 x, F (cube e c s x) := by
  rw [Finset.expect_comm]
  conv_lhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := free)) (𝔼 s, F s)]
  exact Finset.expect_congr rfl fun x _ ↦
    (Fintype.expect_equiv (shuffle e c x) (fun s ↦ F (cube e c s x)) F fun _ ↦ rfl).symm

def Fits (N d n h t : ℕ) := n * h ≤ N ∧ (h+1)^d * 2^t ≤ 2^h

theorem rare {t : ℕ} (e : layout) (C : Fin d → keys) (hs : Fits N d n h t) :
    (𝔼 s, defect e (colors e C) s) ≤ n * (1/2:ℝ)^t := by
  refine (defect_bound e _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hs.2

theorem bound (G : Type) [AddCommGroup G] {t : ℕ} {δ : ℝ}
    (hs : Fits N d n h t) (hδ : 0 ≤ δ) (C : Fin d → keys)
    (F : (Fin d → Fin (N+1)) → keys → ℂ)
    (hf : ∀ i s, ‖F i s‖ ≤ 1)
    (hb : ∀ i (ι : free → keys), Wiring ι → PullsBack G ι → ‖𝔼 x, F i (ι x)‖ ≤ δ) :
    ‖𝔼 s, F (BinaryAux.code C s) s‖ ≤ δ + n * (1/2:ℝ)^t := by
  let e : Fin n × Fin h ⊕ Fin (N-n*h) ≃ Fin N :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      exact Nat.add_sub_of_le hs.1)
  rw [average e (colors e C)]
  simp only [fixed]
  refine (PhasePacking.norm_average _).trans ?_
  calc
    _ ≤ 𝔼 s, (δ + defect e (colors e C) s) := by
      apply Finset.expect_le_expect
      intro s _
      unfold defect
      split
      next hfull =>
        rw [add_zero]
        exact hb _ _ (wiring e _ s) (lift G hfull)
      · exact (PhasePacking.norm_average _).trans
          (Finset.expect_le Finset.univ_nonempty fun _ _ ↦
            (hf _ _).trans (le_add_of_nonneg_left hδ))
    _ ≤ _ := by
      rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
      exact add_le_add_right (rare e C hs) _

end

end FormalProof4FHE.LWE.GSWOneCircular.FiberSwitch
