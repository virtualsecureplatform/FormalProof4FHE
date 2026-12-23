module
public import FormalProof4FHE.TFHE.PBSOccupancyCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Occupancy
open Double Triple.Dormant Hybrid
/-! The actual prefix and a comparison using only the two operand indices. -/

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

def admit (W : SwitchMasks) :=
  ¬excluded os o x ∧ ¬Tilt.failure bits t d os (batch x W)

def current (W : SwitchMasks) : Frame :=
  Hybrid.frame t x.1 (Hybrid.run t x.1 (Hybrid.input bits x) os W) o W

def miss (u : Frame) :=
  ¬Aggregate.close (secret x.1.1) d (ciphertext t x.1 u) (bit V o)

theorem step_iff (hd : 42 ≤ d) (W : SwitchMasks) :
    Tilt.failure bits t d (o::os) (batch x W) ↔
      Tilt.failure bits t d os (batch x W) ∨
        miss t d bits os o x (current t bits os o x W) := by
  rw [correct t d bits hd,correct t d bits hd,Hybrid.fails,Hybrid.fails,Hybrid.run_cons,Hybrid.logic_cons,
    List.length_cons]
  constructor
  · rintro ⟨i,hi,h⟩
    cases i with
    | zero => exact Or.inr h
    | succ i => exact Or.inl ⟨i,Nat.lt_of_succ_lt_succ hi,h⟩
  rintro (⟨i,hi,h⟩|h)
  · exact ⟨i+1,Nat.succ_lt_succ hi,h⟩
  exact ⟨0,Nat.succ_pos _,h⟩

/-- The two operand indices and the switch table for the comparison count. -/
abbrev Index := Frame × Frame × SwitchMasks

def readA (b : Index) := represent t x.1 (Hybrid.input bits x) os o.1 b.1
def readB (b : Index) := represent t x.1 (Hybrid.input bits x) os o.2 (Hybrid.second o b.1 b.2.1)

def screen (b : Index) :=
  ActiveKey (secret x.1.1) ∧
    Aggregate.close (secret x.1.1) (required d os o.1) (readA t bits os o x b) (V o.1) ∧
    Aggregate.close (secret x.1.1) (required d os o.2) (readB t bits os o x b) (V o.2)

def report (b : Index) : Frame :=
  Merge.frame t (Response.attach x.1 b.2.2)
    (Native.combine .nand (readA t bits os o x b) (readB t bits os o x b))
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

theorem compare_event (b : Index) (h : T b ∧ M (Z b)) :
    localEvent t d x.1 (required d os o.1) (required d os o.2) (V o.1) (V o.2)
      (readA t bits os o x b) (readB t bits os o x b) b.2.2 := by
  refine or_iff_not_imp_left.mpr (fun ha => ⟨h.1.1,not_not.mp ha,h.1.2.1,h.1.2.2,?_⟩)
  exact h.2

theorem risk_prod {A B C U : Type} [Fintype A] [Fintype B] [Fintype C]
    (s : A × B × C → Prop) (f : A × B × C → U) (m : U → Prop) :
    risk s f m = 𝔼 a, 𝔼 b, 𝔼 c, flag (s (a,b,c) ∧ m (f (a,b,c))) := by
  simp only [risk,← Finset.univ_product_univ,Finset.expect_product]

theorem reference_risk :
    risk T Z M ≤ 𝔼 z, 𝔼 y, Hybrid.test t d bits os o z y x := by
  rw [risk_prod]
  unfold Hybrid.test Hybrid.chance
  exact Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun y _ =>
    Finset.expect_le_expect fun W _ => monoFlag (compare_event t d bits os o x (z,y,W))

def target :=
  Hybrid.mean rows fun x : Hybrid.Base n => risk (admit t d bits os o x)
    (current t bits os o x) (miss t d bits os o x)

def benchmark :=
  Hybrid.mean rows fun x : Hybrid.Base n => risk (screen t d bits os o x)
    (report t bits os o x) (miss t d bits os o x)

theorem benchmark_le : benchmark t d bits rows os o ≤ Hybrid.average t d bits rows os o := by
  rw [← Hybrid.average_eq]
  exact Hybrid.mean_le rows (reference_risk t d bits os o)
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

local notation "A" => Tilt.failure bits t d os
local notation "B" => Tilt.failure bits t d (o::os)

theorem cut {a b m e : Prop} (h : b ↔ a ∨ m) :
    flag a + flag ((¬e ∧ ¬a) ∧ m) ≤ flag b ∧
      flag b ≤ flag a + flag ((¬e ∧ ¬a) ∧ m) + flag e := by
  rw [h]
  by_cases ha : a
  · simp only [ha,true_or,not_true_eq_false,and_false,false_and,flag_false
      (fun h' : False => h'),add_zero]
    exact ⟨le_rfl,le_add_of_nonneg_right (flag_nonneg _)⟩
  simp only [ha,false_or,flag_false (fun h' : False => h'),zero_add,not_false_eq_true,and_true]
  exact ⟨monoFlag fun h' => h'.2,flag_union fun hm =>
    or_iff_not_imp_right.mpr fun he => ⟨he,hm⟩⟩

theorem count_increment (hd : 42 ≤ d) :
    (𝔼 W, flag (A (batch x W))) + risk S Y M ≤ (𝔼 W, flag (B (batch x W))) ∧
    (𝔼 W, flag (B (batch x W))) ≤
      (𝔼 W, flag (A (batch x W))) + risk S Y M + flag (excluded os o x) := by
  rw [risk,← Finset.expect_add_distrib,
    ← Fintype.expect_const (ι := SwitchMasks) (flag (excluded os o x)),← Finset.expect_add_distrib]
  have h (W : SwitchMasks) := cut (e := excluded os o x) (step_iff t d bits os o x hd W)
  exact ⟨Finset.expect_le_expect fun W _ => (h W).1,Finset.expect_le_expect fun W _ => (h W).2⟩

theorem increment (hd : 42 ≤ d) :
    (P).real (Set.ofPred A) + target t d bits rows os o ≤ (P).real (Set.ofPred B) ∧
      (P).real (Set.ofPred B) ≤ (P).real (Set.ofPred A) + target t d bits rows os o + Hybrid.initial := by
  rw [Hybrid.probability,Hybrid.probability,target,← Hybrid.mean_add]
  refine ⟨Hybrid.mean_le rows fun x => (count_increment t d bits os o x hd).1,?_⟩
  refine le_trans ?_ (add_le_add le_rfl (guard_cost rows n os o))
  rw [← Hybrid.mean_add]
  exact Hybrid.mean_le rows fun x => (count_increment t d bits os o x hd).2
end
end Circuit.Occupancy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
