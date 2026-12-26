module
public import FormalProof4FHE.TFHE.PBSLoggedSurvival
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)

def dropped (v : Bits) (f : Registers) (o : Op) :=
  𝔼 W, flag (¬ Hybrid.keep t d k v f o W)

def loss (os : List Op) (x : Hybrid.Base n) :=
  1 - Hybrid.weight t d x.1 (Hybrid.source bits) (Hybrid.input bits x) os (fun _ => 1)

theorem partition (v : Bits) (f : Registers) (o : Op) :
    1 = Hybrid.advance t d k v f o (fun _ => 1) + dropped t d k v f o := by
  rw [Hybrid.advance,dropped,← Finset.expect_add_distrib,
    ← Fintype.expect_const (ι := SwitchMasks) (1:ℝ)]
  refine Finset.expect_congr rfl fun W _ => ?_
  by_cases h : Hybrid.keep t d k v f o W <;> simp [h]

theorem local_le (os : List Op) (o : Op) (x : Hybrid.Base n)
    (g : Registers) (hg : Hybrid.valid d x.1 (Hybrid.source bits) (Hybrid.input bits x) os g) :
    dropped t d x.1 (logic (Hybrid.source bits) os) g o ≤
      flag (Hybrid.excluded os o x) + Hybrid.chance t d x.1 bits os o (g o.1) (g o.2) := by
  rw [Hybrid.chance,← Fintype.expect_const (ι := SwitchMasks) (flag _),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun W _ => flag_union fun h => ?_
  refine or_iff_not_imp_left.mpr fun he => ?_
  obtain ⟨ha,hg'⟩ := not_or.mp he
  obtain ⟨hl,hr⟩ := not_or.mp hg'
  refine or_iff_not_imp_left.mpr fun hi => ⟨not_not.mp ha,not_not.mp hi,
    read_close d bits os x hg _ hl,read_close d bits os x hg _ hr,?_⟩
  exact fun hh => h ⟨not_not.mp hi,hh⟩

theorem cost (os : List Op) (o : Op) (x : Hybrid.Base n) :
    loss t d bits (o::os) x ≤ loss t d bits os x +
      (flag (Hybrid.excluded os o x) + Hybrid.multiplier os o * 𝔼 z, 𝔼 y, Hybrid.test t d bits os o z y x) := by
  let f := Hybrid.input bits x
  let v := Hybrid.source bits
  let r := fun g => dropped t d x.1 (logic v os) g o
  have he : Hybrid.weight t d x.1 v f os (fun _ => 1) =
      Hybrid.weight t d x.1 v f (o::os) (fun _ => 1) + Hybrid.weight t d x.1 v f os r := by
    rw [Hybrid.weight,←Hybrid.add]
    exact congrArg (Hybrid.weight t d x.1 v f os) (funext fun g => partition t d x.1 (logic v os) g o)
  unfold loss
  rw [he]
  have hu : Hybrid.weight t d x.1 v f os r ≤
      flag (Hybrid.excluded os o x) + Hybrid.multiplier os o * 𝔼 z, 𝔼 y, Hybrid.test t d bits os o z y x := by
    refine (Hybrid.support t d x.1 (Hybrid.source bits) (Hybrid.input bits x) os
      (local_le t d bits os o x)).trans ?_
    rw [Hybrid.add]
    refine add_le_add (Hybrid.constant _ _ _ _ _ _ _ (flag_nonneg _)) ?_
    exact Hybrid.reference t d _ _ _ os o (Hybrid.chance t d x.1 bits os o)
      (fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
  unfold f v at *
  linarith only [hu]
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
