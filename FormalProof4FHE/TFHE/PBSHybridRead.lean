module
public import FormalProof4FHE.TFHE.PBSHybridGuard
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

theorem read_close (os : List Op) (x : Base n) {g : Registers}
    (hv : valid d x.1 (source bits) (input bits x) os g) (i : ℕ)
    (hi : ¬wide os i x.2) :
    Aggregate.close (secret x.1.1) (required d os i) (g i) (logic (source bits) os i) := by
  rw [required]
  split
  next h => exact hv.1 _ h
  next h =>
    have hl := Nat.le_of_not_gt h
    rw [hv.2 _ hl,Layer.logic_leaf _ _ _ hl]
    let j := Fin.ofNat (n+1) (i-os.length)
    obtain ⟨e,h₁,h₂⟩ := not_not.mp (show ¬ outside (x.2.2 j) from fun he => hi ⟨hl,he⟩)
    rw [zero_add] at h₁
    have he : Native.phase (secret x.1.1) (input bits x (i-os.length)) ≡
        encodeWord (source bits (i-os.length)) + (x.2.2 j).val [ZMOD 2^32] :=
      encrypt_phase _ _ _ _
    exact ⟨e,he.trans (h₁.add_left _),h₂⟩

def localEvent (p q : ℕ) (i j : Bool) (a b : Cipher) (W : SwitchMasks) :=
  let c := Native.combine .nand a b
  ¬active c ∨ (ActiveKey (secret k.1) ∧ active c ∧
    Aggregate.close (secret k.1) p a i ∧ Aggregate.close (secret k.1) q b j ∧
    ¬ Aggregate.close (secret k.1) d (Merge.result t (attach k W)
      (Merge.frame t (attach k W) c)) (Gate.nand.truth i j))

def chance (os : List Op) (o : Op) (a b : Cipher) :=
  𝔼 W, flag (localEvent t d k (required d os o.1) (required d os o.2)
    (logic (source bits) os o.1) (logic (source bits) os o.2) a b W)

theorem local_le (os : List Op) (o : Op) (tail : List Op) (x : Base n)
    (g : Registers) (hg : valid d x.1 (source bits) (input bits x) os g) :
    charge t d x.1 (logic (source bits) os) g o tail ≤
      flag (excluded os o x) + chance t d x.1 bits os o (g o.1) (g o.2) := by
  rw [chance,← Fintype.expect_const (ι := SwitchMasks) (flag _),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun W _ => flag_union fun h => ?_
  refine or_iff_not_imp_left.mpr fun he => ?_
  obtain ⟨ha,hg'⟩ := not_or.mp he
  obtain ⟨hl,hr⟩ := not_or.mp hg'
  refine or_iff_not_imp_left.mpr fun hi => ⟨not_not.mp ha,not_not.mp hi,
    read_close d bits os x hg _ hl,read_close d bits os x hg _ hr,?_⟩
  exact fun hh => h.1 ⟨not_not.mp hi,hh⟩
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
