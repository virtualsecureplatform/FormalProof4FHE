module
public import FormalProof4FHE.TFHE.PBSMirrorTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
variable (k : Secret) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (reuse : Bool)
local notation "s" => secret k
local notation "S" => withRing (secret k) R
local notation "B" => second reuse a b

def raised (d : ℕ) (W : SwitchMasks) :=
  Stride.Shiftable (record S t r a B W) ∧
  FourStep.allowed4 s t R r a b reuse W ∧
    ∀ x : Tape stock, x none = 0 → raw x = r →
      Address.large k R (query S t r a B W) d (fields (observed S t r a B W)) x

def reduced (e : ℕ) (W : SwitchMasks) (u : LowFields) :=
  FourStep.allowed4 s t R r a b reuse W ∧
    trialPair k R (query S t r a B W) r e u

/-- Apply the same primitive switching-mask permutation as for the
preceding requests. The two unshifted low bits are arbitrary. -/
theorem keep (v : Vector) (W : SwitchMasks) :
    FourStep.allowed4 s t R r a b reuse (Stride.translate S t r a B v W) =
      FourStep.allowed4 s t R r a b reuse W ∧
    query S t r a B (Stride.translate S t r a B v W) = query S t r a B W := by
  let q := record S t r a B W
  have hh : ∀ c ∈ past S t r W a ++ past S t r W B, coeff c (Stride.direction q) = 0 :=
    (Stride.direction_exists q).choose_spec.1
  rw [List.forall_mem_append] at hh
  have ha := (preserve S t r W _ v a hh.1).2
  have hb := (preserve S t r W _ v B hh.2).2
  refine ⟨?_,congrArg Record.current (Stride.record_eq S t r a B v W)⟩
  exact congrArg₂ (fun h g => FourStep.permitted [] h ∧
    (reuse = true ∨ FourStep.permitted h g)) ha hb

theorem spread {d e : ℕ} (h : compatible d e) :
    (𝔼 W, flag (raised k t R r a b reuse d W)) ≤
      𝔼 u, 𝔼 W, flag (reduced k t R r a b reuse e W u) := by
  rw [average_shift (fun v => Stride.perm S t r a B (Stride.coarse v)),
    Finset.expect_comm (f := fun u W => flag (reduced k t R r a b reuse e W u))]
  refine Finset.expect_le_expect fun W _ => ?_
  let v := observed S t r a B W
  let f := fun u => flag (reduced k t R r a b reuse e W (fields u))
  refine le_trans ?_ (reduce_mean (fun u => flag (reduced k t R r a b reuse e W u))).le
  refine le_trans ?_ (Fintype.expect_equiv (Equiv.addLeft (Stride.floor4 v))
    (fun u => f (Stride.floor4 v + u)) f (fun _ => rfl)).le
  refine Finset.expect_le_expect fun u _ => Dormant.monoFlag ?_
  simp only [Stride.perm,Equiv.ofBijective_apply,raised,Stride.record_eq,
    (keep k t R r a b reuse _ W).1,(keep k t R r a b reuse _ W).2]
  rintro ⟨hf,ha,hb⟩
  refine ⟨ha,transfer k R _ r h v u ?_⟩
  simp only [Stride.observed_move S t r a B _ W hf] at hb
  exact hb
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
