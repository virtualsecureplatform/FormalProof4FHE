module
public import FormalProof4FHE.TFHE.PBSStrideTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (R : RingTape)
  (i j : Bool) {u v : Vector}

theorem possible_same (c : Aggregate.Certificate) (h : Same u v) :
    flag (Aggregate.possibleNear c s t r i j u R) =
      flag (Aggregate.possibleNear c s t r i j v R) := by
  apply congrArg flag
  apply propext
  apply exists_congr
  intro k
  rw [offsets_same s i j k h]
  obtain ⟨_,hs,hd,_⟩ := trace_same s t r R (offsets i j s v k) h
  unfold Aggregate.issue Aggregate.heavy
  rw [hs,hd]

theorem candidates_same (q : ℚ) (h : Same u v) :
    flag (Aggregate.candidates s t R i j q u r) =
      flag (Aggregate.candidates s t R i j q v r) := by
  apply congrArg flag
  apply propext
  apply exists_congr
  intro k
  rw [offsets_same s i j k h]
  obtain ⟨_,_,hd,hb⟩ := trace_same s t r R (offsets i j s v k) h
  simp only [Aggregate.extreme,Aggregate.heavy,hd,hb]

theorem candidate_same (a : Tree) (k : Fin 2048) (h : Same u v) :
    candidate s t R r a u k = candidate s t R r a v k := by
  cases a with
  | leaf => rfl
  | gate a b => exact congrArg extractCipher (trace_same s t r R k h).1

def rootOK (a : Tree) (W : SwitchMasks) : Prop :=
  match a with
  | .leaf _ => True
  | .gate x y => Shiftable (record (withRing s R) t r x y W)

theorem prev_bound (a : Tree) (P : Cipher → Prop) :
    (𝔼 W, flag (rootOK s t r R a W ∧ P (run (withRing s R) t r W a))) ≤
      𝔼 v, flag (∃ k, P (candidate s t R r a v k)) := by
  cases a with
  | leaf x =>
    simp only [rootOK,run,candidate,true_and,exists_const,Fintype.expect_const]
    exact le_rfl
  | gate x y =>
    let g := fun v => flag (∃ k, P (candidate s t R r (.gate x y) v k))
    have hs (u v : Vector) (h : Same u v) : g u = g v := by
      simp only [g,candidate_same s t r R _ _ h]
    refine le_trans ?_ (dominate (withRing s R) t r x y g (fun _ => flag_nonneg _) hs)
    apply Finset.expect_le_expect
    intro W _
    by_cases hf : Shiftable (record (withRing s R) t r x y W)
    · rw [flag_true hf,one_mul]
      apply monoFlag
      intro h
      obtain ⟨k,hk⟩ := reproduce s t R r x y W
      exact ⟨k,hk ▸ h.2⟩
    rw [flag_false hf,zero_mul,flag_false (fun hn => hf hn.1)]

end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
