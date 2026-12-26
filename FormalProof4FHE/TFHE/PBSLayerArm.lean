module
public import FormalProof4FHE.TFHE.PBSLayerLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

variable {n : ℕ}
inductive Arm (n : ℕ) where
  | input (i : Fin n)
  | primary (p : Duo n)

def build (bits : Fin n → Bool) : Arm n → Slot n
  | .input i, s, m => .leaf (leaf s bits m.2 i m.1)
  | .primary p, s, m => branch s bits m.2 p m.1

theorem commute (s : Setup stock) (W : SwitchMasks) (t : Twiddles) (r : RowWords)
    (x y : Cipher) : nand s W t r x y = nand s W t r y x := by
  rw [nand_eq,nand_eq]
  simp only [swap_query x y]

theorem same_run (bits : Fin n → Bool) (p q : Duo n) (h : same p q)
    (s : Setup stock) (m : Inputs n) (t : Twiddles) (w : Sample) :
    run (withRing s w.1) t w.2.2 w.2.1 (build bits (.primary p) s m) =
      run (withRing s w.1) t w.2.2 w.2.1 (build bits (.primary q) s m) := by
  rcases h with rfl|rfl
  · rfl
  exact commute _ _ _ _ _ _

theorem swap_miss (t : Twiddles) (a b : Slot n) (i j : Bool) (v : Batch n)
    (h : localFault t a b i j v) : localFault t b a j i v := by
  refine ⟨h.1,h.2.2.1,h.2.1,fun he => h.2.2.2 ?_⟩
  rw [run,commute,show Gate.nand.truth i j = Gate.nand.truth j i by
    simp [Gate.truth,Bool.and_comm]]
  exact he

theorem reuse_miss (t : Twiddles) (bits : Fin n → Bool) (p q : Duo n) (hp : same p q)
    (i j : Bool) (v : Batch n)
    (h : localFault t (build bits (.primary p)) (build bits (.primary q)) i j v) :
    localFault t (build bits (.primary p)) (build bits (.primary p)) i j v := by
  have he := same_run bits p q hp (secret v.1) v.2.1 t v.2.2
  refine ⟨h.1,h.2.1,?_,fun hh => h.2.2.2 ?_⟩
  · rw [he]; exact h.2.2.1
  rw [run,← he]
  exact hh

variable (rows : RowLaws stock) (t : Twiddles) (bits : Fin n → Bool)

/-- One local allowance for any two inputs, any two primary NANDs, or
one of each. All overlaps, repeated inputs and swapped pairs are included. -/
theorem arms (a b : Arm n) (i j : Bool) :
    (stockLaw rows n).real (Set.ofPred (localFault t (build bits a) (build bits b) i j)) ≤
      81/2^51 := by
  cases a with
  | input a =>
    cases b with
    | input b =>
      exact local_bound _ _ _ _ false i j (fun s e r => direct_available s bits e t r (a,b))
        (by simp)
    | primary p =>
      exact local_bound _ _ _ _ false i j (fun s e r => one_available s bits e t r p a)
        (by simp)
  | primary p =>
    cases b with
    | input b =>
      have hb : (stockLaw rows n).real
          (Set.ofPred (localFault t (build bits (.input b)) (build bits (.primary p)) j i)) ≤
          81/2^51 :=
        local_bound _ _ _ _ false j i (fun s e r => one_available s bits e t r p b) (by simp)
      exact (measureReal_mono (fun v h => swap_miss t _ _ i j v h)).trans hb
    | primary q =>
      by_cases he : same p q
      · have hb : (stockLaw rows n).real
            (Set.ofPred (localFault t (build bits (.primary p)) (build bits (.primary p)) i j)) ≤
            81/2^51 :=
          local_bound _ _ _ _ true i j (fun s e r => repeated_available s bits e t r p) (fun _ => rfl)
        exact (measureReal_mono (fun v h => reuse_miss t bits p q he i j v h)).trans hb
      exact local_bound _ _ _ _ false i j (fun s e r => both_available s bits e t r p q he)
        (by simp)

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
