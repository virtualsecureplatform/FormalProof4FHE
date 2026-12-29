module
public import FormalProof4FHE.HasteBoots.HayateTwoOracles

@[expose] public section
/-!
# Splitting a random tape oracle by input and output coordinates

Every address returns 4608 bytes, including those at which the
verifier uses only a 64-byte digest. The unused suffix at each
digest address is independent of both working tables. The final
bound may therefore be proved separately for each suffix table.
-/
namespace FormalProof4FHE.HasteBoots.HayateRandomTape

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateAverage (mean)
open HayatePurification (Hash)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

abbrev Tail := Fin 4544 → Byte

def split : Tape ≃ Digest × Tail :=
  (Equiv.arrowCongr (finSumFinEquiv (m := 64) (n := 4544)).symm (Equiv.refl Byte)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem leading (v : Tape) (i : Fin 64) :
    (split v).1 i = v (Fin.castAdd 4544 i) := rfl

theorem difference (v w : Tape) : split (v-w) = split v - split w := rfl

theorem combine (t : Tape) (h : Digest) (y : Tail) :
    split.symm ((split t).1-h,(split t).2) - split.symm (0,y) = t - split.symm (h,y) := by
  apply split.injective
  rw [difference,difference,split.apply_symm_apply,split.apply_symm_apply,split.apply_symm_apply]
  exact Prod.ext (sub_zero _) rfl

variable {D X A B : Type}

abbrev Table (D X : Type) := D ⊕ X → Tape

def join (f : D → Tape) (h : Hash X) (y : X → Tail) : Table D X :=
  Sum.elim f fun x => split.symm (h x,y x)

def parts (D X : Type) : Table D X ≃ (X → Tail) × (D → Tape) × Hash X where
  toFun u := (fun x => (split (u (.inr x))).2,fun d => u (.inl d),fun x => (split (u (.inr x))).1)
  invFun z := join z.2.1 z.2.2 z.1
  left_inv u := by
    funext z
    cases z with
    | inl => rfl
    | inr x => exact split.symm_apply_apply (u (.inr x))
  right_inv z := by
    obtain ⟨y,f,h⟩ := z
    simp [join]

variable [Fintype A] [Fintype B] [Fintype D] [Fintype X]

theorem reindex (e : A ≃ B) (s : A → ℝ) :
    mean s = mean (fun b => s (e.symm b)) := by
  unfold mean
  rw [Equiv.sum_comp e.symm s,Fintype.card_congr e]

theorem together (s : A × B → ℝ) :
    mean s = mean fun a => mean fun b => s (a,b) := by
  rw [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm]
  simp only [mean,← sum_div,div_div]

variable [DecidableEq D] [DecidableEq X]

theorem uniform (s : Table D X → ℝ) :
    mean s = mean fun y => mean fun f => mean fun h => s (join f h y) := by
  rw [reindex (parts D X),together]
  exact congrArg mean (funext fun _ => together _)

theorem bound (s : Table D X → ℝ) {b : ℝ}
    (h : ∀ y, (mean fun f => mean fun g => s (join f g y)) ≤ b) : mean s ≤ b := by
  rw [uniform]
  exact HayateAverage.le h

end
end FormalProof4FHE.HasteBoots.HayateRandomTape
