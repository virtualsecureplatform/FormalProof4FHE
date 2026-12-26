module
public import FormalProof4FHE.HasteBoots.WhirMultiInteraction

@[expose] public section
/-! Sample the two public domains once. Condition only on setup, never
on a previous verdict, and integrate the resulting online work bound. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiCompose
open InputIndexedOracle MeasureTheory
open WhirHonestStreamProfile (Profile)
open WhirMultiInteraction (Strategy Budget succeeds reduce specialize)
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiBound (event)
open scoped Classical
noncomputable section

structure Verifier where
  profile : Profile
  parse : Input → Option WhirPbsCase.Request
  size : profile.n ≤ 2^22

variable {P : Type} [Countable P] (register : World → P) (good : P → Prop)
    (build : P → Verifier) (attack : P → Strategy)

def online (B : Budget) : Set Tape := {z |
  let p := register z.1
  succeeds (build p).profile (build p).parse z (attack p) B}

def failure (B : Budget) : Set Tape :=
  ({u | ¬ good (register u)} ×ˢ Set.univ) ∪ online register build attack B

def Valid (W : ℕ) (B : Budget) :=
  ∀ (r : Profile) (parse : Input → Option WhirPbsCase.Request) (s : WhirMultiGame.Play),
    r.n ≤ 2^22 → law (event r parse s B) ≤ ((W-1 : ℕ) : ENNReal) / 2^128

def Down (B : Budget) := ∀ i j v n, i ≤ j → B j v n → B i v n

theorem integrate (seen : Seen register) (W : ℕ) (B : Budget)
    (down : Down B) (sound : Valid W B) :
    (law.prod law) (online register build attack B) ≤ ((W-1 : ℕ) : ENNReal) / 2^128 := by
  have meas : MeasurableSet (online register build attack B) :=
    branch (f := fun z : Tape => register z.1) (fun a => measurable_fst (seen a))
      (fun p z => succeeds (build p).profile (build p).parse z (attack p) B)
      (fun _ => WhirMultiInteraction.measurable ..)
  rw [Measure.prod_apply meas]
  refine (lintegral_mono (g := fun _ => ((W-1 : ℕ) : ENNReal) / 2^128) ?_).trans ?_
  · intro u
    let p := register u
    refine (measure_mono ?_).trans (sound _ (build p).parse (specialize u (attack p)) (build p).size)
    intro w hit
    obtain ⟨q,v,n,h,k,le,paid⟩ := reduce (build p).profile (build p).parse
      (u,w) (attack p) B hit
    exact ⟨q,v,n,h,down _ _ _ _ le paid⟩
  · simp

theorem joint (seen : Seen register)
    (risk : law {u | ¬ good (register u)} ≤ 1 / 2^460)
    (W : ℕ) (lo : 1 ≤ W) (B : Budget) (down : Down B) (sound : Valid W B) :
    (law.prod law) (failure register good build attack B) ≤ (W : ENNReal) / 2^128 := by
  refine (measure_union_le _ _).trans ?_
  rw [Measure.prod_prod,measure_univ,mul_one]
  refine (add_le_add risk (integrate register build attack seen W B down sound)).trans ?_
  have le : (1 : ENNReal) / 2^460 ≤ 1 / 2^128 :=
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 128 ≤ 460)) _
  refine (add_le_add le le_rfl).trans ?_
  rw [← ENNReal.add_div,← Nat.cast_one (R := ENNReal),← Nat.cast_add,
    Nat.add_sub_of_le lo]

theorem sender (W : ℕ) (hi : W ≤ 2^128) : Valid W (WhirMultiSender.bounded W) :=
  fun r parse s size => WhirMultiSender.online r parse s size W hi

theorem senderDown (W : ℕ) : Down (WhirMultiSender.bounded W) :=
  fun _ _ _ _ le h => ⟨(Nat.add_le_add_right le _).trans h.1,h.2⟩

/-- No submission ceiling when the budget also counts the public verifier
calls used to answer submissions. -/
def full (W : ℕ) : Budget := fun q v n => q + v + 256 * n ≤ W

theorem total (W : ℕ) : Valid W (full W) := by
  intro r parse s size
  rcases Set.eq_empty_or_nonempty (event r parse s (full W)) with empty|⟨w,q,v,n,hit,paid⟩
  · rw [empty,measure_empty];exact zero_le
  have pos := (WhirMultiGame.counts r parse w hit).1
  unfold full at paid
  refine (measure_mono ?_).trans (WhirMultiBound.total r parse s size (W-1) (by omega))
  rintro u ⟨i,j,k,h,le⟩
  have hk := (WhirMultiGame.counts r parse u h).1
  unfold full at le
  exact ⟨i,j,k,h,by omega⟩

theorem fullDown (W : ℕ) : Down (full W) :=
  fun _ _ _ _ le h => (Nat.add_le_add_right (Nat.add_le_add_right le _) _).trans h

end
end FormalProof4FHE.HasteBoots.WhirMultiCompose
