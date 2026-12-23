import FormalProof4FHE.LWE.GSWOneCircularReorderZero

/-! # Secret-selected affine phases compared with the full stored zero key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Body" => Fin M → ZMod q

variable (χ : ProbComp (ZMod q))

theorem affine_score (a : Raw) (s : Bits d) (t : Half) :
    score (Twin.fixed χ M s) (onHalf g p D e (pad e (0,phase g p t s) + a)) =
      score (Twin.fixed χ M s) (onHalf g p D e (pad e t + a)) :=
  sub_left_inj.mp (normalize g p D e χ a t s).symm

noncomputable def gapAt (F : Bits d → Body) :=
  accept g p D e χ F - Pr[= true | zero g n p χ >>= D].toReal

theorem gap_formula (t : Bits d → Half) :
    gapAt g p D e χ (fun s ↦ phase g p (t s) s) =
      𝔼 b, 𝔼 B, 𝔼 s, sensitivity g p D e χ
        (pad e (correction g p e b) + exterior g p e b B) (t s - correction g p e b) s := by
  unfold gapAt
  rw [disintegrate, zero_average g p D e χ]
  simp only [← Finset.expect_sub_distrib, affine_score]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  unfold sensitivity
  rw [← add_assoc, ← pad_sum, sub_add_cancel]

theorem genuine :
    advantage g n p χ D = |gapAt g p D e χ (Restriction.internal e g p)| := by
  unfold advantage ProbComp.boolDistAdvantage gapAt accept
  rw [probOutput_congr rfl (Restriction.full e g p χ D)]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem selected {r : ℕ → ℕ} (P N : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (e : LayoutAt r k)
        (t : Fin (N.eval k) → HalfAt r k) (pick : Bits (r k) → Fin (N.eval k)),
        |gapAt (native k) (publicSamples k) D e (fresh k)
          (fun s ↦ phase (native k) (publicSamples k) (t (pick s)) s)| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P N hl
  refine ⟨ε,hε,?_⟩
  intro k L hd u t pick
  rw [gap_formula _ _ _ _ _ (fun s ↦ t (pick s))]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans ?_
  let c := correction (native k) (publicSamples k) u b
  exact h k L hd u (fun _ ↦ pad u c + exterior (native k) (publicSamples k) u b B)
    (fun i ↦ t i - c) pick

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
