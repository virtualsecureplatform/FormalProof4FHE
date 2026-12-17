import FormalProof4FHE.LWE.GSWOneCircularReorderConditional

/-! # Flooding and the maximum over all bounded Boolean tests -/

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
local notation "Wide" => BatchTranscript (ZMod q) n (M+M)
local notation "Double" => BatchTranscript (ZMod q) d (M+M)
local notation "cut" => splitEquiv (ZMod q) n M M

local notation "Half" => BatchTranscript (ZMod q) d M


omit [NeZero q] in
theorem translate_test (z : Raw × Raw) (u : Double) :
    (fun x ↦ test g p D e z (x+u)) = test g p D e (cut (pad e u) + z) := by
  funext x
  simp only [test,pad_sum,cut_add,Prod.fst_add,Prod.snd_add,both,shifted,gate,add_assoc]

theorem flood (χ extra : ProbComp (ZMod q)) (b : ℝ)
    (hb : ∀ z, LearningWithErrors.realAdvantage (binary d (M+M) χ) (test g p D e z) ≤ b)
    (z : Raw × Raw) :
    LearningWithErrors.realAdvantage (binary d (M+M) χ)
      (NoiseFlooding.reduction extra (test g p D e z)) ≤ b := by
  let L := binary d (M+M) χ
  let X := LearningWithErrors.distr L
  let Y := LearningWithErrors.uniformDistr L
  let C := ProbComp.sampleIID (M+M) extra
  let K := fun f : Fin (M+M) → ZMod q ↦ fun x : Double ↦ test g p D e z (x.1,x.2+f)
  have hk (f) : 4 * |delta X Y (K f)| ≤ 4*b := by
    have he : K f = test g p D e (cut (pad e (0,f)) + z) := by
      rw [← translate_test]
      funext x
      change test g p D e z (x.1,x.2+f) = test g p D e z (x.1+0,x.2+f)
      rw [add_zero]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := hb (cut (pad e (0,f)) + z)
    rw [advantage_eq_boolDistAdvantage] at h
    exact h
  have he : NoiseFlooding.reduction extra (test g p D e z) =
      fun x ↦ C >>= fun f ↦ K f x := by
    funext x
    simp only [NoiseFlooding.reduction,NoiseFlooding.flood,bind_assoc,pure_bind,C,K]
  rw [he,advantage_eq_boolDistAdvantage]
  exact le_of_mul_le_mul_left (mixture X Y C K (4*b) hk) (by norm_num : (0:ℝ) < 4)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem maximum (r : ℕ → ℕ) (P : Polynomial ℕ) (k : ℕ) :
    ∃ f : Input r k → Bool, Builds (inputs r k) {f} (P.eval k) ∧
      ∀ t : Input r k → Bool, Builds (inputs r k) {t} (P.eval k) → cost r k t ≤ cost r k f := by
  classical
  let A := Finset.univ.filter (fun f : Input r k → Bool ↦ Builds (inputs r k) {f} (P.eval k))
  have hn : A.Nonempty := ⟨fun _ ↦ false, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,.budget (.constant _ _) (Nat.zero_le _)⟩⟩
  obtain ⟨f,hf,hh⟩ := Finset.exists_max_image A (cost r k) hn
  exact ⟨f,(Finset.mem_filter.mp hf).2,fun t ht ↦ hh t
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)⟩

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
