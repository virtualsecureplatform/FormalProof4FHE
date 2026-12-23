import FormalProof4FHE.LWE.GSWOneCircularTangentBlock
import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleLevels

/-! # Padding an LWE test that needs the total parity of the secret -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
open Restriction Interaction Prediction GSWSampling Tangent Tangent.Clique Extrapolate

variable {q l d M : ℕ} [NeZero q] (χ : ProbComp (ZMod q))


def pairs (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (d+d) := finSumFinEquiv

def parity (a : Bits l) := Parity.walsh (fun _ ↦ true) a

theorem parity_pair (a b : Bits d) :
    parity (joinKey (pairs d) (a,b)) = parity b := by
  have h := Paired.character (pairs d) a b (fun _ ↦ true)
  simp [Parity.first,Parity.second,Parity.combine,Parity.walsh,Parity.bitSign] at h
  exact_mod_cast (show (parity (joinKey (pairs d) (a,b)) : ℝ) = parity b by
    simpa [parity,Parity.walsh,Parity.bitSign] using h)

theorem parity_join (E : Fin d ⊕ Fin (l-d) ≃ Fin l) (a : Bits d) (b : Bits (l-d)) :
    parity (join E Bool (a,b)) = parity a * parity b := by
  unfold parity Parity.walsh
  rw [← E.prod_comp, Fintype.prod_sum_type]
  simp [join]

variable {W : Groups l} (hw : d+d ≤ W.card)
  (T : Bits l → BatchTranscript (ZMod q) l M → ProbComp Bool)

def wrap (z : Bits (d+d)) :=
  Color.mix fun b : Bits (l-(d+d)) ↦
    Tangent.Path.Block.pad (layout hw) b (T (join (layout hw) Bool (z,b)))

def liftTest := extend (pairs d) (wrap hw T) (fun _ ↦ false)

theorem lift_delta
    (ht : ∀ x y, parity x = parity y → (∀ u, replace W x u = replace W y u) → T x = T y) :
    delta (LearningWithErrors.distr (binary d M χ))
      (LearningWithErrors.uniformDistr (binary d M χ)) (liftTest hw T) =
    𝔼 s, delta (Twin.fixed χ M s) ($ᵗ BatchTranscript (ZMod q) l M) (T s) := by
  let E := layout hw
  let key := joinKey (pairs d)
  have hs (a b : Bits d) : wrap hw T (key (a,b)) = wrap hw T (key (fun _ ↦ false,b)) := by
    unfold wrap
    congr 1
    funext c
    congr 1
    apply ht
    · rw [parity_join,parity_join,parity_pair,parity_pair]
    intro u
    rw [independent hw,independent hw (key (fun _ ↦ false,b))]
  let A := liftTest hw T
  have he : delta (LearningWithErrors.distr (binary d M χ))
      (LearningWithErrors.uniformDistr (binary d M χ)) A =
      𝔼 a, delta (Twin.fixed χ M a) ($ᵗ BatchTranscript (ZMod q) d M) A := by
    unfold delta score
    rw [probOutput_congr rfl (Joint.fixed χ A),
      BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty, Fintype.expect_eq_sum_div_card,
      show LearningWithErrors.uniformDistr (binary d M χ) = ($ᵗ BatchTranscript (ZMod q) d M) from
        AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  have hu : score ($ᵗ BatchTranscript (ZMod q) d M) A = 𝔼 b, score ($ᵗ BatchTranscript (ZMod q) (d+d) M) (wrap hw T (key (fun _ ↦ false,b))) := by
    unfold score A liftTest
    rw [probOutput_congr rfl (Paired.uniform _ _ _),
      BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  let f (z : Bits (d+d)) := delta (Twin.fixed χ M z) ($ᵗ BatchTranscript (ZMod q) (d+d) M) (wrap hw T z)
  rw [he]
  trans 𝔼 z, f z
  · rw [← Fintype.expect_equiv key (fun x ↦ f (key x)) _ (fun _ ↦ rfl),
      ← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun a _ ↦ ?_
    rw [delta,hu]
    unfold A liftTest
    rw [Energy.fixed, ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun b _ ↦ ?_
    unfold f delta
    rw [hs a b]
  let F (s : Bits l) := delta (Twin.fixed χ M s) ($ᵗ BatchTranscript (ZMod q) l M) (T s)
  rw [← Fintype.expect_equiv (join E Bool) (fun x ↦ F (join E Bool x)) F (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  unfold f wrap
  rw [Color.mix_delta]
  exact Finset.expect_congr rfl fun b _ ↦ Tangent.Path.Block.pad_delta _ χ b _ z

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
