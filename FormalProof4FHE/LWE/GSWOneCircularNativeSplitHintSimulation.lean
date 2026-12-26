import FormalProof4FHE.LWE.GSWOneCircularNativeSplitHintMasks

/-! # Simulating both batches with one binary secret -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSplitHint

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeCoupled (index mirror layout response sample common)
open NativeExtend (medium)
open NativeLinearHint (signals advantageAt reroll offset)
open Restriction (join Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)

/-! ## Recovering every permitted response using the fixed exterior bits -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "R" => ZMod q
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Half" => Masks q d ((n+1)*m)
local notation "Raw" => BatchTranscript (ZMod q) n ((n+1)*m)
local notation "HalfRaw" => BatchTranscript (ZMod q) d ((n+1)*m)
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Errors" => Fin ((n+1)*m) → ZMod q
local notation "Parts" => Masks q n m × (Fin n → Masks q n m) × Masks q n m
local notation "Updates" => Masks q d ((n+1)*m) × Masks q d ((n+1)*m)

def complete (r : Bits h) (X : Wide) (v : Errors) : Raw :=
  (X,v + binaryEmbed r ᵥ* outer e X)

/-- The simulator uses the two halves of one ordinary LWE batch. -/
def build (E : Box) (D : Parts) (r : Bits h) (X Y : HalfRaw) : (Raw) × (Raw) :=
  let Z := install e pick E D (X.1,Y.1)
  (complete e r (leftMask Z) X.2,complete e r (rightMask E Z) Y.2)

def encrypt (s : Bits d) (X : Half) (v : Errors) : HalfRaw := (X,binaryEmbed s ᵥ* X + v)

def honest (E : Box) (D : Parts) (s : Bits n) (v w : Errors) : (Raw) × (Raw) :=
  (response D.2.1 D.1 s v,response (mirror E D.2.1) D.2.2 s w)

theorem complete_eq (b : Bool) (s : Bits d) (r : Bits h) (X : Half) (M : Wide)
    (v : Errors) (hm : ∀ i j, live e pick b j → inner e M i j = X i j) :
    same e pick b (complete e r M (binaryEmbed s ᵥ* X + v))
      (M,binaryEmbed (join e Bool (s,r)) ᵥ* M + v) := by
  refine ⟨rfl,fun j hj ↦ ?_⟩
  have h : (binaryEmbed s ᵥ* inner e M) j = (binaryEmbed s ᵥ* X) j := by
    simp only [vecMul,dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg ((binaryEmbed s i : R) * ·) (hm i j hj)
  simp only [complete,Pi.add_apply,split,h]
  abel

theorem build_honest (E : Box) (D : Parts) (r : Bits h) (s : Bits d)
    (U : Updates) (v w : Errors) (F : Reader) (hf : Reads e pick F) :
    accept (F (build e pick E D r (encrypt s U.1 v) (encrypt s U.2 w))) =
      accept (F (honest E (install e pick E D U) (join e Bool (s,r)) v w)) := by
  exact hf _ _ _ _
    (complete_eq e pick true s r _ _ _ (installed_left e pick E D U))
    (complete_eq e pick false s r _ _ _ (installed_right e pick E D U))

end

/-! ## Averaging the simulator over one ordinary binary LWE batch -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "L" => (n+1)*m
local notation "Box" => Fin n → Masks q n m
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Parts" => Masks q n m × (Fin n → Masks q n m) × Masks q n m
local notation "Updates" => Masks q d ((n+1)*m) × Masks q d ((n+1)*m)

variable [NeZero q] (χ : ProbComp (ZMod q))
local notation "Input" => BatchTranscript (ZMod q) d (((n+1)*m)+((n+1)*m))
local notation "law" => LearningWithErrors.distr (binary d (L+L) χ)
local notation "IID" => ProbComp.sampleIID ((n+1)*m) χ
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)

def observe (E : Box) (D : Parts) (r : Bits h) (F : Reader) : Input → ProbComp Bool :=
  Tangent.Twin.run (fun X Y ↦ F (build e pick E D r X Y))

theorem sample_eq (E : Box) (s : Bits n) (F : Reader) :
    sample χ E F s s =
      𝔼 D : (Parts), expectation IID fun v ↦ expectation IID fun w ↦
        accept (F (honest E D s v w)) := by
  simp only [sample,HelperEntropy.exchange IID,NativePad.avg_prod,honest]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun A _ ↦ Finset.expect_congr rfl fun B _ ↦ ?_
  exact swapE _ _ _

theorem trial (E : Box) (D : Parts) (r : Bits h) (F : Reader) :
    score law (observe e pick E D r F) =
      𝔼 s, 𝔼 U : (Updates), expectation IID fun v ↦ expectation IID fun w ↦
        accept (F (build e pick E D r (encrypt s U.1 v) (encrypt s U.2 w))) := by
  have hr := Tangent.Twin.real χ (fun X Y ↦ F (build e pick E D r X Y))
  unfold LearningWithErrors.realExperiment at hr
  unfold observe Extrapolate.score
  rw [probOutput_congr rfl hr]
  simp only [Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.exchange IID,NativePad.avg_prod,encrypt,Sketch.accept]

theorem conditional (E : Box) (r : Bits h) (F : Reader) (hf : Reads e pick F) :
    (𝔼 D, score law (observe e pick E D r F)) =
      𝔼 s, sample χ E F (join e Bool (s,r)) (join e Bool (s,r)) := by
  simp only [trial,build_honest e pick _ _ _ _ _ _ _ F hf,sample_eq]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  exact install_uniform e pick E (fun D ↦ expectation IID fun v ↦ expectation IID fun w ↦
    accept (F (honest E D (join e Bool (s,r)) v w)))

theorem joint (E : Box) (F : Reader) (hf : Reads e pick F) :
    (𝔼 s, sample χ E F s s) = 𝔼 r, 𝔼 D, score law (observe e pick E D r F) := by
  have h := Fintype.expect_equiv (join e Bool)
    (fun p ↦ sample χ E F (join e Bool p) (join e Bool p))
    (fun s ↦ sample χ E F s s) (fun _ ↦ rfl)
  rw [← h,NativePad.avg_prod,Finset.expect_comm]
  exact Finset.expect_congr rfl fun r _ ↦ (conditional e pick χ E r F hf).symm

end

/-! ## Uniform input supplies uniform responses with the genuine public masks -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "L" => (n+1)*m
local notation "Box" => Fin n → Masks q n m
local notation "HalfRaw" => BatchTranscript (ZMod q) d ((n+1)*m)
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Errors" => Fin ((n+1)*m) → ZMod q
local notation "Parts" => Masks q n m × (Fin n → Masks q n m) × Masks q n m
local notation "Updates" => Masks q d ((n+1)*m) × Masks q d ((n+1)*m)

variable [NeZero q] (χ : ProbComp (ZMod q))
local notation "Input" => BatchTranscript (ZMod q) d (((n+1)*m)+((n+1)*m))
open GSWQuadraticPreimage (splitEquiv)

noncomputable def blank (E : Box) (F : Reader) (D : Parts) :=
  𝔼 v : (Errors), 𝔼 w : (Errors), accept (F ((leftMask D,v),(rightMask E D,w)))

theorem blank_mean (E : Box) (F : Reader) :
    (𝔼 D, blank E F D) = NativeCoupled.uniform E F := by
  simp only [blank,NativeCoupled.uniform,NativePad.avg_prod,leftMask,rightMask]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  rw [Finset.expect_comm]

theorem fair_build (E : Box) (D : Parts) (r : Bits h) (F : Reader) (U : Updates) :
    (𝔼 v, 𝔼 w, accept (F (build e pick E D r (U.1,v) (U.2,w)))) =
      blank E F (install e pick E D U) := by
  let Z := install e pick E D U
  let x := binaryEmbed r ᵥ* outer e (leftMask Z)
  let y := binaryEmbed r ᵥ* outer e (rightMask E Z)
  exact Fintype.expect_equiv (Equiv.addRight x) _ _ fun v ↦
    Fintype.expect_equiv (Equiv.addRight y) _ _ fun w ↦ rfl

theorem fair (E : Box) (D : Parts) (r : Bits h) (F : Reader) :
    score ($ᵗ Input) (observe e pick E D r F) =
      𝔼 U, blank E F (install e pick E D U) := by
  trans 𝔼 p : (HalfRaw) × (HalfRaw), accept (F (build e pick E D r p.1 p.2))
  · simp only [Extrapolate.score,PartialSearch.event,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact Fintype.expect_equiv (splitEquiv (ZMod q) d L L) _ _ fun _ ↦ rfl
  simp only [NativePad.avg_prod]
  refine Finset.expect_congr rfl fun X _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun Y _ ↦ fair_build e pick E D r F (X,Y)

theorem fair_joint (E : Box) (F : Reader) :
    (𝔼 r, 𝔼 D, score ($ᵗ Input) (observe e pick E D r F)) =
      NativeCoupled.uniform E F := by
  simp only [fair,install_uniform,blank_mean,Finset.expect_const Finset.univ_nonempty]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSplitHint
