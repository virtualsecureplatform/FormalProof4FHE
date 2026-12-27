import FormalProof4FHE.LWE.GSWOneCircularBareTriangleCompiler

/-! # Keeping the secret fixed through the stored-key test -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BareTriangle

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## A fixed hidden vector through the full stored-key observer -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "W" => UniformInterval.sample q

open Restriction (join masks extend shift reduce known)
variable (R t : ℕ) (D : Observer g n pub) (s : Bits d)

theorem true_law :
    score (output e g pub R t s true) (reduce e g pub D) =
      𝔼 b : Bits o, score (fixedRealView (p := pub) g (W R t) (join e Bool (s,b)))
        (liftObserver g n pub D) := by
  unfold score
  rw [← StoredParity.average]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [output,ite_true,Reduction.draw,Reduction.emit,zero_add,Restriction.reduce,
    fixedRealView,GSWBinaryRandomization.realView,bind_assoc,LawfulMonad.pure_bind]
  rw [Restriction.rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  let E := (masks (q := q) (m := M) e).trans (Equiv.subRight (Restriction.shift e g pub b))
  conv_rhs => rw [← Restriction.split_draw E]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have hs := Layout.signal_eq g n pub (join e Bool (s,b))
  unfold GSWMixedStoredView.shape GSWMixedStoredView.weight at hs
  rw [hs,Restriction.extend_eq,Restriction.internal,sub_add_cancel,
    add_assoc _ (vecMul _ (Layout.affine _ _ _))]
  rfl

def project {r : ℕ} (X : BatchTranscript (ZMod q) n r) : BatchTranscript (ZMod q) d r :=
  (fun i ↦ X.1 (e (.inl i)),X.2)

omit [NeZero q] in
theorem left {r : ℕ} (A : Restriction.Masks q d r) (B : Restriction.Masks q o r)
    (z : Fin r → ZMod q) : project e (masks e (A,B),z) = (A,z) := by
  refine Prod.ext ?_ rfl
  funext i
  change Sum.elim (fun i ↦ A i) (fun j ↦ B j) (e.symm (e (.inl i))) = A i
  rw [Equiv.symm_apply_apply]
  rfl

theorem false_law (F : Funs) :
    score (output e g pub R t s false) F =
      score (Tangent.Twin.fixed (W R t) M (Core.pad e s)) (fun X ↦ F (project e X)) := by
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [output,Bool.false_eq_true,ite_false,Reduction.draw,Reduction.emit,zero_add,
    Pi.zero_apply,add_zero,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind]
  conv_rhs => rw [← Restriction.split_draw (masks (q := q) (m := M) e)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  conv_lhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Restriction.Masks q o M) (by simp)]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have hz : (binaryEmbed (fun _ : Fin o ↦ false) : Fin o → ZMod q) = 0 := by
    funext i
    simp [binaryEmbed]
  rw [Core.pad,Restriction.joined,hz,zero_vecMul,add_zero]
  simp only [left]

theorem uniform_project (F : Funs) :
    score ($ᵗ BatchTranscript (ZMod q) n M) (fun X ↦ F (project e X)) =
      score ($ᵗ BatchTranscript (ZMod q) d M) F := by
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  rw [← Restriction.split_draw (Equiv.refl (BatchTranscript (ZMod q) n M))]
  rw [← Restriction.split_draw (Equiv.refl (BatchTranscript (ZMod q) d M))]
  simp only [Equiv.refl_apply]
  conv_lhs => rw [← Restriction.split_draw (masks (q := q) (m := M) e)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  simp only [left]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

end

/-! ## Reading a smaller mask from the stored key -/

section

open NativeTriangle (DimFamily)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank observe_blank)

variable (m : DimFamily) (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "Keys" => Bits (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "pad" => Core.pad (NativeTriangle.split m k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "fix" => observe k
local notation "wire" => StoredParity.Circuit.wires k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "obs" => HelperEntropy.Observation k
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "mid" => batch (modulus k) (m.len k) (count k) (width k)
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)

def projected (D : offer) : offer := fun y ↦ reduce D (project E (readRaw y))

theorem saved (D : offer) (x : obs) : projected m k D (save x) = reduce D (project E x) := by
  simp only [projected,unpack,readView_storeTranscript]

theorem uniform (D : offer) : score fair (projected m k D) = score fair D := by
  have hu := uniform_project E g pub (reduce D)
  unfold score at hu ⊢
  rw [probOutput_congr rfl (Core.uniform_law E g pub D)] at hu
  refine Eq.trans ?_ hu
  simp only [GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,saved]

theorem ordinary (D : offer) (x : Keys) :
    score (output E g pub rad retry x false) (reduce D) =
      fix (projected m k D) (pad x) (blank k) := by
  rw [false_law,observe_blank]
  rw [show liftObserver g N pub (projected m k D) =
    fun x ↦ reduce D (project E x) from funext (saved m k D)]
  rfl

theorem project_gates (P : Polynomial ℕ) (D : offer) (hD : Mixture wire D (P.eval k)) :
    Mixture wire (projected m k D) ((queryPoly (queryPoly P)).eval k) := by
  let f := fun y ↦ project E (readRaw y)
  have hs : pull f mid ⊆ wire := by
    rintro _ ⟨_,⟨⟨i,c,j⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨(i.map (fun z ↦ E (.inl z)),c,j),rfl⟩,by cases i <;> rfl⟩
  obtain ⟨I,inst,μ,r,hp,h1,hr,ha⟩ := NativeTriangle.exterior m k P D hD
  refine ⟨I,inst,μ,fun i ↦ r i ∘ f,hp,h1,?_,fun y ↦ ha (f y)⟩
  intro i
  have ht := (hr i).subst f
  rw [show pull f {r i} = {r i ∘ f} from Set.image_singleton] at ht
  have hx := Builds.series (.wires hs) ht
  rwa [zero_add] at hx

end

end FormalProof4FHE.LWE.GSWOneCircular.BareTriangle
