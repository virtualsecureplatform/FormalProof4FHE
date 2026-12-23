import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitFeatures

/-! # From a shared translation model to genuine bit security -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

def ModelError (ε : ℝ) := ∃ (u : LeftFn) (v : RightFn), Accurate k D r u v ε

def ModelFamily (P : Polynomial ℕ) : Prop :=
  ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
    ∀ᶠ j in Filter.atTop, ModelError j (O j) (P.eval j) (ε j)

include hl ho in
theorem model_secure (P : Polynomial ℕ) (h : ModelFamily O P) :
    negligible (fun j ↦ ENNReal.ofReal |forecast j (idx j) (O j) - 1/2|) := by
  obtain ⟨ε,he,hm⟩ := h
  let C := P+Polynomial.C 2
  refine negligible_of_eventuallyLE ?_ (scaled (C*C)
    (negligible_ofReal_add he (pair_bias_secure idx O hl B ho)))
  filter_upwards [hm] with j hj
  obtain ⟨u,v,hv⟩ := hj
  rw [Polynomial.eval_mul,show C.eval j = P.eval j + 2 by simp [C]]
  exact ENNReal.ofReal_le_ofReal (model_bound j _ _ _ _ u v (by omega) (by omega) hv)

/-- One feature vector depends only on the second translation.
The other may depend on the entire input and the first translation. -/
def Shared : Prop :=
  ∃ (u : Batch k → Edges k → Fin r → ℝ) (v : RightFn),
    ∀ a z w, readout k D (a + (0,expand k (w-z))) - 1/2 = u a z ⬝ᵥ v w

theorem model_shift (h : Shared k D r) (y : Batch k) :
    ModelError k (moved k D y) r 0 := by
  obtain ⟨u,v,h⟩ := h
  let U' := fun (x : X) ↦ u (x.2 + y)
  have he (z w) : featureError k (moved k D y) r U' v z w = 0 := by
    unfold featureError
    have hx (x : X) : signalBit k (moved k D y) x (w-z) = U' x z ⬝ᵥ v w := by
      simp only [signalBit,alter,read_moved]
      rw [add_right_comm]
      exact h _ _ _
    simp only [hx,sub_self,abs_zero,expectation_const]
  exact ⟨U',v,by simp [Accurate,he,expectation_const]⟩

theorem moved_small (hh : Small O B) (y : ∀ j, Batch j) :
    Small (fun j ↦ moved j (O j) (y j)) (queryPoly B) := by
  intro j
  rw [query_eval]
  obtain ⟨J',inst,p,f,hn,ht,hf,he⟩ := IntervalCover.Circuit.Gates.Decode.translated
    (native j) (publicSamples j) (show modulus j = 2^width j by unfold modulus; rfl)
    (hh j) (y j)
  exact ⟨J',inst,p,f,hn,ht,fun a ↦ (hf a).budget (Nat.le_succ _),he⟩

include hl ho in
theorem shared_gap (P : Polynomial ℕ)
    (hs : ∀ j, Shared j (O j) (P.eval j)) (y : ∀ j, Batch j) :
    negligible (fun j ↦ ENNReal.ofReal |Leakage.gap j
      (StoredParity.signal (native j) (publicSamples j))
        (fun x ↦ readout j (O j) (x + y j))|) := by
  let a := fun j ↦ (⟨0,NeZero.pos _⟩ : Fin (dimension j))
  let g := fun j z ↦ |forecast j (a j) (moved j (O j) z) - 1/2|
  choose w _ hw using fun j ↦ Finset.exists_max_image Finset.univ (g j) Finset.univ_nonempty
  have hu := model_secure a _ hl _ (moved_small O B ho w) P
    ⟨fun _ ↦ 0,by simp only [ENNReal.ofReal_zero]; exact negligible_zero,
      Filter.Eventually.of_forall fun j ↦ model_shift _ _ _ (hs j) _⟩
  refine negligible_of_le ?_ (negligible_ofReal_add hu hu)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [recover j (a j)]
  apply (abs_sub _ _).trans
  have ht (b : Bool) :
      |expectation ($ᵗ Mask j) (fun t ↦ contrast j (a j)
        (StoredParity.signal (native j) (publicSamples j))
        (fun x ↦ readout j (O j) (x + delta j (a j) b t + y j)))| ≤ g j (w j) := by
    apply bounded
    intro t
    apply le_trans _ (hw j (delta j (a j) b t + y j) (Finset.mem_univ _))
    simp only [g,calibration,read_moved,add_assoc,le_refl]
  exact add_le_add (ht true) (ht false)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
