import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryDensity

/-! # Binary LWE security of kernel search with restricted dependence on the controls -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryAuxiliary
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

open IntervalCover.Circuit.Gates.Decode (unpack)



open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "S" => Circuit.wires k

def Covers (Z : Finset (Batch k)) (f : Guess k) : Prop :=
  ∀ (x : Batch k) (s : Secret k), ∃ z ∈ Z, (applyShift k z s).2 j₀ = 0 ∧
    f (save (x + (0,cross k s))) = f (save (x + (0,(applyShift k z s).2)))

theorem atFirst (s : Secret k) : cross k s j₀ = 0 :=
  inactive k s _ (public_untouched k _)

theorem preserve {Z : Finset (Batch k)} {f : Guess k} (h : Covers k Z f)
    (g : View k → View k) (r : Batch k → Batch k)
    (hr : ∀ x z, z j₀ = 0 → g (save (x + (0,z))) = save (r x + (0,z))) :
    Covers k Z (f ∘ g) := by
  intro x s
  obtain ⟨z,hz,h0,he⟩ := h (r x) s
  refine ⟨z,hz,h0,?_⟩
  simp only [Function.comp_apply,hr _ _ (atFirst k s),hr _ _ h0,he]

theorem edit {Z : Finset (Batch k)} {f : Guess k} (h : Covers k Z f) (i : Carry.IndexAt k) :
    Covers k Z (Equation.reverse k f i) := by
  apply preserve k h (Carry.edit k (Carry.roll k i))
    (fun x ↦ (x.1,Function.update x.2 j₀ (Carry.roll k i (x.2 j₀))))
  intro x z hz
  simp only [Carry.edit,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,add_zero,
    Pi.add_apply,hz]
  apply congrArg (storeTranscript (native k))
  refine Prod.ext rfl ?_
  funext j
  by_cases he : j = j₀ <;> simp [he,hz]

theorem erase {Z : Finset (Batch k)} {f : Guess k} (h : Covers k Z f) (a : Option (Fin N)) :
    Covers k Z (Homogeneous.erase k f a) := by
  cases a with
  | none => exact h
  | some i =>
    apply preserve k h (Homogeneous.clear k i)
      (fun x ↦ (x.1 - Kernel.spike k i (x.2 j₀),Function.update x.2 j₀ 0))
    intro x z hz
    simp only [Homogeneous.clear,unpack,readView_storeTranscript,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,add_zero,
      Pi.add_apply,hz]
    apply congrArg (storeTranscript (native k))
    refine Prod.ext rfl ?_
    funext j
    by_cases he : j = j₀ <;> simp [he,hz]

variable (F : ∀ j, Guess j) {P : Polynomial ℕ} (Z : ∀ j, Finset (Batch j)) (Q : Polynomial ℕ)
  (hl : Hard dimension)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
  (hc : ∀ j, Covers j (Z j) (F j))
  (hz : ∀ᶠ j in Filter.atTop, (Z j).card ≤ Q.eval j)
include hl hf hc hz

theorem original :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  let T := fun j ↦ (Z j).image (fun z ↦ genuine j + z : Batch j → Batch j)
  have ht : ∀ᶠ j in Filter.atTop, (T j).card ≤ Q.eval j := by
    filter_upwards [hz] with j hj
    exact Finset.card_image_le.trans hj
  refine negligible_of_le ?_ (Affine.menu F hl hf T Q ht)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Correction.diagonal]
  apply Span.mono_E
  intro x
  obtain ⟨z,hz',_,he⟩ := hc j (x.2 + applyShift j (genuine j) x.1) x.1
  refine le_trans ?_ (Finset.single_le_sum (fun z _ ↦ Affine.nonneg F j x z)
    (Finset.mem_image_of_mem (fun z ↦ genuine j + z : Batch j → Batch j) hz'))
  have ha : applyShift j (genuine j + z) x.1 =
      applyShift j (genuine j) x.1 + (0,(applyShift j z x.1).2) := by
    simp [applyShift,genuine,vecMul_add,add_assoc]
  simp only [response,reward,split_signal,ha,← add_assoc,he,le_refl]

theorem equation :
    negligible (fun j ↦ ENNReal.ofReal (Equation.success j (F j))) := by
  choose i hi using fun j ↦ Equation.choose_reverse j (F j)
  have he := original (fun j ↦ Equation.reverse j (F j) (i j)) Z Q hl
    (P := queryPoly (queryPoly P)) (fun j l ↦ Equation.Gates.undo j (hf j l) (i j))
    (fun j ↦ edit j (hc j) _) hz
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (size+2))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [Polynomial.eval_add,Polynomial.eval_ofNat,size_eq,Nat.cast_add,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hi j hj)

theorem kernel :
    negligible (fun j ↦ ENNReal.ofReal (Homogeneous.success j (F j))) := by
  choose a ha using fun j ↦ Homogeneous.backward j (F j)
  exact Homogeneous.Gates.transfer (equation (fun j ↦ Homogeneous.erase j (F j) (a j)) Z Q hl
    (P := Homogeneous.Gates.budget P)
    (fun j l ↦ Homogeneous.Gates.erase_size j (F j) _ l (hf j l))
    (fun j ↦ erase j (hc j) _) hz) ha

theorem projected :
    negligible (fun j ↦ ENNReal.ofReal (BinaryMatrix.success j (F j))) :=
  (BinaryMatrix.equivalent F).mp ((Relation.equivalent F).mp
    ((Planted.equivalent F).mp (kernel F Z Q hl hf hc hz)))

omit hf hc in
theorem full (G : ∀ j, BinarySearch.Solver j)
    (hg : ∀ j l, Builds (Circuit.wires j) {fun v ↦ G j v l} (P.eval j))
    (hc' : ∀ j, Covers j (Z j) (BinarySearch.project j (G j))) :
    negligible (fun j ↦ ENNReal.ofReal (BinarySearch.success j (G j))) := by
  refine negligible_of_le ?_ (projected (fun j ↦ BinarySearch.project j (G j)) Z Q hl
    (P := P) (fun j i ↦ hg j (Sum.inl i)) hc' hz)
  exact fun j ↦ ENNReal.ofReal_le_ofReal (BinarySearch.forward j (G j))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryAuxiliary
