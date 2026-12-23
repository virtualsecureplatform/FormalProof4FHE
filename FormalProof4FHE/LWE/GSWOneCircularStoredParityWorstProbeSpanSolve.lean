import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanEncode

/-! # A circuit for membership in the span of a list of responses -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem dot_build {X : Type} {Z : Signals X} (a b : X → I → Bool)
    {m n : ℕ} (ha : ∀ i, Builds Z {fun x ↦ a x i} m)
    (hb : ∀ i, Builds Z {fun x ↦ b x i} n) (T : Finset I) :
    Builds Z {fun x ↦ dot T (a x) (b x)} (T.card*(m+n+1+1)) := by
  induction T using Finset.induction_on with
  | empty =>
    simp [dot]
    exact Builds.constant _ _
  | @insert i T hi ih =>
    simp only [dot_insert T i hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact (combine (combine (ha i) (hb i) (· && ·)) ih (· ^^ ·)).budget (by omega)

noncomputable def member {n : ℕ} (A : I → Prediction.Bits n) (y : Prediction.Bits n) :=
  decide (∃ c, encode A c = y)

theorem member_eq {n : ℕ} (a : I → Fin n) (ha : Function.Injective a)
    (A : I → Prediction.Bits n) (y : Prediction.Bits n) :
    member A y = decide (∀ j, encode A (solve (system a A y) (origin n) ∘ a) j = y j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [member,decide_eq_true_eq,← funext_iff]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨x,hx⟩ := Function.Injective.surjective_comp_right ha c
    change x ∘ a = c at hx
    have hs := (system_fixed a A y x).mpr (by rw [hx,hc])
    exact (system_fixed a A y _).mp (Eliminate.fixed (system_flat a A y) hs _)
  exact fun h ↦ ⟨_,h⟩

variable (a : I → Fin (dimension k)) (A : View k → I → Secret k) (y : Secret k)

def innerCost (n b : ℕ) := n*(0+b+1+1)

theorem solve_build {b : ℕ} (hI : Fintype.card I ≤ N)
    (hA : ∀ i j, Builds S {fun v ↦ A v i j} b) (l : Fin N) :
    Builds S {fun v ↦ solve (system a (A v) y) (origin N) l}
      (N * (N * Compile.work k (innerCost N b + 2))) := by
  apply Compile.project k (origin N) (fun v ↦ system a (A v) y) _ l
  intro U z i
  let c := fun v ↦ U v (Compile.seed k (origin N) z)
  have hw : S ⊆ Compile.pool k (origin N) U := Set.subset_union_left
  have he := dot_build (fun v ↦ c v ∘ a) (fun v j ↦ A v j i)
    (fun j ↦ Compile.input k (origin N) U z (a j))
    (fun j ↦ (Builds.wires hw).series (hA j i)) Finset.univ
  rw [Finset.card_univ] at he
  have hh := combine (combine (Compile.input k (origin N) U z i)
    (Builds.constant _ (y i)) (· ^^ ·)) he (· ^^ ·)
  exact (combine hh (Compile.input k (origin N) U z i) (· ^^ ·)).budget (by
    unfold innerCost
    simp only [zero_add]
    have := Nat.mul_le_mul_right (b+1+1) hI
    omega)

noncomputable def testPoly (P : Polynomial ℕ) :=
  let b := size * (0+P+1+1)+2
  let w := (size+1+1)*size*((b+0+1+(b+0+1)+1+(b+0+1)+1)+(0+0+1)+1+0+1)
  size*(size*(size*(size*w)+P+1+1)+0+1+1)

theorem member_build (P : Polynomial ℕ) (hI : Fintype.card I ≤ N)
    (hA : ∀ i j, Builds S {fun v ↦ A v i j} (P.eval k)) :
    Builds S {fun v ↦ member (A v) y} ((testPoly P).eval k) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin N)
    (by rw [Fintype.card_fin]; exact hI)
  let c := fun v ↦ solve (system a (A v) y) (origin N) ∘ a
  have hx (i : Fin N) := dot_build c (fun v j ↦ A v j i)
    (fun j ↦ solve_build k a A y hI hA (a j)) (fun j ↦ hA j i) Finset.univ
  have he := IntervalCover.Circuit.Gates.Validation.every
    (fun i v ↦ encode (A v) (c v) i = y i)
    (fun i ↦ combine (hx i) (.constant _ (y i)) (fun u v ↦ decide (u = v)))
  simp_rw [member_eq a a.injective]
  rw [Fintype.card_fin,Finset.card_univ] at he
  simp only [testPoly,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_ofNat,size_eq]
  have hb := he.budget (Nat.mul_le_mul_left N (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hI) 0) 1) 1))
  convert hb using 2
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [c]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
