import FormalProof4FHE.LWE.GSWOneCircularWalshStreamStates

/-! # Fresh-key security for randomized read-once programs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshStream

open Prediction
open Parity (combine)
open WalshProduct (signal comparison reserve height portion Ready row row_pay
  family ready exponent product_mean projection_le)

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

open Filter Finset WalshWindow

/-! ## Ordinary randomized read-once branching programs -/

section

variable {n m w a h : ℕ} {S : Type} [Fintype S]
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ

/-- Apply the transitions selected by the input, in increasing index order.
The maps may identify states. -/
def run (p : Fin n → Bool → S → S) (s : K) (x : S) : S :=
  (List.ofFn (fun i ↦ p i (s i))).foldl (fun y q ↦ q y) x

omit [Fintype S] in
theorem run_split (p : Fin (m+n) → Bool → S → S) (s : Bits (m+n)) (x : S) :
    run p s x = run (p ∘ Fin.natAdd m) (s ∘ Fin.natAdd m)
      (run (p ∘ Fin.castAdd n) (s ∘ Fin.castAdd n) x) := by
  unfold run
  rw [List.ofFn_add,List.foldl_append]
  rfl

theorem run_blocks (hw : Fintype.card S ≤ w) (hm : 0 < m)
    (p : Fin n → Bool → S → S) (x : S) (v : S → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    Blocks w m (fun s ↦ v (run p s x)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : n < m
    · exact .last h (fun _ ↦ hv _)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    simp_rw [run_split p]
    exact .step (fun t ↦ run (p ∘ Fin.castAdd b) t x)
      (fun i s ↦ v (run (p ∘ Fin.natAdd m) s i)) hw (fun i ↦ ih b (by omega) _ i)

/-- A read-once branching program with arbitrary transitions in a chosen order. -/
def Program (w : ℕ) (f : Fn) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Fin n → Bool → I → I) (x : I) (v : I → ℝ)
    (π : Equiv.Perm (Fin n)), Fintype.card I ≤ w ∧ (∀ i, |v i| ≤ 1) ∧
      ∀ s, f s = v (run p (s ∘ π) x)

theorem Program.blocks {f : Fn} (h : Program w f) (hm : 0 < m) : Blocks w m f := by
  obtain ⟨I,hI,p,x,v,π,hw,hv,hf⟩ := h
  rw [funext hf]
  exact .order π (run_blocks hw hm p x v hv)

def Random (w : ℕ) (f : Fn) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (g : I → (Bits n → ℝ)),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Program w (g i)) ∧
    ∀ s, f s = ∑ i, p i * g i s

theorem Program.random {f : Fn} (h : Program w f) : Random w f :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,by simp,by simp,fun _ ↦ h,by simp⟩

theorem Random.stream {f : Fn} (h : Random w f) (hw : 0 < w) : Stream w f := by
  obtain ⟨I,hI,p,g,hp,ht,hg,he⟩ := h
  rw [funext he]
  exact .mix p g hp ht fun i ↦ (hg i).blocks (window_pos hw)

end

/-! ## Native security including arbitrary many-to-one state transitions -/

section

open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)
open WalshBand (term average pointwise contrast scale_cancel)
open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)

variable (k : ℕ)
variable {w : ℕ}

theorem programs (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Random (states i) (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply original hl P d hd
  filter_upwards [h,grows.eventually (eventually_ge_atTop 1)] with i hi hw
  exact fun X ↦ (hi X).stream hw

theorem fixed_programs (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (b : ℕ) (hb : 0 < b)
    (h : ∀ᶠ i in atTop, ∀ X, Random b (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  apply fixed hl P d hd b hb
  filter_upwards [h] with i hi
  exact fun X ↦ (hi X).stream hb

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshStream
