import FormalProof4FHE.LWE.GSWOneCircularParitySystemsRules

/-! # Adaptive branching on parity systems in stored GSW -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ParitySystems
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeCube (dual_blend)
open CubeBlock (Fits)
open PairQueries (Question Reads full)
open PairBalance (test)
open FreeSet (aux)
open DigitSlice (Observers)

/-! ## Adaptive branching on satisfaction of parity systems -/

section

variable {k n u r b : ℕ}
local notation "Obs" => HelperEntropy.Observation k
local notation "answer" => HelperEntropy.Observation k → ℝ
variable {J : Type} {A B : ℝ}
variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

inductive Reader (r : ℕ) : ℕ → (Obs → ℝ) → Prop
  | leaf (b : ℕ) (a : ℝ) (ha : |a| ≤ 1) : Reader r b (fun _ ↦ a)
  | choose {b : ℕ} {J : Type} (g : Obs → J) (hg : Reads e ∅ g)
      (f : J → Obs → ℝ) (hf : ∀ j, Reader r b (f j)) :
      Reader r b (fun X ↦ f (g X) X)
  | random {b : ℕ} {J : Type} [Fintype J] (μ : ProbComp J)
      (f : J → Obs → ℝ) (hf : ∀ j, Reader r b (f j)) :
      Reader r b (fun X ↦ expectation μ (fun j ↦ f j X))
  | ask {b : ℕ} {J : Type} {p : J → Obs → Bool} (hp : ∀ i, Question e r (p i))
      (a : J → Bool) (L : Finset J) {f g : Obs → ℝ}
      (hf : Reader r b f) (hg : Reader r b g) :
      Reader r (b+1) (fun X ↦ if ∀ i ∈ L, p i X = a i then f X else g X)

theorem norm {f : answer} (hf : Reader e r b f) : Bound e r (3^b) f := by
  induction hf with
  | leaf b a ha =>
    exact fixed e (fun _ _ _ ↦ rfl) (fun _ ↦ ha.trans (one_le_pow₀ (by norm_num)))
  | choose g hg f _ ih => exact choose e hg f ih
  | random μ f _ ih => exact fun X ↦ dual_blend μ (fun i ↦ ih i X)
  | ask hp a L _ _ ih ig =>
    exact mono e (check e ih ig hp a L) (by rw [pow_succ]; linarith)

theorem any {p : J → Obs → Bool} (hp : ∀ i, Question e r (p i)) (L : Finset J)
    {f g : answer} (hf : Reader e r b f) (hg : Reader e r b g) :
    Reader e r (b+1) (fun X ↦ if ∃ i ∈ L, p i X = true then f X else g X) := by
  convert Reader.ask hp (fun _ ↦ false) L hg hf using 1
  funext X
  rw [← ite_not]
  simp

end

/-! ## Security under adaptive simultaneous parity tests -/

section

theorem depth {n : ℕ} (hn : 20000 ≤ n) : (3:ℝ)^(n/104) ≤ 2^(n/65) := by
  apply le_of_pow_le_pow_left₀ (show (17:ℕ) ≠ 0 by decide) (by positivity)
  rw [← pow_mul,← pow_mul,mul_comm _ 17,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (show (3:ℝ)^17 ≤ 2^27 by norm_num) _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def Covered (k : ℕ) (F : ViewObserver k) :=
  ∃ (n u : ℕ) (e : Fin n ⊕ Fin u ≃ Fin (dimension k)) (r b : ℕ) (B : ℝ),
    Fits k n r b 0 ∧ Bound e r B (test k F) ∧ B ≤ 2^b

variable (hl : OuterLWE.Secure FreeSet.index aux)

include hl in
theorem secure (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hc : ∀ᶠ i in atTop, Covered i (F i)) : DigitSlice.Secure noise F := by
  apply CubeBlock.secure hl P F hf
  filter_upwards [hc] with i hi
  obtain ⟨_,_,e,_,_,_,hr,hb,hh⟩ := hi
  exact within e hr hb hh

include hl in
theorem pairs (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Reader (full i) 2 (dimension i / 104) (test i (F i))) :
    DigitSlice.Secure noise F := by
  apply secure hl P F hf
  filter_upwards [h,PairQueries.fraction 2 65 (by decide),eventually_ge_atTop 20000] with i hi hr ht
  refine ⟨_,_,full i,_,_,_,hr,norm _ hi,depth ?_⟩
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  exact ht.trans ((Nat.le_succ i).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide))))

include hl in
theorem family :
    Operational.Reusable noise ∧
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      (∀ᶠ i in atTop, Reader (full i) 2 (dimension i / 104) (test i (F i))) →
        DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,pairs hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ParitySystems
