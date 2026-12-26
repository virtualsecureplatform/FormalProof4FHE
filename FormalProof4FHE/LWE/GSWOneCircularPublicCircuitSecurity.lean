import FormalProof4FHE.LWE.GSWOneCircularPublicCircuitInputs

/-! # Full fresh GSW security with preprocessing -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PublicCircuit

open GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Switch.Slice.Partial.Graph.Gates.Unread (Entries uses)
open DigitSlice (Observers Noises Secure)

/-! ## Finite bounds for the key and its homogeneous reference -/

section

open NativeBlock (Price shortfall)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (loss negligible_loss)
open Extrapolate (score)

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k

variable (χ : ProbComp (ZMod (modulus k)))

theorem finite (P T : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d ((queryPoly (workPoly P T)).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture (signals k (T.eval k)) f (P.eval k))
    (hb : NativeSize.Limit k d (P.eval k)) :
    advantage g N pub χ f ≤ loss k + δ + δ := by
  let _ : Fintype view := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨u,hu,ha⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hf
    (GSWOneCircular.real g N pub χ) (GSWOneCircular.zero g N pub χ)
  have hm : Mixture S (fun X ↦ pure (u X)) ((workPoly P T).eval k) := by
    rw [work_eval]
    exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ u,fun _ ↦ zero_le_one,
      by simp,fun _ ↦ cost k hu,fun X ↦ by simp⟩
  exact ha.trans (IntervalDepth.reads_bound k χ _ hp hδ u hm (reads k hu hb))

theorem homogeneous (P : Polynomial ℕ) {d : ℕ} {δ : ℝ} (hd : d ≤ N)
    (hp : Price k χ d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) :
    LearningWithErrors.realAdvantage (binary N (count k) χ)
      (liftObserver g N pub f) ≤ δ := by
  rw [← zero_advantage g N pub χ f]
  change |score (GSWOneCircular.zero g N pub χ) f - score (ideal g N pub) f| ≤ _
  rw [IntervalDepth.zero_law]
  have h := IntervalDepth.translated k χ P hp hδ f hf (fun _ ↦ Finset.univ)
    (fun _ _ _ ↦ rfl) 0 (fun _ _ _ ↦ rfl)
  have hz : shortfall k d Finset.univ = 0 := ite_eq_right (not_lt.mpr (by simpa using hd))
  simpa only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] using h

theorem fits {b d : ℕ} (h : NativeSize.Limit k d b) : d ≤ N := by
  obtain ⟨A,ha,_⟩ := NativeSize.block k h ∅ (by simp)
  exact ha.trans (by simpa using Finset.card_le_univ A)

end

/-! ## Asymptotic security with local preprocessing -/

section

open NativeBlock (Price shortfall)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (loss negligible_loss)
open Extrapolate (score)

/-- Only the polynomial governing the final circuit will be degree bounded. -/
def Size (P T : Polynomial ℕ) (f : Observers) :=
  ∀ k, Mixture (signals k (T.eval k)) (f k) (P.eval k)

def Reference (χ : Noises) (f : Observers) :=
  negligible (fun k ↦ ENNReal.ofReal
    (LearningWithErrors.realAdvantage (binary (dimension k) (count k) (χ k))
      (liftObserver (native k) (dimension k) (publicSamples k) (f k))))

def Through (χ : Noises) (e : ℕ) :=
  ∀ (P T : Polynomial ℕ) (f : Observers), P.natDegree ≤ e → Size P T f →
    Secure χ f ∧ Reference χ f

def Pricing (χ : Noises) (D : ℕ → ℕ) :=
  ∀ P J : Polynomial ℕ, ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, 0 ≤ ε i ∧ Price i (χ i) (D i) (P.eval i) (J.eval i) (ε i)

theorem small {P T : Polynomial ℕ} {f : Observers} (hf : Size P T f) :
    Small f (workPoly P T) := by
  intro k
  rw [work_eval]
  exact compile k (hf k)

theorem regular {χ : Noises} {D : ℕ → ℕ} (hc : Pricing χ D)
    (hd : ∀ᶠ k in atTop, D k ≤ dimension k)
    (P : Polynomial ℕ) (f : Observers) (hf : Small f P) : Reference χ f := by
  obtain ⟨ε,he,hp⟩ := hc (queryPoly P) 1
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hd,hp] with i hi hu
  rw [Polynomial.eval_one] at hu
  exact ENNReal.ofReal_le_ofReal (homogeneous i _ P hi hu.2 hu.1 _ (hf i))

theorem secure {χ : Noises} {D : ℕ → ℕ} (hc : Pricing χ D)
    (P T : Polynomial ℕ) (f : Observers) (hf : Size P T f)
    (h : ∀ᶠ i in atTop, NativeSize.Limit i (D i) (P.eval i)) :
    Secure χ f ∧ Reference χ f := by
  refine ⟨?_,regular hc (h.mono fun i hi ↦ fits i hi) _ f (small hf)⟩
  obtain ⟨ε,he,hp⟩ := hc (queryPoly (workPoly P T)) 1
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add negligible_loss he) he)
  filter_upwards [h,hp] with i hi hu
  rw [Polynomial.eval_one] at hu
  exact ENNReal.ofReal_le_ofReal (finite i _ P T hu.2 hu.1 _ (hf i) hi)

end

/-! ## Full-key bounds with arbitrary polynomial local computation -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

theorem native_family (hl : Hard dimension) : Through fresh 12 := by
  intro P T f hp hf
  apply secure (D := fun i ↦ dimension (atRoot i)) (NativeScale.pricing dimension
    (fun _ ↦ le_rfl) hl) P T f hf
  let c := P.eval 1
  filter_upwards [eventually_ge_atTop 9,eventually_ge_atTop ((486*(c+1))*(486*(c+1)))]
    with i hi hi'
  have hs : c < Nat.sqrt i / 486 := (Nat.le_div_iff_mul_le (by decide : 0 < 486)).mpr
    ((Nat.mul_comm _ _).le.trans (Nat.le_sqrt.mpr hi'))
  exact NativeInterior.enough i hi ((Operational.growth_bound P hp i).trans_lt
    (Nat.mul_lt_mul_of_pos_right hs (by positivity)))

theorem cubic_family (hl : Hard cubic) : Through fresh 13 := by
  intro P T f hp hf
  apply secure (D := fun i ↦ cubic (atRoot i)) (NativeScale.pricing cubic
    Tangent.Clique.Direct.Reorder.Block.fits hl) P T f hf
  let c := P.eval 1
  filter_upwards [eventually_ge_atTop 9,eventually_ge_atTop ((27*(c+1))*(27*(c+1)))]
    with i hi hi'
  have hs : c < Nat.sqrt i / 27 := (Nat.le_div_iff_mul_le (by decide : 0 < 27)).mpr
    ((Nat.mul_comm _ _).le.trans (Nat.le_sqrt.mpr hi'))
  exact NativeSize.enough i hi ((Operational.growth_bound P hp i).trans_lt
    (Nat.mul_lt_mul_of_pos_right hs (by positivity)))

theorem interval_family (hl : Hard dimension) : Through IntervalCover.noise 14 := by
  obtain ⟨D,hD⟩ := IntervalDepth.growing hl
  intro P T f hp hf
  apply secure (D := D) hD.priced P T f hf
  let c := P.eval 1
  filter_upwards [hD.small 2,hD.grows.eventually (eventually_ge_atTop (c+1))]
    with i hs hd
  change c+1 ≤ D i at hd
  have ha : c*(2*D i) < i+1 := by nlinarith
  have hu : D i ≤ (i+1)^5 := by
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    nlinarith
  apply IntervalDepth.enough i (by omega) hu
  calc
    _ ≤ (c*(i+1)^14)*(2*D i) := Nat.mul_le_mul_right _ (Operational.growth_bound P hp i)
    _ = (i+1)^14*(c*(2*D i)) := by ring
    _ < (i+1)^14*(i+1) := Nat.mul_lt_mul_of_pos_left ha (by positivity)
    _ = _ := (pow_succ _ _).symm

end

/-! ## Relation to the unrestricted stored-key game -/

section

/-- Substitution preserves the final gate count when each incoming
wire is already among the allowed signals. -/
theorem substitute {X Y : Type} {b : ℕ} {A : Signals X} {B : Signals Y}
    (u : X → Y) {f : Y → ProbComp Bool}
    (h : Mixture B f b) (hu : pull u B ⊆ A) :
    Mixture A (fun x ↦ f (u x)) b := by
  obtain ⟨I,hi,p,v,hp,ht,hv,he⟩ := h
  refine ⟨I,hi,p,fun i ↦ v i ∘ u,hp,ht,?_,fun _ ↦ he _⟩
  intro i
  have hc := (hv i).subst u
  rw [show pull u {v i} = {v i ∘ u} from Set.image_singleton] at hc
  simpa only [zero_add] using (Builds.wires hu).series hc

theorem from_small {P : Polynomial ℕ} {f : Observers} (hf : Small f P) : Size P 0 f := by
  intro k
  apply substitute id (hf k)
  rintro _ ⟨v,hv,rfl⟩
  exact originals k _ hv

theorem full_iff (hl : Hard dimension) : (∀ d, Through fresh d) ↔ Circular := by
  constructor
  · exact fun h P f hf ↦ (h P.natDegree P 0 f le_rfl (from_small hf)).1
  intro h _ P T f _ hf
  have hs := small hf
  refine ⟨h _ _ hs,?_⟩
  have hz := NativeFlip.zero_to_ideal hl _ _ hs
  unfold Reference
  simp_rw [← zero_advantage (native _) _ _ _ _]
  exact hz

end

end FormalProof4FHE.LWE.GSWOneCircular.PublicCircuit
