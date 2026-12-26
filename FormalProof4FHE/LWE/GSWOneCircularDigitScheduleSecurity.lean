import FormalProof4FHE.LWE.GSWOneCircularDigitScheduleBudget

/-! # Security from a total communication bound on accepting paths -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitSchedule
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeSparse (Tree Random)
open DigitSlice (Observers Noises Secure maskAt)
open IntervalBits (out)
open NativeFixedBody (patch)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW
open NativeHints (address address_pair address_public address_body)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open DigitSlice (Flat face Relevant Needed ActiveBudget coefficient residual)
open DigitOwner (AtRow table)
open DigitStream (Machine Run visit finish nextState simulate send sendRight leftState
  columns changeMask localColumn)
open NativeLibrary (Free Sparse first library first_free first_gate gateBound gate_bound)
open DigitProbe (Link Private PrivateCoins Interior)
open Extrapolate (score)
open Sketch (accept)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy)

/-! ## A total communication budget on each accepting computation -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def Bounded (D : ℕ → ℕ) (F : Observers) :=
  ∃ P J : Polynomial ℕ, ∀ᶠ i in atTop, Allowed i (D i) (P.eval i) (J.eval i) (F i)

theorem family (χ : Noises) (D : ℕ → ℕ) (hp : DigitBlock.Priced χ D)
    (hs : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i ≤ dimension i)
    (F : Observers) (h : Bounded D F) : Secure χ F := by
  obtain ⟨P,J,ht⟩ := h
  obtain ⟨δ,hδ,hd⟩ := hp (gates P J)
  have he := scaled pieces (negligible_ofReal_add (negligible_ofReal_add DigitSlice.small hδ) hδ)
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [ht,hs,hd] with i hi hn hu
  rw [Polynomial.eval_one] at hu
  exact ENNReal.ofReal_le_ofReal (randomized i (χ i) P J hn.1 hn.2 (F i) hi hu.2 hu.1)

theorem original (hl : Hard dimension) (F : Observers)
    (h : Bounded (fun i ↦ dimension (atRoot i)) F) : Secure fresh F := by
  refine family fresh _ (fun P ↦ NativeResize.pricing hl (queryPoly P) 1) ?_ F h
  filter_upwards [NativePatch.fits] with i hi
  refine ⟨dimension_ge _,?_⟩
  unfold NativePatch.size at hi
  omega

theorem dimensions {D : ℕ → ℕ} (h : IntervalDepth.Valid D) :
    ∀ᶠ i in atTop, 2 ≤ D i ∧ D i ≤ dimension i := by
  filter_upwards [h.grows.eventually (eventually_ge_atTop 2),h.small 1] with i hi hs
  rw [pow_one] at hs
  refine ⟨hi,?_⟩
  have he : i+1 ≤ (i+1)^5 := Nat.le_self_pow (by norm_num) _
  change D i ≤ 2*(i+1)^5 * 1
  omega

theorem interval (hl : Hard dimension) :
    ∃ D : ℕ → ℕ, IntervalDepth.Valid D ∧
      ∀ F : Observers, Bounded D F → Secure IntervalCover.noise F := by
  obtain ⟨D,h⟩ := IntervalDepth.growing hl
  exact ⟨D,h,family _ D (fun P ↦ h.priced (queryPoly P) 1) (dimensions h)⟩

end

/-! ## A degree-fifteen total budget divided by the squared block size -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k

local notation "Fn" => StoredParity.Circuit.View k → Bool

open Tangent.Clique.Direct.Flip.Original (size size_eq)

def limit := N - 2*k

theorem capacity : limit k + 2*k ≤ N ∧
    (k+1)^15 ≤ Nat.choose N 2 * (limit k + 1) := by
  let u := (k+1)^5
  have hu : (k+1)^2 ≤ u := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : 2*k ≤ u := by nlinarith
  have hp : 1 ≤ u := by nlinarith
  have hn : N = 2*u := by change 2*u*1 = _; rw [Nat.mul_one]
  have hm : u ≤ limit k + 1 := by unfold limit; omega
  have hc : u^2 ≤ Nat.choose N 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have he : u ≤ N-1 := by omega
    calc
      _ = N*u := by rw [hn]; ring
      _ ≤ N*(N-1) := Nat.mul_le_mul_left _ he
  refine ⟨by unfold limit; omega,?_⟩
  exact (show (k+1)^15 = u^2 * u by unfold u; ring).le.trans (Nat.mul_le_mul hc hm)

theorem enough (d t : ℕ) (h : t*d^2 ≤ (k+1)^15) :
    2 * t * d.choose 2 ≤ Nat.choose N 2 * (limit k + 1) := by
  refine le_trans ?_ (h.trans (capacity k).2)
  rw [mul_comm 2 t,mul_assoc,Nat.choose_two_right,sq]
  exact Nat.mul_le_mul_left t ((Nat.mul_div_le _ 2).trans
    (Nat.mul_le_mul_left d (Nat.sub_le d 1)))

def Time (n r t : ℕ) (F : ViewObserver k) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → (Fn)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, Builds S {f i} n ∧ ∃ p : Plan k (f i),
      (∀ x, f i x = true → bill k (price k p) (p.trace x) ≤ t) ∧
      Cheap k (marks k p (limit k)) r) ∧
    ∀ X, accept (F X) = ∑ i, w i * accept (pure (f i X))

theorem allowed {d n r t : ℕ} (ht : t*d^2 ≤ (k+1)^15)
    {F : ViewObserver k} (h : Time k n r t F) : Allowed k d n r F := by
  obtain ⟨I,hI,w,f,hw,hs,hf,he⟩ := h
  refine ⟨I,hI,w,f,hw,hs,?_,he⟩
  intro i
  obtain ⟨hi,p,hb,hp⟩ := hf i
  refine ⟨hi,p,limit k,(capacity k).1,?_,hp⟩
  intro x hx
  exact enough k d _ ((Nat.mul_le_mul_right _ (hb x hx)).trans ht)

theorem near (hl : Hard dimension) (a : ℕ) (ha : 0 < a) (P J : Polynomial ℕ)
    (F : Observers) (h : ∀ᶠ i in atTop, ∃ t,
      t^a * i ≤ ((i+1)^15)^a ∧ Time i (P.eval i) (J.eval i) t (F i)) :
    Secure IntervalCover.noise F := by
  obtain ⟨D,hD,ht⟩ := interval hl
  apply ht
  refine ⟨P,J,?_⟩
  filter_upwards [h,hD.small (2*a)] with i hi hd
  obtain ⟨t,hb,hf⟩ := hi
  refine allowed i ?_ hf
  apply (Nat.pow_le_pow_iff_left ha.ne').mp
  rw [mul_pow,← pow_mul]
  exact (Nat.mul_le_mul_left (t^a) ((Nat.pow_le_pow_left
    (show D i ≤ 2*D i by omega) (2*a)).trans hd)).trans hb

theorem root_bound (hk : 169 ≤ k) :
    dimension (atRoot k)^2 ≤ 12500 * (k+1)^5 := by
  have hs : 13 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have hr : (Nat.sqrt k)^2 ≤ k := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
  have he : (atRoot k + 1)^2 ≤ 5*(k+1) := by
    unfold StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.atRoot
    nlinarith
  change (2*(atRoot k + 1)^5 * 1)^2 ≤ _
  calc
    _ = 4*((atRoot k + 1)^2)^5 := by ring
    _ ≤ 4*(5*(k+1))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ = _ := by ring

theorem fresh_rate (hl : Hard dimension) (P J : Polynomial ℕ) (F : Observers)
    (h : ∀ᶠ i in atTop, ∃ t, t*12500 ≤ (i+1)^10 ∧ Time i (P.eval i) (J.eval i) t (F i)) :
    Secure fresh F := by
  apply original hl
  refine ⟨P,J,?_⟩
  filter_upwards [h,eventually_ge_atTop 169] with i hi hi'
  obtain ⟨t,hb,hf⟩ := hi
  refine allowed i ?_ hf
  calc
    _ ≤ t * (12500 * (i+1)^5) := Nat.mul_le_mul_left _ (root_bound i hi')
    _ = t * 12500 * (i+1)^5 := (mul_assoc _ _ _).symm
    _ ≤ (i+1)^10 * (i+1)^5 := Nat.mul_le_mul_right _ hb
    _ = _ := by rw [← pow_add]

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSchedule
