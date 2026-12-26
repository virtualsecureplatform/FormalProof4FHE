import FormalProof4FHE.LWE.GSWOneCircularNativeFixedBodySecurity

/-! # Counting observable patterns after signed corrections -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLogGap
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeCarry (turn shift model Place)
open NativeHints (response expose)
open NativeRedact (change coarse high height step cost upper)
open NativeFixedBody (Covers volume)
open GSWQuadraticPreimageGSW

/-! ## One representative response vector per visible pattern -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "delta" s:arg => shift k T (turn ι s)

local notation "Catalog" => Correction.Affine.Body k → Finset (Correction.Affine.Body k)

abbrev Pattern (k : ℕ) := Fin (count k) → ℕ

noncomputable def possibilities (g : ℕ) (b : Body) : Finset (Pattern k) :=
  Finset.univ.image (fun s : Ks ↦ high k g (b + delta s))

noncomputable def choose (g : ℕ) (b : Body) (x : Pattern k) : Body := by
  classical
  exact if h : ∃ s : Ks, high k g (b + delta s) = x then b + delta (Classical.choose h) else b

noncomputable def catalog (g : ℕ) : Catalog := fun b ↦
  (possibilities k ι T g b).image (choose k ι T g b)

theorem acts (b : Body) (s : Ks) :
    expose k T (b + delta s) = expose k T b := by
  rw [NativeHints.expose_add,NativeCarry.cancel k T _ (NativeCarry.turn_symm ι s),add_zero]

theorem covers {g : ℕ} (f : ViewObserver k) (hf : NativeRedact.Reads k T g f) :
    Covers k ι T f (catalog k ι T g) := by
  intro s b
  let x := high k g (b + delta s)
  have hx : x ∈ possibilities k ι T g b := Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
  have he : ∃ t : Ks, high k g (b + delta t) = x := ⟨s,rfl⟩
  refine ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
  intro A
  unfold response
  rw [choose,dite_eq_left he]
  have h := Classical.choose_spec he
  have hu := (acts k ι T b s).trans (acts k ι T b (Classical.choose he)).symm
  have hl := (NativeCarry.through_add k T (turn ι s) b).trans
    (NativeCarry.through_add k T (turn ι (Classical.choose he)) b).symm
  rw [hf A _ _ hu hl h.symm]

end

/-! ## The expected number of possible visible words -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q

def options (h m : ℕ) (z x : Q) : Finset ℕ :=
  {coarse h m (x+z),coarse h m (x+ -z),coarse h m x}

omit [NeZero q] in
theorem option_count (h m : ℕ) (z x : Q) :
    ((options h m z x).card:ℝ) ≤ 1 + change h m z x + change h m (-z) x := by
  have add (a : ℕ) (t : Finset ℕ) (ht : coarse h m x ∈ t) :
      ((insert a t).card:ℝ) ≤ t.card + if coarse h m x = a then (0:ℝ) else 1 := by
    by_cases ha : coarse h m x = a
    · subst a
      rw [Finset.insert_eq_of_mem ht,ite_eq_left rfl,add_zero]
    rw [ite_eq_right ha]
    exact_mod_cast Finset.card_insert_le a t
  have h₁ := add (coarse h m (x+ -z)) {coarse h m x} (by simp)
  have h₂ := add (coarse h m (x+z)) {coarse h m (x+ -z),coarse h m x} (by simp)
  rw [Finset.card_singleton,Nat.cast_one] at h₁
  unfold options change
  linarith

theorem mean_options {w j : ℕ} (hq : q = 2^w) (hj : j ≤ w) (g : ℕ) :
    (𝔼 x : Q, ((options (2^j) (2^g) ((2:Q)^j) x).card:ℝ)) ≤ 1+2*(1/2:ℝ)^g := by
  refine (Finset.expect_le_expect (fun x _ ↦ option_count (2^j) (2^g) ((2:Q)^j) x)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  have h := NativeRedact.powers hq hj (g := g) ((2:Q)^j) (.inr (.inl rfl))
  change 1+cost _ _ ((2:Q)^j) + cost _ _ (-((2:Q)^j)) ≤ _
  rw [NativeRedact.opposite]
  linarith

theorem product_mean {m : ℕ} (f : Fin m → Q → ℝ) :
    (𝔼 v : Fin m → Q, ∏ j, f j (v j)) = ∏ j, 𝔼 x, f j x := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum (κ := fun _ ↦ Q) f,Finset.prod_div_distrib]
  simp

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLogGap
