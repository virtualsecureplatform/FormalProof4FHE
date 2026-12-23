import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanCoverage

/-! # Parity patterns determined by quadratic probes and third differences -/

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

variable {n m r t : ℕ}
local notation "B" i:arg => Prediction.Bits i

open Degree (Low)
variable (F : B r → B n)

def difference (i : Fin r) (x : B r) := plus (F x) (F (Degree.flip i x))

def variation (i j l : Fin r) := difference (difference (difference F i) j) l

theorem form_diff (i : Fin r) (u : B n) :
    (fun x ↦ form u (difference F i x)) = Degree.diff (fun x ↦ form u (F x)) i := by
  funext x
  exact form_add u _ _

theorem form_third (i j l : Fin r) (u : B n) (x : B r) :
    form u (variation F i j l x) = third (fun z ↦ form u (F z)) i j l x := by
  unfold variation third
  have h := form_diff (difference (difference F i) j) l u
  rw [form_diff (difference F i) j u,form_diff F i u] at h
  exact congrFun h x

theorem parity_low (u : B n) (d : ℕ) (h : ∀ j, Low d (fun z ↦ F z j)) :
    Low d (fun z ↦ form u (F z)) := by
  induction d generalizing F with
  | zero =>
    intro x y
    dsimp only
    rw [show F x = F y from funext fun j ↦ h j x y]
  | succ d ih =>
    intro i
    rw [← form_diff]
    exact ih _ (fun j ↦ h j i)

def generated {s : ℕ} (A : Fin s → B n) :=
  ∀ i j l x, ∃ c, encode A c = variation F i j l x

theorem form_blank {s : ℕ} (A : Fin s → B n) (hg : generated F A)
    (u : B n) (ha : ∀ i, form u (A i) = false)
    (hp : ∀ z ∈ probes r 2, form u (F z) = false) (x : B r) :
    form u (F x) = false := by
  have h : Low 2 (fun z ↦ form u (F z)) := by
    intro i j
    by_contra hn
    obtain ⟨l,z,hz⟩ := Degree.change _ hn
    change third (fun z ↦ form u (F z)) i j l z = true at hz
    obtain ⟨c,hc⟩ := hg i j l z
    rw [← form_third,← hc,form_encode,show (fun i ↦ form u (A i)) = origin s from funext ha,
      form_zero] at hz
    contradiction
  let G := fun z (_ : Fin 1) ↦ form u (F z)
  exact interpolate 2 G (fun _ ↦ h) (fun y ↦ y 0 = false)
    (fun a b h₁ h₂ ↦ by simp [plus,h₁,h₂]) hp x

theorem determined {s : ℕ} (A : Fin s → B n) (hg : generated F A)
    (u v : B n) (ha : ∀ i, form u (A i) = form v (A i))
    (hp : ∀ z ∈ probes r 2, form u (F z) = form v (F z)) :
    (fun z ↦ form u (F z)) = fun z ↦ form v (F z) := by
  have h (a : B n) : form (plus u v) a = false ↔ form u a = form v a := by
    rw [show form (plus u v) a = (form u a ^^ form v a) from dot_add _ _ _ _]
    simp
  exact funext fun x ↦ (h _).mp (form_blank F A hg _ (fun i ↦ (h _).mpr (ha i))
    (fun z hz ↦ (h _).mpr (hp z hz)) x)

theorem pattern_bound {s : ℕ} (A : Fin s → B n) (hg : generated F A) (y : B n) :
    (patterns F y).card ≤ 2^(s + (probes r 2).card) := by
  have he (q : ↥(patterns F y)) : ∃ u : B n, (fun z ↦ form u (F z)) = q.val := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp q.property
    exact ⟨u,hu⟩
  choose u hu using he
  let tag := fun q : ↥(patterns F y) ↦ ((fun i ↦ form (u q) (A i)),
    (fun z : ↥(probes r 2) ↦ form (u q) (F z.val)))
  have hi : Function.Injective tag := by
    intro a b hab
    apply Subtype.ext
    rw [← hu a,← hu b]
    exact determined F A hg _ _ (fun i ↦ congrFun (congrArg Prod.fst hab) i)
      (fun z hz ↦ congrFun (congrArg Prod.snd hab) ⟨z,hz⟩)
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_bool,Fintype.card_fin,← pow_add] at hc
  exact hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
