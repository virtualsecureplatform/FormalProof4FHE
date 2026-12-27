import FormalProof4FHE.LWE.GSWOneCircularGoodChangesPenalty

/-! # Fractional certificates on a subset of inputs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.GameCertificates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open GoodChanges (Controlled Covers)
open PairMass (rounds)
open IntervalBits (band)
open BlockChance (Room)

open PairCertificates (Fractional Admits event tail)
open RareShift (step)
open PairCertificates (marginal distance price)

section

variable {X I V : Type} [Fintype I] (E : X → X → Prop) (detail : X → I → V)

def On (P : X → Prop) (r : ℕ) (f : X → ℝ) :=
  Fractional (fun x y : Subtype P ↦ E x y) (fun x ↦ detail x) r (fun x ↦ f x)

def ReadsOn (P : X → Prop) (r : ℕ) (f : X → ℝ) :=
  ∀ x, P x → ∃ V : Finset I, V.card ≤ r ∧
    ∀ y, P y → E x y → (∀ i ∈ V, detail y i = detail x i) → f y = f x

theorem fractional {r : ℕ} {P : X → Prop} {f : X → ℝ} (h : ReadsOn E detail P r f) :
    On E detail P r f := by
  apply PairCertificates.fractional
  intro x
  obtain ⟨V,hv,he⟩ := h x x.property
  exact ⟨V,hv,fun y ↦ he y y.property⟩

variable {J : Type} [Fintype J] [AddCommGroup X] (S : I → Set J) (d : J → X)

theorem local_on (hd : Admits E detail S d) {q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ i, RareShift.chance (S i) ≤ q) {r : ℕ} {P : X → Prop} {f : X → ℝ}
    (hf : On E detail P r f) :
    GoodChanges.Local d P (r*q) f := by
  intro x hx
  obtain ⟨w,hw,hr,hf⟩ := hf ⟨x,hx⟩
  let p (y : X) : ℝ := if E x y then distance detail w x y else 1
  have hp := PairCertificates.price_nonneg S hw
  refine ⟨price S w,p,?_,⟨hp,?_,?_⟩,PairCertificates.mean S hq hs hw hr⟩
  · simp [p,hd.1,distance]
  · intro y j
    simp only [p,hd.2.1]
    split
    · exact PairCertificates.increase E detail S d hd hw x y j
    exact le_add_of_nonneg_right (hp j)
  intro y hy hn
  unfold p
  split
  · next he => exact hf ⟨y,hy⟩ he (sub_ne_zero.mp hn)
  exact le_rfl

end

section

variable {n : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)
variable (H : Finset (Fin n)) (J : Type) [Fintype J] [Nonempty J]

variable {X V : Type} [AddCommGroup X] (E : X → X → Prop)
  (detail : X → (Fin n × Fin n) → V) (d : Equiv.Perm (Fin n) × J → X)

theorem contract (hd : Admits E detail (event H J) d) {r : ℕ} (k : ℕ) (hn : 2 ≤ n)
    (hr : Room n H.card r (band k)) {P : X → Prop} {f g : X → ℝ}
    (hf : On E detail P r f) (hg : Covers P g) (hb : ∀ y, |f y| ≤ 1) :
    Controlled d (rounds k) (tail k) f g := by
  have h : 0 ≤ marginal n H.card := by unfold marginal; positivity
  have hu := local_on E detail _ d hd h (PairCertificates.price_le H J hn) hf
  exact GoodChanges.restricted d hu (by positivity) hg hb (pow_le_pow_left₀
    (by positivity) (PairCertificates.ratio k hn hr) _)

end

end FormalProof4FHE.LWE.GSWOneCircular.GameCertificates
