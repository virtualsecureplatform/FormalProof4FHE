import FormalProof4FHE.LWE.GSWOneCircularNativeLogGroupsPrice

/-! # The distance between secrets with a shared parity label -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDense
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeShort (dist ratio price)
open NativeXor (Layout Label roots record code pad actual code_at code_outside anchor parity second)
open NativeBalance (sign sign_xor sign_sq walk part total)

/-! ## Decomposing a uniform secret into independent labels and seeds -/

section

variable {n b d : ℕ}
local notation "Point" => Option (Fin d)
local notation "Seeds" => Fin b → Bits d
variable (ι : Layout n b d)

def seed (s : Bits n) : Seeds := fun i j ↦ s (ι (i,some j,none))

noncomputable def extract (s : Bits n) := (record ι s, seed ι s)

theorem seed_code {s t : Bits n} (h : seed ι s = seed ι t) : code ι s = code ι t := by
  have ha (i : Fin b) (x : Point) : anchor ι i x s = anchor ι i x t := by
    cases x with
    | none => rfl
    | some j => exact congrFun (congrFun h i) j
  unfold NativeXor.code parity
  simp_rw [ha]

theorem unique : Function.Injective (extract ι) := by
  intro s t he
  obtain ⟨hl,hs⟩ := Prod.mk.inj he
  funext j
  rw [← actual ι _ s rfl j,← actual ι _ t rfl j,hl,seed_code ι hs]

theorem sizes : Fintype.card (Bits n) = Fintype.card (Label ι × (Seeds)) := by
  have h : b*d ≤ n := by
    simpa only [NativeXor.roots_card,Fintype.card_fin] using (roots ι).card_le_univ
  rw [Fintype.card_prod,NativeXor.card]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    ← pow_mul,mul_comm d b,← pow_add,Nat.sub_add_cancel h]

noncomputable def encode : Label ι × (Seeds) ≃ Bits n :=
  (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨unique ι,sizes ι⟩)).symm

theorem inverse (l : Label ι) (u : Seeds) : extract ι (encode ι (l,u)) = (l,u) :=
  (encode ι).symm_apply_apply _

theorem label_eq (l : Label ι) (u : Seeds) : record ι (encode ι (l,u)) = l :=
  congrArg Prod.fst (inverse ι l u)

theorem seed_eq (l : Label ι) (u : Seeds) : seed ι (encode ι (l,u)) = u :=
  congrArg Prod.snd (inverse ι l u)

end

/-! ## The bits that change with a fixed label -/

section

variable {n b d : ℕ}
local notation "Point" => Option (Fin d)
local notation "Slot" => Fin b × Option (Fin d) × Option (Fin d)
local notation "Seeds" => Fin b → Bits d
variable (ι : Layout n b d)

def get (v : Bits d) (x : Point) := x.elim false v

def entry (v : Bits d) (x y : Point) := get v x ^^ get v (second x y)

def cell (u : Seeds) (p : Slot) := entry (u p.1) p.2.1 p.2.2

def mix (v : Seeds) : (Seeds) ≃ (Seeds) where
  toFun u i j := u i j ^^ v i j
  invFun u i j := u i j ^^ v i j
  left_inv u := by funext i j; simp
  right_inv u := by funext i j; simp

theorem get_mix (u v : Seeds) (i : Fin b) (x : Point) :
    get (mix v u i) x = (get (u i) x ^^ get (v i) x) := by
  cases x <;> rfl

theorem xor_four (a b c e : Bool) :
    (a ^^ b ^^ (c ^^ e)) = (a ^^ c ^^ (b ^^ e)) := by
  cases a <;> cases b <;> cases c <;> cases e <;> rfl

theorem cell_mix (u v : Seeds) (p : Slot) :
    cell (mix v u) p = (cell u p ^^ cell v p) := by
  unfold cell entry
  rw [get_mix,get_mix,xor_four]

theorem at_slot (l : Label ι) (u : Seeds) (p : Slot) :
    encode ι (l,u) (ι p) = (cell u p ^^ pad ι l (ι p)) := by
  have ha (i : Fin b) (x : Point) : anchor ι i x (encode ι (l,u)) = get (u i) x := by
    cases x with
    | none => rfl
    | some j => exact congrFun (congrFun (seed_eq ι l u) i) j
  rw [← actual ι l _ (label_eq ι l u) (ι p),code_at,parity,ha,ha]
  rfl

theorem away (l : Label ι) (u : Seeds) (j : Fin n) (hj : j ∉ Set.range ι) :
    encode ι (l,u) j = pad ι l j := by
  rw [← actual ι l _ (label_eq ι l u) j,code_outside _ _ _ hj,Bool.false_xor]

theorem differ (l : Label ι) (u v : Seeds) (p : Slot) :
    encode ι (l,u) (ι p) ≠ encode ι (l,v) (ι p) ↔ cell (mix v u) p = true := by
  rw [at_slot,at_slot,cell_mix]
  cases cell u p <;> cases cell v p <;> cases pad ι l (ι p) <;> decide

end

/-! ## Distances in a class of secrets with one label -/

section

variable {n b d : ℕ}
local notation "Slot" => Fin b × Option (Fin d) × Option (Fin d)
local notation "Seeds" => Fin b → Bits d
variable (ι : Layout n b d)

def changes (u : Seeds) := Finset.univ.filter (fun p : Slot ↦ cell u p = true)

def radius (u : Seeds) := (changes u).card

theorem changed (l : Label ι) (u v : Seeds) :
    NativeShort.dif (encode ι (l,u)) (encode ι (l,v)) = (changes (mix v u)).image ι := by
  ext j
  by_cases h : j ∈ Set.range ι
  · obtain ⟨p,rfl⟩ := h
    simp [NativeShort.dif,changes,differ,ι.injective.eq_iff]
  · simp [NativeShort.dif,away ι l u j h,away ι l v j h]
    exact fun i x y _ hp ↦ h ⟨(i,x,y),hp⟩

theorem distance (l : Label ι) (u v : Seeds) :
    dist (encode ι (l,u)) (encode ι (l,v)) = radius (mix v u) := by
  rw [NativeShort.dist,changed,Finset.card_image_of_injective _ ι.injective,radius]

theorem mean (l : Label ι) (D : ℕ) :
    price (fun u : Seeds ↦ encode ι (l,u)) D = 𝔼 u : Seeds, ratio n (radius u)^D := by
  rw [price]
  conv_rhs => rw [← Finset.expect_const (ι := (Seeds)) Finset.univ_nonempty
    (𝔼 u : Seeds, ratio n (radius u)^D)]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun v _ ↦
    Fintype.expect_equiv (mix v) _ _ (fun u ↦ by rw [distance])

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDense
