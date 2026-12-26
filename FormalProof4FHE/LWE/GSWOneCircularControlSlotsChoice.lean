import FormalProof4FHE.LWE.GSWOneCircularControlRequestsSecurity
import FormalProof4FHE.LWE.GSWOneCircularSecretCubeSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeOracleControl

/-! # Selecting disjoint pairs and their independent switches -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ControlSlots
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run permute)
open SecretCube (Ready rotated move move_at move_out)
open NativeParity (accept)
open WordSwap (unequal)
open Tangent.Clique.Direct

/-! ## Canonical selection of unequal pairs -/

section

variable {n l u : ℕ}
local notation "K" => Bits n
local notation "Pool" => Fin l × Bool ↪ Fin n
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u
local notation "Patch" => Fin u × Fin 1 × Bool ↪ Fin n

def board (L : Pool) (a : Which) : Patch where
  toFun t := L (a t.1,t.2.2)
  inj' := by
    rintro ⟨i,j,b⟩ ⟨i',j',b'⟩ h
    have he := Prod.mk.inj (L.injective h)
    exact Prod.ext (a.injective he.1) (Prod.ext (Subsingleton.elim _ _) he.2)

theorem board_apply (L : Pool) (a : Which) (i : Fin u) (j : Fin 1) (b : Bool) :
    board L a (i,j,b) = L (a i,b) := rfl

theorem outside (L : Pool) (a : Which) (i : Fin l) (hi : i ∉ Set.range a) (b : Bool) :
    L (i,b) ∉ Set.range (board L a) := by
  rintro ⟨⟨j,d,c⟩,he⟩
  exact hi ⟨j,(Prod.mk.inj (L.injective he)).1⟩

theorem same (L : Pool) (a : Which) (x : Tickets) (s : K) :
    unequal L (rotated (board L a) s x) = unequal L s := by
  funext i
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j,rfl⟩ := hi
    change (s (move (board L a) x (board L a (j,0,false))) ^^
      s (move (board L a) x (board L a (j,0,true)))) = _
    rw [move_at,move_at]
    cases x j <;> simp [unequal,board_apply,Bool.xor_comm]
  simp only [unequal,rotated,Function.comp_apply,move_out _ _ _ (outside L a i hi _)]

noncomputable def pick (v : Bits l) (h : u ≤ (NativeWord.ones v).card) : Which :=
  Classical.choose (NativeWord.select v h)

theorem ready (L : Pool) (s : K) (h : u ≤ (NativeWord.ones (unequal L s)).card) :
    Ready (board L (pick (unequal L s) h)) s := by
  intro i hi
  have hx := Classical.choose_spec (NativeWord.select (unequal L s) h) i
  have hf : true = false := hx.symm.trans (congrFun hi 0)
  contradiction

noncomputable def turn (L : Pool) (x : Tickets) (s : K) : K :=
  if h : u ≤ (NativeWord.ones (unequal L s)).card then
    rotated (board L (pick (unequal L s) h)) s x
  else s

theorem twice (L : Pool) (x : Tickets) : Function.Involutive (turn L x) := by
  intro s
  by_cases h : u ≤ (NativeWord.ones (unequal L s)).card
  · simp only [turn,same,dite_eq_left h]
    funext j
    exact congrArg s (SecretCube.involutive _ _ j)
  simp only [turn,dite_eq_right h]

theorem randomize (u : ℕ) (L : Pool) (F : K → ℝ) :
    (𝔼 s, F s) = 𝔼 s, 𝔼 x : Bits u, F (turn L x s) := by
  rw [Finset.expect_comm]
  symm
  apply NativeWord.same_mean
  intro x
  exact Fintype.expect_equiv ((twice L x).toPerm _) _ F fun s ↦ rfl

end

/-! ## Coordinated exchanges indexed by the targets of the gadget slots -/

section

variable {n l u : ℕ}
local notation "Pool" => Fin l × Bool ↪ Fin n
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u

noncomputable def exchange (L : Pool) (x : Bits l) : Equiv.Perm (Fin n) :=
  move (board L (Function.Embedding.refl _)) x

theorem exchange_at (L : Pool) (x : Bits l) (i : Fin l) (b : Bool) :
    exchange L x (L (i,b)) = L (i,b ^^ x i) :=
  move_at (board L (Function.Embedding.refl _)) x i 0 b

theorem exchange_out (L : Pool) (x : Bits l) (j : Fin n) (hj : j ∉ Set.range L) :
    exchange L x j = j := by
  apply move_out
  rintro ⟨⟨i,d,b⟩,h⟩
  exact hj ⟨(i,b),h⟩

theorem exchange_twice (L : Pool) (x : Bits l) : Function.Involutive (exchange L x) :=
  SecretCube.involutive _ _

noncomputable def embed (a : Which) (x : Tickets) : Bits l :=
  Function.extend a x (fun _ ↦ false)

theorem exchange_embed (L : Pool) (a : Which) (x : Tickets) :
    exchange L (embed a x) = move (board L a) x := by
  apply Equiv.ext
  intro j
  by_cases hj : j ∈ Set.range L
  · obtain ⟨⟨i,b⟩,rfl⟩ := hj
    rw [exchange_at]
    by_cases hi : i ∈ Set.range a
    · obtain ⟨t,rfl⟩ := hi
      rw [embed,a.injective.extend_apply]
      exact (move_at (board L a) x t 0 b).symm
    rw [move_out _ _ _ (outside L a i hi b)]
    simp [embed,Function.extend_apply' _ _ _ hi]
  rw [exchange_out L _ j hj,move_out]
  rintro ⟨⟨i,d,b⟩,h⟩
  exact hj ⟨(a i,b),h⟩

/-- Exchange an owner's two slots only at targets belonging to
a different pair in the designated list. -/
noncomputable def flags (L : Pool) (x : Bits l) (v : Fin (n+1)) : Bits l :=
  fun i ↦ if ∃ j b, v = (L (j,b)).succ ∧ i ≠ j then x i else false

theorem flags_at (L : Pool) (x : Bits l) (j : Fin l) (b : Bool) (i : Fin l) :
    flags L x (L (j,b)).succ i = if i = j then false else x i := by
  have he : (∃ t c, (L (j,b)).succ = (L (t,c)).succ ∧ i ≠ t) ↔ i ≠ j := by
    constructor
    · rintro ⟨t,c,hv,ht⟩
      exact fun hi ↦ ht (hi.trans (Prod.mk.inj (L.injective (Fin.succ_inj.mp hv))).1)
    exact fun h ↦ ⟨j,b,rfl,h⟩
  simp only [flags,he,ite_not]

theorem flags_out (L : Pool) (x : Bits l) (v : Fin (n+1))
    (hv : ∀ a, v ≠ (L a).succ) : flags L x v = fun _ ↦ false := by
  funext i
  simp [flags,hv]

theorem exchange_none (L : Pool) (j : Fin n) :
    exchange L (fun _ ↦ false) j = j := SecretCube.move_zero _ _

/-- At the slot indexed by a selected target, the source depends
only on the target's switch after composing the two permutations. -/
theorem localized (L : Pool) (x y : Bits l) (j : Fin l) (b : Bool)
    (h : x j = y j) (t : Fin n) :
    exchange L x (exchange L (flags L x (L (j,b)).succ) t) =
      exchange L y (exchange L (flags L y (L (j,b)).succ) t) := by
  by_cases ht : t ∈ Set.range L
  · obtain ⟨⟨i,c⟩,rfl⟩ := ht
    rw [exchange_at,exchange_at,exchange_at,exchange_at,flags_at,flags_at]
    by_cases hi : i = j
    · simp [hi,h]
    simp [hi]
  rw [exchange_out _ _ _ ht,exchange_out _ _ _ ht,
    exchange_out _ _ _ ht,exchange_out _ _ _ ht]

end

/-! ## Linearization of functions of one hidden switch per column -/

section

variable {n l u : ℕ}
local notation "Pool" => Fin l × Bool ↪ Fin n
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u

variable {α β : Type} {m q : ℕ}

def Single (f : Tickets → α) : Prop :=
  (∀ x y, f x = f y) ∨ ∃ i : Fin u, ∀ x y, x i = y i → f x = f y

theorem Single.map {f : Tickets → α} (h : Single f) (g : α → β) :
    Single (fun x ↦ g (f x)) := by
  rcases h with h | ⟨i,hi⟩
  · exact Or.inl fun x y ↦ congrArg g (h x y)
  exact Or.inr ⟨i,fun x y h ↦ congrArg g (hi x y h)⟩

theorem Single.embed_at {f : Bits l → α} (h : Single f) (a : Which) :
    Single (fun x ↦ f (embed a x)) := by
  rcases h with h | ⟨i,hi⟩
  · exact Or.inl fun x y ↦ h _ _
  by_cases ht : i ∈ Set.range a
  · obtain ⟨j,rfl⟩ := ht
    exact Or.inr ⟨j,fun x y h ↦ hi _ _ (by simp [embed,a.injective.extend_apply,h])⟩
  exact Or.inl fun x y ↦ hi _ _ (by simp [embed,Function.extend_apply' _ _ _ ht])

theorem oneBit (L : Pool) (j : Fin n) : Single (fun x ↦ exchange L x j) := by
  by_cases hj : j ∈ Set.range L
  · obtain ⟨⟨i,b⟩,rfl⟩ := hj
    exact Or.inr ⟨i,fun x y h ↦ by simp only [exchange_at,h]⟩
  exact Or.inl fun x y ↦ by simp only [exchange_out _ _ _ hj]

local notation "Y" => Fin m → ZMod q

def slopes (f : Tickets → Y) : Matrix (Fin u) (Fin m) (ZMod q) :=
  fun i j ↦ f (fun b ↦ decide (b = i)) j - f (fun _ ↦ false) j

theorem affine (f : Tickets → Y) (h : ∀ j, Single (fun x ↦ f x j)) (x : Tickets) :
    f x = f (fun _ ↦ false) + binaryEmbed x ᵥ* slopes f := by
  funext j
  rw [Pi.add_apply,vecMul,dotProduct]
  rcases h j with hh | ⟨i,hi⟩
  · have he (i) : slopes f i j = 0 := sub_eq_zero.mpr (hh _ _)
    simp [he,hh x (fun _ ↦ false)]
  change ∀ x y : Tickets, x i = y i → f x j = f y j at hi
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · unfold slopes
    cases hx : x i
    · rw [hi x (fun _ ↦ false) hx]
      simp [binaryEmbed,hx]
    rw [hi x (fun b ↦ decide (b = i)) (by simp [hx])]
    simp [binaryEmbed,hx]
  intro t _ ht
  have he : slopes f t j = 0 := sub_eq_zero.mpr (hi _ _ (by simp [Ne.symm ht]))
  rw [he,mul_zero]

end

end FormalProof4FHE.LWE.GSWOneCircular.ControlSlots
