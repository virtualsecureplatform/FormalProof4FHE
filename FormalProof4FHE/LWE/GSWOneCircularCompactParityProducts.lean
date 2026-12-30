import FormalProof4FHE.LWE.GSWOneCircularCompactParityCode

/-! # Affine product corrections with zeroes on short supports -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CompactParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds

open NativeXor (Fits val)
open ParityGrid (parity get)
open GridMoments (indices realize)
open Tangent.Clique.Direct.Reorder.Block.Fixed

/-! ## Representing twice each pair product on the compressed table -/

section
variable {n d r : ℕ}
local notation "Axis" => Option (Fin d)
local notation "Key" => Bits n
variable (ι : Slots d r ↪ Fin n)

variable (l : Bits n) {R : Type} [CommRing R]

theorem code_eq (s : Key) (h : belongs ι l s) (i : Fin n) :
    code ι (seed ι l s) i = (s i ^^ l i) := by
  have hh := congrFun (decode ι l s h) i
  change (code ι (seed ι l s) i ^^ l i) = s i at hh
  rw [← hh]
  simp

theorem fits_short (w : List Axis) (hw : w.length ≤ r) :
    Fits (belongs ι l) (fun s ↦ (val (parity w (get (seed ι l s))) : R)) := by
  obtain ⟨p,hp⟩ := short ι w hw
  refine ((NativeXor.bit (R := R) p).flip (l p)).congr ?_
  intro s hs
  rw [← code_eq ι l s hs,hp]

theorem fits_xor (hz : (2:R)^r = 0) (i j : Fin n) :
    Fits (belongs ι l) (fun s ↦ (val (s i ^^ s j) : R)) := by
  have h := ParityGrid.complete (belongs ι l) (fun s ↦ get (seed ι l s)) r hz (fits_short ι l)
    (word ι i ++ word ι j)
  refine (h.flip (l i ^^ l j)).congr ?_
  intro s hs
  simp only [ParityGrid.append,← entry,code_eq ι l s hs]
  cases s i <;> cases s j <;> cases l i <;> cases l j <;> rfl

/-- The double product fits an affine form even for distinct coordinates. -/
theorem product (hz : (2:R)^r = 0) (i j : Fin n) :
    Fits (belongs ι l) (fun s ↦ 2 * ((val (s i) : R) * val (s j))) := by
  refine (((NativeXor.bit i).add (NativeXor.bit j)).sub (fits_xor ι l hz i j)).congr ?_
  intro s _
  rw [ParityGrid.xor]
  ring

theorem correction (i j : Fin n) :
    ∃ e : Key → ℤ, Fits (belongs ι l)
      (fun s ↦ 2 * ((val (s i) : ℤ) * val (s j)) - 2^r * e s) := by
  apply ParityGrid.lift_integer
  simp only [Int.cast_mul,Int.cast_ofNat,ParityGrid.cast_bit]
  exact product ι l (by exact_mod_cast ZMod.natCast_self (2^r)) i j

/-- One symmetric integer lift works simultaneously for all ordered pairs. -/
theorem symmetric {a : ℕ} (ι : Slots d (a+2) ↪ Fin n) (l : Key) :
    ∃ E : Key → Fin n → Fin n → R, (∀ s i j, E s i j = E s j i) ∧
      ∀ i j, Fits (belongs ι l)
        (fun s ↦ 2 * (val (s i) * val (s j) - 2 * (2^a * E s i j))) := by
  choose e he using correction ι l
  refine ⟨fun s i j ↦ (e (min i j) (max i j) s : R),?_,?_⟩
  · intro s i j
    simp only [min_comm i j,max_comm i j]
  intro i j
  refine (ParityGrid.fits_cast (R := R) _ _ (he (min i j) (max i j))).congr ?_
  intro s _
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,ParityGrid.cast_bit]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    ring
  · rw [min_eq_right h,max_eq_left h]
    ring

end

/-! ## Zero correction for a pair whose XOR has a stored coordinate -/

section
variable {n d r : ℕ}
local notation "Seed" => Bits d
local notation "Key" => Bits n
local notation "Pos" => Fin n
local notation "Sets" => Slots d r
variable (ι : Slots d r ↪ Fin n)

variable (l : Bits n) {R : Type} [CommRing R]

def Covered (i j : Pos) :=
  (indices (word ι i ++ word ι j)).card ≤ r ∨
    (indices (word ι j ++ word ι i)).card ≤ r

theorem swap (i j : Pos) : Covered ι i j ↔ Covered ι j i := or_comm

theorem width (i : Pos) : (word ι i).length ≤ r := by
  unfold word
  split
  next hi =>
    rw [list,(realize _).choose_spec.1]
    exact hi.choose.property
  simp

theorem small {i j : Pos} (h : (word ι i).length + (word ι j).length ≤ r) : Covered ι i j :=
  Or.inl ((GridMoments.size _).trans (by rw [List.length_append]; exact h))

theorem endpoints (i j : Pos) (h : ¬Covered ι i j) : i ∈ Set.range ι ∧ j ∈ Set.range ι := by
  constructor
  · by_contra hi
    exact h (small ι (by simpa only [word,dite_eq_right hi,List.length_nil,zero_add] using width ι j))
  by_contra hj
  exact h (small ι (by simpa only [word,dite_eq_right hj,List.length_nil,add_zero] using width ι i))

theorem direct {i j : Pos} (h : (indices (word ι i ++ word ι j)).card ≤ r) :
    Fits (belongs ι l) (fun s ↦ (val (s i ^^ s j) : R)) := by
  let U : Sets := ⟨_,h⟩
  have he (x : Seed) : code ι x (ι U) = (code ι x i ^^ code ι x j) := by
    rw [at_slot,entry ι x i,entry ι x j,← ParityGrid.append]
    exact same x (list_eq _)
  refine ((NativeXor.bit (ι U)).flip ((l (ι U)) ^^ l i ^^ l j)).congr ?_
  intro s hs
  have ht := he (seed ι l s)
  rw [code_eq ι l s hs,code_eq ι l s hs,code_eq ι l s hs] at ht
  have hu : s (ι U) = (((s i ^^ l i) ^^ (s j ^^ l j)) ^^ l (ι U)) := by rw [← ht]; simp
  rw [hu]
  cases s i <;> cases s j <;> cases l i <;> cases l j <;> cases l (ι U) <;> rfl

theorem exact_product {i j : Pos} (h : Covered ι i j) :
    Fits (belongs ι l) (fun s ↦ 2 * ((val (s i) : R) * val (s j))) := by
  have hb : Fits (belongs ι l) (fun s ↦ (val (s i ^^ s j) : R)) := by
    rcases h with h|h
    · exact direct ι l h
    exact (direct ι l h).congr (fun _ _ ↦ by rw [Bool.xor_comm])
  refine (((NativeXor.bit i).add (NativeXor.bit j)).sub hb).congr ?_
  intro s _
  rw [ParityGrid.xor]
  ring

theorem sparse {a : ℕ} (ι : Slots d (a+2) ↪ Fin n) (l : Key) :
    ∃ E : Key → Fin n → Fin n → R, (∀ s i j, E s i j = E s j i) ∧
      (∀ s i j, Covered ι i j → E s i j = 0) ∧
      ∀ i j, Fits (belongs ι l)
        (fun s ↦ 2 * (val (s i) * val (s j) - 2 * (2^a * E s i j))) := by
  obtain ⟨E,hs,hf⟩ := symmetric (R := R) ι l
  refine ⟨fun s i j ↦ if Covered ι i j then 0 else E s i j,?_,?_,?_⟩
  · intro s i j
    simp only [swap ι i j,hs s i j]
  · intro s i j h
    exact ite_eq_left h
  intro i j
  by_cases h : Covered ι i j
  · simpa only [ite_eq_left h,mul_zero,sub_zero] using exact_product (R := R) ι l h
  simpa only [ite_eq_right h] using hf i j

end

end FormalProof4FHE.LWE.GSWOneCircular.CompactParity
