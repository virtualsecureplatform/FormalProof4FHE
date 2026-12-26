import FormalProof4FHE.LWE.GSWOneCircularPairedReaderCharacters

/-! # Selecting GSW mask bits with two public columns -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedReader

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard Mixture Builds combine width)
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Parity (walsh emptyBits)
open NativeSpan (walsh_swap walsh_sq)
open DisplacedRank (low low_one column slot address primed primed_left primed_right)

/-! ## Reading a parity of public, direct and product entries -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Z" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "Col" => Fin (count k)
local notation "raw" => unpack (native k) (publicSamples k) (n := N)
local notation "Head" => Fin (dimension k) → ZMod (modulus k)
local notation "Pairs" => (Fin ((k+1)^5) × Bool) ≃ Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "ALL" => (fun _ : Fin (dimension k) ↦ true)
local notation "offer" => ViewObserver k

theorem dim_eq : N = 2*(k+1)^5 := by
  rw [← size_eq]
  simp [size]

noncomputable def pairs : Pairs :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fin,dim_eq,mul_comm])

def start : Level := ⟨0,by change 0 < (k+1)^2; positivity⟩

def direct (j : Pos) : Col := levelRow k (j,0) (start k)

def word (z : K) : Head := fun j ↦ if z j then 1 else 0

theorem low_zero : low k 0 = false := by simp [low]

theorem low_word (z : K) (j : Pos) : low k (word k z j) = z j := by
  cases h : z j <;> simp [word,h,low_zero,low_one]

theorem low_next (v : Z) : low k (v+1) = !(low k v) := by
  have he : 2 ∣ modulus k := by
    rw [show modulus k = 2^((k+1)^2) from by unfold modulus; rfl]
    exact dvd_pow_self 2 (by positivity)
  have ho : 1 < modulus k := by
    unfold modulus scale
    exact one_lt_pow₀ (by decide) (by positivity)
  let _ : Fact (1 < modulus k) := ⟨ho⟩
  apply Bool.eq_iff_iff.mpr
  simp only [low,ZMod.val_add,ZMod.val_one,Nat.testBit_zero,
    Nat.mod_mod_of_dvd _ he,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

def bits (d : Fin pub) (A : Mask) : K := fun j ↦ low k (column k d A j)

noncomputable def input (i : Pos) (u v : K) (A : Mask) (b : Body) : K :=
  fun j ↦ (v j && low k (b (direct k j))) ^^
    ((u i && select (pairs k) v j) && low k (slot k A j i))

noncomputable def values (c d : Fin pub) (A : Mask) (b : Body) :=
  input k (address k (column k c A)) (bits k c A) (bits k d A) A b

def even (u : K) := decide (walsh ALL u = 1)

noncomputable def reader (c d : Fin pub) : offer :=
  fun X ↦ pure (even k (values k c d (raw X).1 (raw X).2))

theorem even_eq (u : K) :
    2 * Pr[= true | (pure (even k u) : ProbComp Bool)].toReal = 1 + wave u ALL := by
  rcases Parity.unit ALL u with h|h <;> norm_num [even,wave,h]

end

/-! ## The sign of the answer is a single character of the shifts -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "pub" => publicSamples k
local notation "ALL" => (fun _ : Fin (dimension k) ↦ true)

open DisplacedBlocks (inside)
open DisplacedRank (table slot_shift column_shift)
open NativeHints (response)

noncomputable def active (T : Cells) (i : Pos) (u v : K) : K :=
  fun j ↦ (u i && select (pairs k) v j) && decide (j ∈ T ∧ i ∈ T ∧ j ≠ i)

noncomputable def supportAt (T : Cells) (c d : Fin pub) (A : Mask) :=
  active k T (address k (column k c A)) (bits k c A) (bits k d A)

theorem sparse (T : Cells) (c d : Fin pub) (A : Mask) :
    Sparse (pairs k) (supportAt k T c d A) := by
  intro j hj
  simp only [supportAt,active,Bool.and_eq_true] at hj
  have hh := select_sparse (pairs k) (bits k d A) j hj.1.2
  simp only [supportAt,active,hh,Bool.and_false,Bool.false_and]

theorem shift_bit (T : Cells) (i j : Pos) (u v s : K) (A : Mask) (b : Body) :
    input k i u v (A + inside k T s) b j =
      (input k i u v A b j ^^ (s j && active k T i u v j)) := by
  simp only [input,active,slot_shift]
  by_cases h : j ∈ T ∧ i ∈ T ∧ j ≠ i
  · cases s j <;> simp [h,low_next]
    cases v j <;> cases low k (b (direct k j)) <;> cases u i <;>
      cases select (pairs k) v j <;> cases low k (slot k A j i) <;> decide
  simp [h]

theorem values_shift (T : Cells) (c d : Fin pub) (A : Mask) (b : Body) (s : K) :
    values k c d (A + inside k T s) b = Parity.combine (values k c d A b)
      (fun j ↦ s j && supportAt k T c d A j) := by
  funext j
  have h (a : Fin pub) : bits k a (A + inside k T s) = bits k a A := by
    funext r
    rw [bits,bits,column_shift]
  simp only [values,h,column_shift,Parity.combine,supportAt,shift_bit]

theorem wave_shift (u z s : K) :
    wave (Parity.combine u (fun j ↦ s j && z j)) ALL = wave u ALL * wave z s := by
  rw [wave,NativeBias.character]
  refine congrArg ((walsh ALL u:ℝ) * ·) ?_
  simp only [wave,walsh,Bool.true_and]

theorem encoded (T : Cells) (c d : Fin pub) (b : Body) (A : Mask) :
    Encodes (table k T (reader k c d) b) A (supportAt k T c d A) := by
  refine ⟨wave (values k c d A b) ALL,walsh_sq _ _,?_⟩
  intro s
  simp only [table,Matrix.of_apply,response,reader,unpack,GSWMixedStoredView.readView_storeTranscript]
  rw [even_eq,values_shift,wave_shift]

theorem rank_upper (T : Cells) (c d : Fin pub) (b : Body) :
    (table k T (reader k c d) b).rank ≤ 3^((k+1)^5) := by
  refine (upper _ (decode (pairs k)) ?_).trans ?_
  · intro A
    obtain ⟨v,hv⟩ := code (pairs k) (sparse k T c d A)
    exact span_row _ _ (code_zero _) A ⟨v,hv.symm ▸ encoded k T c d b A⟩
  simp

end

/-! ## Exponential rank on every growing block -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "pub" => publicSamples k
local notation "Head" => Fin (dimension k) → ZMod (modulus k)

open DisplacedRank (table valid)
open NativeHints (response)

def unit (i : Pos) : Head := fun j ↦ if j = i then 1 else 0

theorem unit_address (i : Pos) : address k (unit k i) = i := by
  apply (DisplacedRank.address_iff k _ _).mpr
  intro j
  by_cases h : j = i
  · simp [DisplacedRank.guard,valid,unit,h,low_one]
  simp [DisplacedRank.guard,valid,unit,h,low_zero]
  have hi : i.val < binaryDimension k := by simpa using i.isLt
  omega

theorem values_zero (c d : Fin pub) (A : Mask) (b : Body) (hd : column k d A = 0) :
    values k c d A b = emptyBits := by
  funext j
  simp [values,input,select,bits,hd,low_zero,emptyBits]

theorem even_zero : even k emptyBits = true := by
  simp [even,walsh,Parity.bitSign,emptyBits]

theorem zero_row (T : Cells) (c d : Fin pub) (b : Body) :
    ∀ s, table k T (reader k c d) b 0 s = 1 := by
  intro s
  have hd : column k d ((0:Mask) + DisplacedBlocks.inside k T s) = 0 := by
    rw [DisplacedRank.column_shift]
    rfl
  simp only [table,of_apply,response,reader,unpack,GSWMixedStoredView.readView_storeTranscript,
    values_zero k c d _ b hd,even_zero]
  simp

theorem activate (T : Cells) {c d : Fin pub} (cd : c ≠ d) (i : Pos) (hi : i ∈ T)
    (z : K) (hz : Sparse (pairs k) z) (ht : ∀ j, z j = true → j ∈ T ∧ j ≠ i) :
    supportAt k T c d (primed k c (unit k i) (word k z)) = z := by
  let A := primed k c (unit k i) (word k z)
  have hd : bits k d A = z := by
    funext j
    rw [bits,show column k d A = word k z from primed_right k cd _ _,low_word]
  have hc : column k c A = unit k i := primed_left _ _ _ _
  have hi' : bits k c A i = true := by rw [bits,hc]; simp [unit,low_one]
  change supportAt k T c d A = _
  funext j
  simp only [supportAt,hd,hc,unit_address,active,hi',Bool.true_and,select_eq _ hz]
  cases h : z j
  · simp
  simp [(ht j h).1,hi,(ht j h).2]

theorem rank_lower (T : Cells) (hT : T.Nonempty) {c d : Fin pub} (cd : c ≠ d) (b : Body) :
    2^((T.card-1)/2) ≤ (table k T (reader k c d) b).rank := by
  obtain ⟨i,hi⟩ := hT
  refine many _ ⟨0,zero_row k _ _ _ _⟩ (pairs k) T i ?_
  intro z hz ht
  have he := encoded k T c d b (primed k c (unit k i) (word k z))
  rw [activate k T cd i hi z hz ht] at he
  exact ⟨_,he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedReader
