import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryMatrix

/-! # Completing an accepted prefix to a full binary kernel vector -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryCompletion
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

open IntervalCover.Circuit.Gates.Decode (unpack)

open BinaryMatrix (Col vector table)
open BinarySystem (Extra value bit)
local notation "read" => unpack (native k) (publicSamples k)
local notation "D" => BinarySystem.width k

theorem low (d a : ℕ) :
    value (fun i : Fin d ↦ a.testBit i.val) = a % 2^d := by
  induction d with
  | zero => simp [value,Nat.mod_one]
  | succ d ih =>
    unfold value at *
    rw [Fin.sum_univ_castSucc,pow_succ,Nat.mod_mul]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq] at *
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one (a / 2^d) with h|h <;> simp [h]

def digits (z : R) : Bits D := fun i ↦ z.val.testBit i.val

theorem slack (z : R) (b : Bool) (hb : b = TopBit.tag k z) :
    z + BinarySystem.shift k b = ↑(value (digits k z)) := by
  obtain ⟨u,hu⟩ := (BinarySystem.digit k b z).mp hb
  have hv := BinarySystem.range u
  rw [BinarySystem.half] at hv
  have hq := TopBit.even k
  have he := congrArg ZMod.val hu
  rw [ZMod.val_natCast_of_lt (by omega)] at he
  have hm : (z + BinarySystem.shift k b).val % H = z.val % H := by
    cases b
    · rw [BinarySystem.shift,ite_eq_right_of_eq_false _ _ (by decide),ZMod.val_add,
        ZMod.val_natCast_of_lt (by omega),Nat.mod_mod_of_dvd _ (show H ∣ q from
          ⟨2,by omega⟩),Nat.add_mod_right]
    simp [BinarySystem.shift]
  unfold digits
  rw [hu,low,BinarySystem.half,← hm,he,Nat.mod_eq_of_lt hv]

def first (t : Secret k) (i : Fin N) : Bool :=
  t i && decide (∀ j, j < i → t j = false)

theorem unique (t : Secret k) (ht : t ≠ Swap.fallback k) :
    ∃ i, t i = true ∧ ∀ j, first k t j = decide (j = i) := by
  let s := Finset.univ.filter fun i ↦ t i = true
  obtain ⟨l,hl⟩ := Function.ne_iff.mp ht
  have hs : s.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    simpa [Swap.fallback] using hl⟩⟩
  let i := s.min' hs
  have hi : t i = true := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have he (j) (hj : t j = true) : i ≤ j :=
    s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  refine ⟨i,hi,fun j ↦ Bool.eq_iff_iff.mpr ?_⟩
  simp only [first,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hj,h⟩
    exact le_antisymm (le_of_not_gt (fun hh ↦ by simpa [hi] using h i hh)) (he j hj)
  rintro rfl
  exact ⟨hi,fun a ha ↦ Bool.eq_false_iff.mpr fun h ↦ (not_le.mpr ha) (he a h)⟩

def extra (v : View k) (t : Secret k) : Extra k :=
  ⟨true,fun i ↦ !(t i),first k t,fun i ↦ t i && !(first k t i),
    fun j ↦ digits k (TopBit.phase k t (read v).1 j)⟩

def extend (v : View k) (t : Secret k) := vector k t (extra k v t)

def Solves (v : View k) (y : Col k → Bool) : Prop :=
  y ≠ (fun _ ↦ false) ∧ table k v *ᵥ (bit k ∘ y) = 0

theorem complete (v : View k) (t : Secret k) (h : Relation.Valid k v t) :
    Solves k v (extend k v t) := by
  obtain ⟨hm,hu⟩ := h
  obtain ⟨_,hn,he⟩ := Finset.mem_filter.mp hm
  obtain ⟨i,hi,hp⟩ := unique k t hn
  refine ⟨fun hz ↦ hn (funext fun l ↦ congrFun hz (Sum.inl l)),
    (BinaryMatrix.product k v t (extra k v t)).mpr ⟨he,?_,?_,?_,?_⟩⟩
  · intro l; cases h : t l <;> simp [extra,h,bit]
  · intro l; by_cases h : l = i <;> simp [extra,hp,h,hi,bit]
  · simp [extra,hp,bit]
  intro j
  simpa [extra,bit] using slack k _ _ (hu j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryCompletion
