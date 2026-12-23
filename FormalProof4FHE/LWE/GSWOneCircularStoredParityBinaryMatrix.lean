import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinarySystem

/-! # A single modular matrix for the public test -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryMatrix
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
open Fingerprint (delta bad failures)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "avg" => Conditional.mean k
local notation "E" => ProbComp.sampleIID M (fresh k)



open BinarySystem (bit width Extra System)
abbrev Col := Fin N ⊕ Unit ⊕ Fin N ⊕ Fin N ⊕ Fin N ⊕ Fin L × Fin (width k)
abbrev Row := Unit ⊕ Fin N ⊕ Fin N ⊕ Unit ⊕ Fin L
open Sum (inl inr)

def vector (t : Secret k) (x : Extra k) : Col k → Bool :=
  Sum.elim t (Sum.elim (fun _ ↦ x.flag) (Sum.elim x.complement
    (Sum.elim x.pick (Sum.elim x.rest (Function.uncurry x.slack)))))

def coord (i : Col k) : Col k → R := Pi.single i 1
local notation "T" => fun i ↦ coord k (inl i)
local notation "F" => coord k (inr (inl ()))
local notation "P" => fun i ↦ coord k (inr (inr (inr (inl i))))
local notation "W" => Carry.block k

def table (v : View k) : Matrix (Row k) (Col k) R := Matrix.of <| Sum.elim
  (fun _ ↦ ∑ i : Fin N, Carry.truncate k ((read v).1 i j₀) • ((T) i))
  (Sum.elim
    (fun i ↦ (T) i + coord k (inr (inr (inl i))) - F)
    (Sum.elim
      (fun i ↦ (P) i + coord k (inr (inr (inr (inr (inl i))))) - (T) i)
      (Sum.elim (fun _ ↦ (∑ i : Fin N, (P) i) - F)
        (fun j ↦ (∑ i : Fin N, (read v).1 i (atRow j) • ((T) i)) +
          BinarySystem.shift k (TopBit.tag k ((read v).2 (atRow j))) • F -
          ∑ l : Fin (width k), (2:R)^l.val •
            coord k (inr (inr (inr (inr (inr (j,l))))))))))

theorem lift (A : AType) (t : Secret k) :
    (∑ i, Carry.truncate k (A i j₀) * bit k (t i)) = 0 ↔ Kernel.code k t A = 0 := by
  have hh : (∑ i, Carry.truncate k (A i j₀) * bit k (t i)) = Carry.hint k t A := by
    rw [Carry.hint,Carry.embed,Carry.total,Finset.sum_mul,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : t i <;> simp [bit,Carry.truncate]
  rw [hh,Kernel.encode,Kernel.pack,← Nat.cast_mul]
  have hv := (Kernel.code k t A).val_lt
  have hm : (Kernel.code k t A).val * W < q := by
    rw [← Carry.factor]
    exact Nat.mul_lt_mul_of_pos_right hv (Carry.pos k)
  constructor
  · intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hm,ZMod.val_zero] at he
    apply ZMod.val_injective
    rw [ZMod.val_zero]
    exact ((Nat.mul_eq_zero.mp he).resolve_right (Carry.pos k).ne')
  intro h
  simp [h]

theorem product (v : View k) (t : Secret k) (x : Extra k) :
    table k v *ᵥ (bit k ∘ vector k t x) = 0 ↔
    Kernel.code k t (read v).1 = 0 ∧
    (∀ i, bit k (t i) + bit k (x.complement i) = bit k x.flag) ∧
    (∀ i, bit k (x.pick i) + bit k (x.rest i) = bit k (t i)) ∧
    (∑ i, bit k (x.pick i)) = bit k x.flag ∧
    ∀ j, TopBit.phase k t (read v).1 j +
      BinarySystem.shift k (TopBit.tag k ((read v).2 (atRow j))) * bit k x.flag =
        ↑(BinarySystem.value (x.slack j)) := by
  rw [funext_iff]
  simp only [Sum.forall,mulVec,table,of_apply,Sum.elim_inl,Sum.elim_inr,
    sub_dotProduct,add_dotProduct,sum_dotProduct,smul_dotProduct,coord,single_dotProduct,
    one_mul,Function.comp_apply,vector,Function.uncurry,smul_eq_mul,Pi.zero_apply,
    sub_eq_zero,lift]
  simp [TopBit.phase,vecMul,dotProduct,binaryEmbed,bit,BinarySystem.value,Nat.cast_sum,
    mul_ite]

def unpackExtra (y : Col k → Bool) : Extra k :=
  ⟨y (inr (inl ())),fun i ↦ y (inr (inr (inl i))),fun i ↦ y (inr (inr (inr (inl i)))),
    fun i ↦ y (inr (inr (inr (inr (inl i))))),
    fun j l ↦ y (inr (inr (inr (inr (inr (j,l))))))⟩

theorem reconstruct (y : Col k → Bool) :
    vector k (y ∘ inl) (unpackExtra k y) = y := by
  funext i
  rcases i with i | (⟨⟩ | (i | (i | (i | ⟨j,l⟩)))) <;> rfl

def Solution (v : View k) (t : Secret k) : Prop :=
  ∃ y : Col k → Bool, y ∘ inl = t ∧ y ≠ (fun _ ↦ false) ∧ table k v *ᵥ (bit k ∘ y) = 0

theorem projection (hk : 1 ≤ k) (v : View k) (t : Secret k) :
    Solution k v t ↔ Relation.Valid k v t := by
  rw [← BinarySystem.projection k hk]
  constructor
  · rintro ⟨y,rfl,hn,hy⟩
    refine ⟨unpackExtra k y,?_,(product k _ _ _).mp (by rw [reconstruct]; exact hy)⟩
    intro h
    apply hn
    rw [← reconstruct k y,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
    exact reconstruct k (fun _ ↦ false)
  rintro ⟨x,hn,hs⟩
  refine ⟨vector k t x,rfl,?_,(product k _ _ _).mpr hs⟩
  intro h
  exact hn (congrArg (fun y ↦ (y ∘ inl,unpackExtra k y)) h)

open Digits.Relation (instanceView)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Builds Hard)

noncomputable def hit (f : Guess k) (v : View k) : ℝ := if Solution k v (f v) then 1 else 0

noncomputable def success (f : Guess k) :=
  Fibers.conditioned k (fun s B ↦ avg (fun x ↦ hit k f (instanceView k s B x)))

theorem equality (hk : 1 ≤ k) (f : Guess k) : success k f = Relation.success k f := by
  simp only [success,hit,projection k hk,Relation.success]
  rfl

theorem equivalent (g : ∀ j, Guess j) :
    negligible (fun j ↦ ENNReal.ofReal (Relation.success j (g j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (success j (g j))) := by
  constructor <;> intro h <;> refine negligible_of_eventuallyLE ?_ h <;>
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj <;> rw [equality j hj]

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (g : ∀ j, Guess j),
    (∀ j l, Builds (Circuit.wires j) {fun x ↦ g j x l} (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (success j (g j)))

theorem oneWay_iff : OneWay ↔ Secure := by
  rw [Relation.oneWay_iff]
  exact ⟨fun h B g hg ↦ (equivalent g).mp (h B g hg),
    fun h B g hg ↦ (equivalent g).mpr (h B g hg)⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans oneWay_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryMatrix
