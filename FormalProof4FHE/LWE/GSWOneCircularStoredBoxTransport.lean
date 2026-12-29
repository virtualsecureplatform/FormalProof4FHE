import FormalProof4FHE.LWE.GSWOneCircularBoxChangesSecurity

/-! # Moving the auxiliary product into the original stored GSW responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredBox
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open NativeHints (address)
open NativeTriangle (down low)
open IntervalTriangle (Table)

open FirstPair (spike clip compiled)

/-! ## Transporting a full outer product through the original gadget compiler -/

section
variable (k : ℕ)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Y" => Affine.Body k
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "part" => BatchTranscript (ZMod (modulus k)) (aux k) (count k)
local notation "wide" => ZMod (modulus (FreeSet.index k))

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "inc" i:arg => e (Sum.inl i)
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "C" => NativeTriangle.correction e (native k) (publicSamples k)
  (width k - width (FreeSet.index k)/3) (2^(width k-width (FreeSet.index k)))

def value (z : V) (c : ix) := z (Half.pair c).1 * z (Half.pair c).2

def change (z : V) : Table k := (0,Tangent.outer b z)

theorem low (z : V) : down v (change k z) = 0 := by
  have he : change k z = (2:wide)^b • ((0,value k z) : Table k) := by
    refine Prod.ext (by simp [change]) ?_
    funext c
    simp [value,change,Tangent.outer,mul_assoc]
  rw [he]
  exact TableShift.multiple (IntervalTriangle.small_split k) b
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1) _

theorem sum (z : V) :
    change k z = ∑ c, (value k z c).val • spike k c := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; simp [change,spike]
  rw [Prod.snd_sum]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · change _ = (value k z i).val • ((Pi.single i ((2:wide)^b) : Ys) i)
    rw [Pi.single_eq_same]
    simp [change,value,Tangent.outer,nsmul_eq_mul]
    ring
  · intro j _ hj
    simp [spike,Pi.single_eq_of_ne hj.symm]
  simp

def additive : Table k →+ (part) where
  toFun := C
  map_add' := TableShift.correction_add e g pub a (IntervalTriangle.lift k)
  map_zero' := by
    have hz := TableShift.correction_add e g pub a (IntervalTriangle.lift k) 0 0
    rw [zero_add] at hz
    exact (add_left_cancel ((add_zero _).trans hz)).symm

noncomputable def slot (c : ix) :=
  clip k (inc (Half.pair c).1) (inc (Half.pair c).2)

theorem single (c : ix) : additive k e (spike k c) = (0,slot k e c) := by
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
  rw [slot,Half.pair_rank]
  exact FirstPair.correction_eq k e hij

noncomputable def body (z : V) : Y :=
  ∑ c, (value k z c).val • slot k e c

theorem carry (z : V) : C (change k z) = (0,body k e z) := by
  change additive k e _ = _
  rw [sum,map_sum]
  simp only [map_nsmul,single]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; simp
  rw [Prod.snd_sum]; simp [body]

theorem transport (F : offer) (z : V) (X : Table k) :
    compiled k e F (X + change k z) = compiled k e (NativeShift.shifted k F (0,body k e z)) X := by
  unfold compiled NativeTriangle.reader
  rw [TableShift.transport e g pub a (IntervalTriangle.small_split k)
      (IntervalTriangle.lift k) rad retry _ _ (low k z),
    carry,FirstPair.move_body]

end

/-! ## Coordinates affected by the auxiliary product -/

section
variable (k : ℕ)
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "R" => ZMod (modulus k)
local notation "I" => Fin (dimension k)
local notation "D" => Fin (aux k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "Col" => Fin (count k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "wide" => ZMod (modulus (FreeSet.index k))

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "inc" i:arg => e (Sum.inl i)
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))

theorem unchanged (z : V) {m : Col} (hm : address k m = none) :
    body k e z m = 0 := by
  rw [body,Finset.sum_apply]
  exact Finset.sum_eq_zero (fun c _ ↦ by simp [slot,clip,hm])

theorem at_pair (z : V) {m : Col} {i j : D} {t : Level}
    (hm : address k m = some (inc i,inc j,t)) (hij : i ≠ j) :
    body k e z m =
      if a ≤ t.val then (z i * z j).val • (2:R)^t.val else 0 := by
  have entry (c : ix) : slot k e c m =
      if Triangle.slot i j hij = c ∧ a ≤ t.val then (2:R)^t.val else 0 := by
    obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers c
    simp [slot,clip,hm,Half.pair_rank,FirstPair.Hits,FirstPair.slot hxy hij]
  have hv : value k z (Triangle.slot i j hij) = z i * z j := by
    obtain ⟨x,y,hxy,he⟩ := Triangle.covers (Triangle.slot i j hij)
    rw [← he,value,Half.pair_rank]
    rcases (FirstPair.slot hxy hij).mp he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact mul_comm _ _
  rw [body,Finset.sum_apply,Finset.sum_eq_single (Triangle.slot i j hij)]
  · rw [Pi.smul_apply,hv,entry]
    simp [smul_ite]
  · intro c _ hc
    rw [Pi.smul_apply,entry]
    simp [Ne.symm hc]
  simp

def extend (z : V) (x : I) : wide := Sum.elim z 0 (e.symm x)

theorem entry (z : V) {m : Col} {x y : I} {t : Level}
    (hm : address k m = some (x,y,t)) :
    body k e z m =
      if x ≠ y ∧ a ≤ t.val then (extend k e z x * extend k e z y).val • (2:R)^t.val
      else 0 := by
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  cases x with
  | inr x =>
    rw [body,Finset.sum_apply]
    simp [extend,slot,clip,hm,FirstPair.Hits]
  | inl i =>
    cases y with
    | inr y =>
      rw [body,Finset.sum_apply]
      simp [extend,slot,clip,hm,FirstPair.Hits]
    | inl j =>
      by_cases hij : i = j
      · subst j
        rw [body,Finset.sum_apply,ite_eq_right (by simp)]
        apply Finset.sum_eq_zero
        intro c _
        obtain ⟨s,t',hst,rfl⟩ := Triangle.covers c
        have hs : ¬FirstPair.Hits k (inc s) (inc t') (inc i) (inc i) := by
          simp only [FirstPair.Hits,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
          omega
        rw [Pi.smul_apply,slot,Half.pair_rank,clip,hm]
        simp [hs]
      rw [at_pair k e z hm hij]
      simp [extend,hij]

theorem zero : body k e 0 = 0 := by
  simp [body,value]

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredBox
