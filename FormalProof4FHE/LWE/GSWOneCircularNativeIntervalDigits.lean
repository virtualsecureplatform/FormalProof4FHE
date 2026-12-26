import FormalProof4FHE.LWE.GSWOneCircularNativeListCoupling

/-! # Resampling an interval in the reference words of a GSW key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeInterval
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeSketch (residual centered deviation total)
open NativeFixedBody (fixed uniform test)
open GSWQuadraticPreimageGSW
open NativeHints (Edge expose reference baseLevel upperPart highCount address relevant)
open NativeList (sample weights digit Tape)
open NativeBand (references level read)
open NativeXor (Fits bit val)

/-! ## Simultaneous changes to the reference and its relative words -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Body" => Correction.Affine.Body k
local notation "stepSize" => (2:R)^cutoff k

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

local notation "Edges" => NativeHints.Edge k T
local notation "Coeffs" => NativeHints.Edge k T → ZMod (modulus k)
local notation "Addr" => NativeHints.Address k

def ordered (i j : Pos) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) : Edges :=
  if h : i < j then ⟨(⟨i,hi⟩,⟨j,hj⟩),h⟩
  else ⟨(⟨j,hj⟩,⟨i,hi⟩),lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩

def atEdge (a : Addr) (h : relevant k T a) : Edges :=
  ordered k T a.1 a.2.1 h.1 h.2.1 h.2.2.1

def emit (v : Coeffs) : Body := fun c ↦
  match address k c with
  | none => 0
  | some a => if h : relevant k T a then (2:R)^a.2.2.val * v (atEdge k T a h) else 0

theorem emit_sub (v u : Coeffs) :
    emit k T (v-u) = emit k T v - emit k T u := by
  funext c
  simp only [emit,Pi.sub_apply]
  cases address k c with
  | none => simp
  | some a =>
    by_cases h : relevant k T a <;> simp [h,mul_sub]

theorem anchor (v : Coeffs) (i j : Pos) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    emit k T v (reference k i j) = stepSize * v (ordered k T i j hi hj hne) := by
  rcases lt_or_gt_of_ne hne with h|h
  · have ha : relevant k T (i,j,baseLevel k) := ⟨hi,hj,hne,le_rfl⟩
    simp only [reference,min_eq_left h.le,max_eq_right h.le,emit,NativeHints.address_pair]
    simp only [dite_eq_left ha,atEdge]
    rfl
  have ha : relevant k T (j,i,baseLevel k) := ⟨hj,hi,hne.symm,le_rfl⟩
  simp only [reference,min_eq_right h.le,max_eq_left h.le,emit,NativeHints.address_pair]
  simp only [dite_eq_left ha,atEdge,ordered,dite_eq_left h,dite_eq_right h.not_gt]
  rfl

def ref (e : Edges) := reference k e.val.1.val e.val.2.val

theorem on_ref (v : Coeffs) (e : Edges) :
    emit k T v (ref k T e) = stepSize * v e := by
  rw [ref,anchor k T _ _ _ e.val.1.property e.val.2.property e.property.ne]
  simp only [ordered,dite_eq_left e.property]

theorem exposed (v : Coeffs) : expose k T (emit k T v) = 0 := by
  funext c
  rw [expose,Pi.zero_apply]
  cases ha : address k c with
  | none => simp [emit,ha]
  | some a =>
    by_cases h : relevant k T a
    · simp only [ite_eq_left h]
      rw [anchor k T _ _ _ h.1 h.2.1 h.2.2.1]
      split
      · rename_i he
        rw [he,anchor k T _ _ _ h.1 h.2.1 h.2.2.1,← mul_assoc,NativeHints.scale_zero,zero_mul]
      rw [emit,ha]
      simp only [dite_eq_left h,atEdge,← mul_assoc,← pow_add,Nat.sub_add_cancel h.2.2.2,
        sub_self]
    simp [emit,ha,h]

end

/-! ## Replacing an interval of bits without changing the higher or lower digits -/

section

variable (k : ℕ)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

local notation "Edges" => NativeHints.Edge k T
local notation "Coeffs" => NativeHints.Edge k T → ZMod (modulus k)

variable (g : ℕ)
local notation "Half" => (2^g : ℕ)
local notation "Data" => NativeHints.Edge k T → Fin (2*2^g)
local notation "low" => (2^cutoff k : ℕ)

theorem replace_digit {q l d m : ℕ} [NeZero q] (hl : 0 < l) (hd : 0 < d)
    (hq : m*d*l = q) (x : ZMod q) (u : Fin d) :
    let y := x + (l:ZMod q)*((u.val:ZMod q) - ↑(x.val/l % d))
    y.val/l % d = u.val ∧ y.val/l / d = x.val/l / d := by
  let a := x.val/l / d
  let b := u.val + d * a
  let c := x.val%l + l*b
  have ha : a < m := by
    rw [show a = x.val/l / d from rfl,Nat.div_lt_iff_lt_mul hd,
      Nat.div_lt_iff_lt_mul hl,hq]
    exact x.val_lt
  have hb : b < m*d :=
    (Nat.add_lt_add_right u.isLt _).trans_le
      (by rw [add_comm,← Nat.mul_succ,mul_comm d]; exact Nat.mul_le_mul_right _ ha)
  have hc : c < q :=
    (Nat.add_lt_add_right (Nat.mod_lt x.val hl) _).trans_le
      (by rw [← hq,add_comm,← Nat.mul_succ,mul_comm l]; exact Nat.mul_le_mul_right _ hb)
  have hx : ((x.val%l + l*(x.val/l % d + d*a) : ℕ) : ZMod q) = x := by
    rw [show x.val/l % d + d*a = x.val/l from Nat.mod_add_div _ _,Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  have he : x + (l:ZMod q)*((u.val:ZMod q) - ↑(x.val/l % d)) = (c:ZMod q) := by
    nth_rw 1 [← hx]
    simp only [c,b,Nat.cast_add,Nat.cast_mul]
    ring
  dsimp only
  rw [he,ZMod.val_natCast_of_lt hc]
  have hc' : c/l = b := by
    rw [show c = x.val%l + l*b from rfl,Nat.add_mul_div_left _ _ hl,
      Nat.div_eq_of_lt (Nat.mod_lt _ hl),zero_add]
  rw [hc',show b = u.val + d*a from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.isLt,
    Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt u.isLt,zero_add]
  exact ⟨rfl,rfl⟩

def digits (b : Body) : Data := fun e ↦
  ⟨(b (ref k T e)).val / low % (2*Half),Nat.mod_lt _ (by positivity)⟩

def asCoeff (x : Data) : Coeffs := fun e ↦ (x e).val

def write (b : Body) (v : Data) :=
  b + emit k T (asCoeff k T g v - asCoeff k T g (digits k T g b))

theorem fill (hg : g+1 ≤ highCount k) (b : Body) (v : Data) (e : Edges) :
    (write k T g b v (ref k T e)).val / low % (2*Half) = (v e).val ∧
      (write k T g b v (ref k T e)).val / low / (2*Half) =
        (b (ref k T e)).val / low / (2*Half) := by
  have hq : 2^(highCount k-(g+1)) * (2*Half) * low = modulus k := by
    rw [mul_comm 2 Half,← pow_succ,← pow_add,Nat.sub_add_cancel hg,NativeHints.full_range]
  simp only [write,Pi.add_apply,on_ref,Pi.sub_apply,asCoeff,digits]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    replace_digit (by positivity) (by positivity) hq (b (ref k T e)) (v e)

end

/-! ## Uniform resampling of each omitted interval fixes the visible words -/

section

variable (k : ℕ)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

variable (g : ℕ)
local notation "Half" => (2^g : ℕ)
local notation "Data" => NativeHints.Edge k T → Fin (2*2^g)

theorem digits_write (hg : g+1 ≤ highCount k) (b : Body) (v : Data) :
    digits k T g (write k T g b v) = v := by
  funext e
  exact Fin.ext (fill k T g hg b v e).1

theorem exposed_write (b : Body) (v : Data) :
    expose k T (write k T g b v) = expose k T b := by
  rw [write,NativeHints.expose_add,exposed,add_zero]

theorem read_write (hg : g+1 ≤ highCount k) (b : Body) (v : Data) :
    read k (references k T) (fun _ ↦ g+1) (write k T g b v) =
      read k (references k T) (fun _ ↦ g+1) b := by
  funext c
  simp only [NativeBand.read]
  split
  · rename_i hc
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hm
    by_cases he : i = j
    · subst j
      have h : ¬relevant k T (i,i,baseLevel k) := fun h ↦ h.2.2.1 rfl
      have hz : write k T g b v (reference k i i) = b (reference k i i) := by
        rw [write,Pi.add_apply]
        simp only [reference,min_self,max_self,emit,NativeHints.address_pair,dite_eq_right h,add_zero]
      rw [hz]
    let e := ordered k T i j hi hj he
    have hr : ref k T e = reference k i j := by
      unfold ref e ordered
      split
      · rfl
      simp only [reference,min_comm j i,max_comm j i]
      rfl
    have h := (fill k T g hg b v e).2
    rw [hr] at h
    have hl : level k (reference k i j) = cutoff k := by
      rw [NativeBand.level,reference,NativeHints.address_pair]
      rfl
    simp only [NativeRedact.coarse,hl,pow_succ,mul_comm Half 2]
    exact h
  rfl

theorem twice (hg : g+1 ≤ highCount k) (b : Body) (v : Data) :
    write k T g (write k T g b v) (digits k T g b) = b := by
  rw [write,digits_write k T g hg,write,emit_sub,emit_sub]
  abel

def swap (hg : g+1 ≤ highCount k) : Equiv.Perm (Body × Data) :=
  let F := fun x : Body × Data ↦ (write k T g x.1 x.2,digits k T g x.1)
  have hi : Function.Involutive F := by
    rintro ⟨b,u⟩
    exact Prod.ext (twice k T g hg b u) (digits_write k T g hg b u)
  ⟨F,F,hi,hi⟩

theorem resample (hg : g+1 ≤ highCount k) (F : Body → ℝ) :
    (𝔼 b, F b) = 𝔼 b, 𝔼 v, F (write k T g b v) := by
  have h := Fintype.expect_equiv (swap k T g hg)
    (fun x ↦ F (write k T g x.1 x.2)) (fun x ↦ F x.1) (fun _ ↦ rfl)
  rw [NativePad.avg_prod,NativePad.avg_prod] at h
  simpa only [Finset.expect_const Finset.univ_nonempty] using h.symm

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeInterval
