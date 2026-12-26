import FormalProof4FHE.LWE.GSWOneCircularNativeIntervalDigits

/-! # Representing the resampled products by an affine phase -/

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

/-! ## All internal high products with a common coefficient table -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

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

variable (g : ℕ)
local notation "Half" => (2^g : ℕ)
local notation "Data" => NativeHints.Edge k T → Fin (2*2^g)
local notation "Coins" => NativeHints.Edge k T → NativeList.Tape (2^g)

def bits₁ (s : Ks) : Edges → Bool := fun e ↦ s e.val.1.val
def bits₂ (s : Ks) : Edges → Bool := fun e ↦ s e.val.2.val

def product (s : Ks) : Coeffs :=
  fun e ↦ val (bits₁ k T s e) * val (bits₂ k T s e)

theorem ordered_value (s : Ks) (i j : Pos) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    product k T s (ordered k T i j hi hj hne) = val (s i) * val (s j) := by
  unfold product bits₁ bits₂ ordered
  split
  · rfl
  exact mul_comm _ _

theorem upper (s : Ks) : upperPart k T s = 0 - emit k T (product k T s) := by
  funext c
  rw [zero_sub,Pi.neg_apply]
  apply NativeOracle.columns k _ _ _ c
  · intro i
    simp [NativeHints.upper_public,emit,NativeHints.address_public]
  rintro ⟨i,x⟩ d
  cases x using Fin.cases with
  | zero =>
    have h : ¬NativeHints.internal k T (i,0) := by simp [NativeHints.internal]
    simp [NativeHints.upper_elsewhere k T s _ _ h,emit,NativeHints.address_body]
  | succ j =>
    by_cases h : NativeHints.internal k T (i,j.succ)
    · simp only [NativeHints.internal,Fin.cases_succ] at h
      obtain ⟨hi,hj,hne⟩ := h
      rw [NativeHints.upper_pair k T s i j d hi hj hne]
      by_cases hd : cutoff k ≤ d.val
      · have ht : relevant k T (i,j,d) := ⟨hi,hj,hne,hd⟩
        simp only [emit,NativeHints.address_pair,dite_eq_left ht,atEdge,ordered_value]
        cases hx : s i <;> cases hy : s j <;> simp [hd,val]
      have ht : ¬relevant k T (i,j,d) := fun ha ↦ hd ha.2.2.2
      simp [emit,NativeHints.address_pair,hd,ht]
    have ht : ¬relevant k T (i,j,d) := by
      intro ha
      exact h (by simp [NativeHints.internal,ha.1,ha.2.1,ha.2.2.1])
    simp [NativeHints.upper_elsewhere k T s _ _ h,emit,NativeHints.address_pair,ht]

def freshDigits (s : Ks) (z : Coins) : Data :=
  sample Half (bits₁ k T s) (bits₂ k T s) z

noncomputable def mass (s : Ks) (z : Coins) :=
  weights Half (bits₁ k T s) (bits₂ k T s) z

def adjusted (s : Ks) (z : Coins) : Coeffs :=
  product k T s + asCoeff k T g (freshDigits k T g s z)

end

/-! ## The exact affine table under every fixed choice of coins -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

local notation "Col" => Fin (count k)
local notation "Edges" => NativeHints.Edge k T

variable (g : ℕ)
local notation "Half" => (2^g : ℕ)
local notation "Coins" => NativeHints.Edge k T → NativeList.Tape (2^g)

def corner (z : Tape Half) (x y : Bool) : R :=
  val x * val y + ↑(NativeList.draw Half x y z)

theorem balance (z : Tape Half) :
    corner k g z false false + corner k g z true true =
      corner k g z false true + corner k g z true false := by
  have h := congrArg (Nat.cast : ℕ → R) (NativeList.square Half z)
  simp only [Nat.cast_add,Nat.cast_one] at h
  simp only [corner,val,Bool.false_eq_true,ite_false,ite_true,zero_mul,one_mul,zero_add]
  exact (by abel : _ = (_ + (NativeList.draw Half true true z : R)) + 1).trans h

theorem corner_fit (z : Tape Half) (i j : Pos) :
    Fits (fun _ : Ks ↦ True) (fun s ↦ corner k g z (s i) (s j)) := by
  let m := corner k g z
  apply Fits.congr (((NativeXor.constant (m false false)).add
    ((bit i).mul (m true false - m false false))).add
    ((bit j).mul (m false true - m false false)))
  intro s _
  change _ = m _ _
  cases hi : s i <;> cases hj : s j <;> simp only [val,Bool.false_eq_true,ite_false,ite_true,
    mul_zero,mul_one,add_zero]
  · abel
  · abel
  have h : m false false + m true true = m false true + m true false := balance k g z
  rw [show m true true = m false true + m true false - m false false from
    eq_sub_of_add_eq' h]
  abel

theorem phase_fit (e : Edges) (z : Coins) :
    Fits (fun _ : Ks ↦ True) (fun s ↦ adjusted k T g s z e) :=
  corner_fit k g (z e) e.val.1.val e.val.2.val

theorem emitted_fit (c : Col) (z : Coins) :
    Fits (fun _ : Ks ↦ True) (fun s ↦ emit k T (adjusted k T g s z) c) := by
  simp only [emit]
  cases address k c with
  | none => exact NativeXor.constant _
  | some a =>
    by_cases h : relevant k T a
    · simp only [dite_eq_left h]
      exact (phase_fit k T g _ z).mul _
    simp only [dite_eq_right h]
    exact NativeXor.constant _

theorem affine (z : Coins) :
    ∃ (A : Mask) (v : Body), ∀ s : Ks,
      emit k T (adjusted k T g s z) = binaryEmbed s ᵥ* A + v := by
  choose a v h using fun c ↦ emitted_fit k T g c z
  refine ⟨Matrix.of (fun i c ↦ a c i),v,?_⟩
  intro s
  funext c
  exact h c s trivial

end

/-! ## Exact affine simulation under the conditional label bound -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Tag" => NativeHints.Label k T

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)

local notation "Coeffs" => NativeHints.Edge k T → ZMod (modulus k)
local notation "C" => (fun s ↦ NativeHints.body k T s + upperPart k T s)

variable (g : ℕ)
local notation "Coins" => NativeHints.Edge k T → NativeList.Tape (2^g)

theorem emit_add (x y : Coeffs) : emit k T (x+y) = emit k T x + emit k T y := by
  apply eq_add_of_sub_eq
  rw [← emit_sub,add_sub_cancel_right]

def outcome (b : Body) (s : Ks) (z : Coins) := write k T g b (freshDigits k T g s z)

theorem difference (b : Body) (s : Ks) (z : Coins) :
    C s + b - outcome k T g b s z =
      NativeHints.body k T s + emit k T (asCoeff k T g (digits k T g b)) -
        emit k T (adjusted k T g s z) := by
  simp only [outcome,write,adjusted,emit_sub,emit_add,upper]
  abel

theorem simulation (b : Body) :
    ∃ (A : Coins → Tag → Mask) (v : Coins → Body), ∀ (z : Coins) (s : Ks),
      C s + b - outcome k T g b s z =
        binaryEmbed s ᵥ* A z (record k T s) + v z := by
  choose A v h using affine k T g
  refine ⟨fun z l ↦
    (StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.gadgetBlock k *
      NativeHints.linear k T l).transpose - A z,
    fun z ↦ emit k T (asCoeff k T g (digits k T g b)) - v z,?_⟩
  intro z s
  rw [difference,h]
  simp only [NativeHints.body,NativeHints.proxy,mulVec_mulVec,vecMul_sub,vecMul_transpose]
  abel

def Reads (a : ℕ) (f : ViewObserver k) :=
  NativeBand.Reads k T (references k T) (fun _ ↦ g+1) a f

theorem visible (hg : g+1 ≤ highCount k) {a : ℕ} (f : ViewObserver k)
    (hf : Reads k T g a f) (b : Body) :
    ∃ K : Body → Bits a, ∀ (s t : Ks) (u v : Coins),
      K (outcome k T g b s u) = K (outcome k T g b t v) →
        centered k f (outcome k T g b s u) = centered k f (outcome k T g b t v) := by
  obtain ⟨K,hK⟩ := hf
  refine ⟨K,?_⟩
  intro s t u v h
  have he := (exposed_write k T g b (freshDigits k T g s u)).trans
    (exposed_write k T g b (freshDigits k T g t v)).symm
  have hr := (read_write k T g hg b (freshDigits k T g s u)).trans
    (read_write k T g hg b (freshDigits k T g t v)).symm
  have ha (A : Mask) : NativeHints.response k f A (outcome k T g b s u) =
      NativeHints.response k f A (outcome k T g b t v) :=
    hK _ _ _ he (Prod.ext hr h)
  funext A
  simp only [centered,uniform,ha]

theorem local_test (hg : g+1 ≤ highCount k) {a r : ℕ} (hr : reserve k + a + r ≤ T.card)
    (f : ViewObserver k) (hf : Reads k T g a f) (b : Body)
    (Z : Fin (2^r) → Coins) (j : Ks → Fin (2^r)) :
    NativeList.Local k f C b (fun s ↦ outcome k T g b s (Z (j s))) := by
  obtain ⟨A,v,hA⟩ := simulation k T g b
  obtain ⟨K,hK⟩ := visible k T g hg f hf b
  let L := Fin (2^r) × (Tag × Bits a)
  let y := fun s ↦ outcome k T g b s (Z (j s))
  let label := fun s : Ks ↦ (j s,record k T s,K (y s))
  let x := fun l : L ↦ y (Function.invFun label l)
  refine ⟨L,inferInstance,?_,label,fun l ↦ A (Z l.1) l.2.1,fun l ↦ v (Z l.1),x,?_⟩
  · rw [show Fintype.card L = 2^r * Fintype.card (Tag × Bits a) by
      simp only [L,Fintype.card_prod,Fintype.card_fin]]
    exact NativeHints.extra_fit k T hr _ (by
      simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]; exact le_rfl)
  intro s
  refine ⟨hA _ _,hK _ _ _ _ ?_⟩
  exact congrArg (fun l : L ↦ l.2.2)
    (show label s = label (Function.invFun label (label s)) from Function.apply_invFun_apply.symm)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeInterval
