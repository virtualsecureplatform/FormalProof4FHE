import FormalProof4FHE.LWE.GSWOneCircularPublicSubsetBound
import FormalProof4FHE.LWE.GSWOneCircularNativeResizeReal

/-! # Lifting two groups of samples from an ordinary binary LWE batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitLift
open OracleComp Matrix
open scoped FormalProof4FHE
open GSWSelfKey Prediction
open Finset
open TriangleCenter (yes)
open Recycle (rows encode)
open IntervalCover (errors)
open NativeResize (widen discrepancy)
open TFHE.NoiseBounds
open Extrapolate (score)
open NativePad (avg_prod)
open PublicSubset (uniform draw)

section

variable {q u v n m c ρ r : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "U" => ZMod u
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "Mask" a:arg => Fin m → Fin n → ZMod a
local notation "Body" a:arg => Fin m → ZMod a
local notation "Tickets" a:arg b:arg => Fin a → Fin (2*b+1)
local notation "Seed" a:arg => (Fin a → ZMod u) × (Fin a → Fin (2*ρ+1))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Back" a:arg => BatchTranscript (ZMod a) n c
local notation "Tail" a:arg => Fin c → Fin n → ZMod a
local notation "All" a:arg => BatchTranscript (ZMod a) n (m+c)
local notation "Draw" a:arg b:arg => UniformInterval.draw a b

/-! ## An exact decomposition of masks and auxiliary randomness -/

noncomputable def digits (n m : ℕ) (hq : q = u*v) :
    Matrix (Fin n) (Fin m) (ZMod u) × Matrix (Fin n) (Fin m) (ZMod v) ≃
      Matrix (Fin n) (Fin m) (ZMod q) :=
  Equiv.ofBijective _ (HelperEntropy.join_bijective hq)

/-- A full mask, independent low response and short error tickets
encode precisely a short mask with the same tickets and a full low batch. -/
noncomputable def split (n m ρ : ℕ) (hq : q = u*v) :
    ((Fin m → ZMod u) × (Fin m → Fin (2*ρ+1))) × (Fin m → Fin n → ZMod q) ≃
      (Fin m → Fin n → ZMod v) × (Fin m → Fin (2*ρ+1)) × BatchTranscript (ZMod u) n m where
  toFun p :=
    let a := (digits n m hq).symm (rows p.2)
    (rows.symm a.2,p.1.2,a.1,p.1.1)
  invFun y := ((y.2.2.2,y.2.1),rows.symm (digits n m hq (y.2.2.1,rows y.1)))
  left_inv p := by
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv p := by
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta]

noncomputable def offset (hq : q = u*v) (s : Bits n) (z : Seed m) (A : Mask q) (j : Fin m) : ℤ :=
  let p := split n m ρ hq (z,A)
  mag (discrepancy hq s p.2.2 (errors ρ p.2.1) j)

def limit (n u ρ : ℕ) := u + u*ρ + n*u

theorem offset_le (hq : q = u*v) (s : Bits n) (z : Seed m) (A : Mask q) (j : Fin m) :
    (offset hq s z A j).natAbs ≤ limit n u ρ := by
  let p := split n m ρ hq (z,A)
  let L := p.2.2
  change (mag (discrepancy hq s L (errors ρ p.2.1) j)).natAbs ≤ _
  rw [discrepancy,Pi.sub_apply]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      ((centeredRepr_natCast_natAbs_le _).trans (L.2 j).val_lt.le)
      ((HelperEntropy.high_bound hq _).trans (Nat.mul_le_mul_left u
        (UniformInterval.value_centered_bound v ρ _))))) ?_)
  exact HelperEntropy.inner_bound s _ u (fun i j ↦
    (centeredRepr_natCast_natAbs_le _).trans (L.1 i j).val_lt.le) j

theorem widen_eq (hq : q = u*v) (s : Bits n) (z : Seed m) (A : Mask q) (f : Body q) :
    let p := split n m ρ hq (z,A)
    widen q p.2.2 (encode (binaryEmbed s) p.1 (errors ρ p.2.1)) f =
      encode (binaryEmbed s) A (f + fun j ↦ (offset hq s z A j:Q)) := by
  let p := split n m ρ hq (z,A)
  have hm : HelperEntropy.join q p.2.2.1 (rows p.1) = rows A := by
    change digits n m hq ((digits n m hq).symm (rows A)) = _
    exact Equiv.apply_symm_apply _ _
  have hb : (fun j ↦ (offset hq s z A j:Q)) = discrepancy hq s p.2.2 (errors ρ p.2.1) :=
    funext fun _ ↦ (LatticeCrypto.centeredRepr_intCast _).symm
  simp only [widen,NativeResize.phase hq,hb]
  rw [hm]
  unfold encode Recycle.batch
  exact Prod.ext rfl (by dsimp; abel)

theorem mean (hq : q = u*v) (s : Bits n) (ρ : ℕ) (f : Body q) (F : Raw → ℝ) :
    (𝔼 z : (Fin m → U) × (Tickets m ρ), 𝔼 A : Mask q,
      F (encode (binaryEmbed s) A (f + fun j ↦ (offset hq s z A j:Q)))) =
      𝔼 A : Mask v, 𝔼 a : Tickets m ρ, 𝔼 L : Low,
        F (widen q L (encode (binaryEmbed s) A (errors ρ a)) f) := by
  have h := Fintype.expect_equiv (split n m ρ hq)
    (fun x ↦ F (encode (binaryEmbed s) x.2 (f + fun j ↦ (offset hq s x.1 x.2 j:Q))))
    (fun y ↦ F (widen q y.2.2 (encode (binaryEmbed s) y.1 (errors ρ y.2.1)) f))
    (fun x ↦ congrArg F (widen_eq hq s x.1 x.2 f).symm)
  rw [avg_prod,avg_prod (X := Mask v)] at h
  simp only [avg_prod (X := Tickets m ρ)] at h
  exact h

/-! ## Two independent groups of columns in one batch for a fixed secret -/

theorem fixed (s : Bits n) (χ : ProbComp Q) (F : Raw → ProbComp Bool) :
    score (Tangent.Twin.fixed χ m s) F =
      𝔼 A : Mask q, yes (do
        let e ← ProbComp.sampleIID m χ
        F (encode (binaryEmbed s) A e)) := by
  change yes (Tangent.Twin.fixed χ m s >>= F) = _
  simp only [Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,uniform]
  symm
  exact Fintype.expect_equiv rows _ _ (fun _ ↦ rfl)

theorem tickets (s : Bits n) (r : ℕ) (F : Raw → ProbComp Bool) :
    score (Tangent.Twin.fixed (Draw q r) m s) F =
      𝔼 A : Mask q, 𝔼 a : Tickets m r, yes (F (encode (binaryEmbed s) A (errors r a))) := by
  rw [fixed]
  simp only [draw]

def take {l : ℕ} (j : Fin l → Fin m) (X : Raw) : BatchTranscript Q n l :=
  (fun i h ↦ X.1 i (j h),fun h ↦ X.2 (j h))

theorem take_encode {l : ℕ} (j : Fin l → Fin m)
    (s : Bits n) (A : Mask q) (a : Tickets m r) :
    take j (encode (binaryEmbed s) A (errors r a)) =
      encode (binaryEmbed s) (A ∘ j) (errors r (a ∘ j)) := rfl

theorem append_mean {X : Type} [Fintype X] (m c : ℕ) (F : (Fin (m+c) → X) → ℝ) :
    (𝔼 x, F x) = 𝔼 a, 𝔼 b, F (Fin.append a b) := by
  rw [← Fintype.expect_equiv (Fin.appendEquiv m c) (fun x ↦ F (Fin.append x.1 x.2)) F
    (fun _ ↦ rfl),avg_prod]

theorem blocks (s : Bits n) (r : ℕ) (F : Raw → Back q → ProbComp Bool) :
    score (Tangent.Twin.fixed (Draw q r) (m+c) s)
      (fun X ↦ F (take (Fin.castAdd c) X) (take (Fin.natAdd m) X)) =
      𝔼 A : Mask q, 𝔼 a : Tickets m r, 𝔼 C : Tail q, 𝔼 b : Tickets c r,
        yes (F (encode (binaryEmbed s) A (errors r a))
          (encode (binaryEmbed s) C (errors r b))) := by
  rw [tickets,append_mean m c]
  refine expect_congr rfl fun A _ ↦ ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun C _ ↦ ?_
  rw [append_mean m c]
  simp only [take_encode,Function.comp_def,Fin.append_left,Fin.append_right]

theorem uniform_blocks (F : Raw → Back q → ProbComp Bool) :
    score ($ᵗ (All q)) (fun X ↦ F (take (Fin.castAdd c) X) (take (Fin.natAdd m) X)) =
      𝔼 A, 𝔼 C, yes (F A C) := by
  change yes (($ᵗ (All q)) >>= fun X ↦ F (take (Fin.castAdd c) X) (take (Fin.natAdd m) X)) = _
  rw [uniform]
  have h := Fintype.expect_equiv (GSWQuadraticPreimage.splitEquiv Q n m c)
    (fun X ↦ yes (F (take (Fin.castAdd c) X) (take (Fin.natAdd m) X)))
    (fun p ↦ yes (F p.1 p.2)) (fun X ↦ rfl)
  rwa [avg_prod (X := Raw)] at h

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitLift
