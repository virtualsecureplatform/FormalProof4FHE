import FormalProof4FHE.LWE.GSWOneCircularScaledProductArithmetic

/-! # Public corrections for quadratic forms in the high product words -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ScaledProduct
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open VectorOnly (useRange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWQuadraticPreimageGSW
open PhaseContinuity (Near stable)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Correction (multiply mulCost)
open IntervalCover.Circuit.Gates.Accept (widen extendCost)

/-! ## Quadratic forms from all ordered pairs of ordinary mask columns -/

section

variable {p d E L : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "mag" a:arg => Int.natAbs (LatticeCrypto.centeredRepr a)
local notation "r" => Nat.choose d 2
local notation "C" => Fin (Nat.choose d 2)
local notation "J" => Fin (Nat.choose d 2) × Fin (Nat.choose d 2)
local notation "Mat" => Matrix (Fin d) (Fin (Nat.choose d 2)) (ZMod p)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "Plan" => Fin (Nat.choose d 2) →
  Fin (Nat.choose d 2) × Fin (Nat.choose d 2) → ZMod p
local notation "phase" s:arg t:arg => TableShift.phase s t

def quad (s : Bits d) (A : Mat) (j : J) : P :=
  form s (fun i ↦ A i j.1) (fun i ↦ A i j.2)

def body (Y : Tri) (j : J) : P := high (Y.2 j.1) (Y.2 j.2)

def mask (Y : Tri) (i : Fin d) (j : J) : P :=
  cross (fun a ↦ Y.1 a j.1) (fun a ↦ Y.1 a j.2) (Y.2 j.1) (Y.2 j.2) i

def changeBy (R : Plan) (Y : Tri) : Tri :=
  (of fun i c ↦ ∑ j, R c j * mask Y i j, fun c ↦ ∑ j, R c j * body Y j)

def transform (U : Tri → Tri) (R : Tri → Plan) (Y : Tri) : Tri :=
  U Y + changeBy (R Y) Y

def value (s : Bits d) (U : Tri) (R : Plan) (A : Mat) : Body :=
  phase s U - (fun c ↦ ∑ j, R c j * quad s A j)

omit [NeZero p] in
theorem weighted (s : Bits d) (R : Plan) (Y : Tri) (c : C) :
    (phase s (changeBy R Y)) c =
      ∑ j, R c j * diff s (body Y j) (fun i ↦ mask Y i j) := by
  simp only [TableShift.phase,changeBy,Pi.sub_apply,vecMul,dotProduct,of_apply,
    diff,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

omit [NeZero p] in
theorem residual (s : Bits d) (U : Tri → Tri) (R : Tri → Plan) (Y : Tri) (c : C) :
    (phase s (transform U R Y) - value s (U Y) (R Y) Y.1) c =
      ∑ j, R Y c j * (diff s (body Y j) (fun i ↦ mask Y i j) + quad s Y.1 j) := by
  have ha : phase s (transform U R Y) = phase s (U Y) + phase s (changeBy (R Y) Y) := by
    simp only [transform,TableShift.phase,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  rw [ha,value]
  simp only [Pi.sub_apply,Pi.add_apply,weighted,mul_add,Finset.sum_add_distrib]
  abel

def Short (R : Plan) (L : ℕ) := ∀ c j, mag (R c j) ≤ L

theorem error (s : Bits d) (U : Tri → Tri) (R : Tri → Plan)
    (hR : ∀ Y, Short (R Y) L) (A : Mat) (f : Body) (hf : ∀ i, mag (f i) ≤ E) (c : C) :
    let Y : Tri := (A, (bits s) ᵥ* A + f)
    mag ((phase s (transform U R Y) - value s (U Y) (R Y) A) c) ≤
      r^2 * (L * (d+2*E+2)^2) := by
  intro Y
  rw [show A = Y.1 from rfl,residual]
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine le_trans (b := ∑ _ : J, L * (d+2*E+2)^2) (Finset.sum_le_sum ?_)
    (by simp [sq])
  intro j _
  refine (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (hR Y c j) ?_)
  exact product s (fun i ↦ A i j.1) (fun i ↦ A i j.2) _ _ _ _ rfl rfl (hf j.1) (hf j.2)

end

/-! ## Computing the high product word with a Boolean circuit -/

section

variable {X : Type} {S : Signals X} {p w a b : ℕ} [NeZero p]

def upperCost (w a b : ℕ) :=
  mulCost (w*2) (extendCost w (w*2) a) (extendCost w (w*2) b)

theorem upper (hp : p = 2^w) {f g : X → ZMod p} (hf : Has S w f a) (hg : Has S w g b) :
    Has S w (fun x ↦ high (f x) (g x)) (upperCost w a b) := by
  have hd : p^(1+1) ∣ 2^(w*2) := by rw [hp,pow_mul]
  have he (x : X) : high (f x) (g x) = WordPacking.digit p 1
      (((f x).val : ZMod (2^(w*2))) * ((g x).val : ZMod (2^(w*2)))) := by
    rw [high_val,← Nat.cast_mul,WordPacking.natCast hd,pow_one]
  have hh := multiply rfl (widen hp hf (w*2)) (widen hp hg (w*2))
  rw [upperCost,← Nat.add_zero (mulCost _ _ _)]
  refine Builds.series hh (.wires ?_)
  rintro _ ⟨j,rfl⟩
  let i : Fin 2 := ⟨1,by decide⟩
  refine ⟨⟨j.val + w*i.val,WordPacking.position le_rfl i j⟩,?_⟩
  funext x
  simp only [he]
  exact WordPacking.pick_bit hp le_rfl _ i j

end

section

variable {p d E L : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "r" => Nat.choose d 2
local notation "C" => Fin (Nat.choose d 2)
local notation "J" => Fin (Nat.choose d 2) × Fin (Nat.choose d 2)
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "Plan" => Fin (Nat.choose d 2) →
  Fin (Nat.choose d 2) × Fin (Nat.choose d 2) → ZMod p

variable {w a : ℕ}

def Work (w d a : ℕ) :=
  let t := upperCost w 0 0
  (d+1) * d.choose 2 * w *
    (a + (d.choose 2)^2 * (mulCost w a (t+t+adder w) + adder w) + adder w)

theorem build (hp : p = 2^w) (U : Tri → Tri) (R : Tri → Plan)
    (hu : BatchSize (batch p d r w) w U a)
    (hr : ∀ c j, Has (batch p d r w) w (fun Y ↦ R Y c j) a) :
    Builds (batch p d r w) (pull (transform U R) (batch p d r w)) (Work w d a) := by
  have sum (c : C) (f : Tri → J → P) (hf : ∀ j, Has (batch p d r w) w (fun Y ↦ f Y j)
      (upperCost w 0 0 + upperCost w 0 0 + adder w)) :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hp _
      (fun j ↦ multiply hp (hr c j) (hf j)) Finset.univ
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,← sq] at sum
  refine bundle ⟨?_,?_⟩
  · intro i c
    refine plus hp (hu.mask i c) (sum c (fun Y ↦ mask Y i) ?_)
    exact fun j ↦ plus hp (upper hp (input.mask i j.1) (input.body j.2))
      (upper hp (input.body j.1) (input.mask i j.2))
  intro c
  refine plus hp (hu.body c) (sum c body ?_)
  intro j
  exact (upper hp (input.body j.1) (input.body j.2)).budget (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.ScaledProduct
