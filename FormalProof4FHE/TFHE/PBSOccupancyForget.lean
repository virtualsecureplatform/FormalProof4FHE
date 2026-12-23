module
public import FormalProof4FHE.TFHE.PBSOccupancyProject
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Occupancy
open Double Triple.Dormant Hybrid
/-! A phase word or the rotation data suffice to test the current result. -/

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

def phaseWord (u : Frame) := readPhase (secret x.1.1) (ciphertext t x.1 u)

def incorrect (w : Word) :=
  ¬ Within w.val (encodeWord (bit V o)) (1/(d:ℝ))

theorem phase_tag :
    sufficientTag t d bits os o (phaseWord (n := n) t) (incorrect d bits os o) := by
  intro a u
  have hc : ((phaseWord t a u).val:ℤ) ≡
      Native.phase (secret a.1.1) (ciphertext t a.1 u) [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  exact not_congr (close_congr hc)

def drawn (u : Frame) := (x.1,u)

def wrong (v : Response.Fixed × Frame) :=
  ¬ Aggregate.close (secret v.1.1) d (ciphertext t v.1 v.2) (bit V o)

theorem drawn_tag : sufficientTag t d bits os o drawn (wrong t d bits os o) :=
  fun _ _ => Iff.rfl

theorem replace_switch (k : Secret) (R : RingTape) (r a b : RowWords) (u : Frame) :
    ciphertext t (k,R,blend r a) u = ciphertext t (k,R,blend r b) u := by
  let s := secret k
  let v := Merge.representative u.2
  let f := fun z => Triple.reference s v u.1 (keyErrors (blend r z)) t
  change extractCipher ((f a).state R stock.n) = extractCipher ((f b).state R stock.n)
  apply congrArg extractCipher
  refine state_congr R _ _ rfl
    ((pilot_cell s v u.1 _ t rfl).trans (pilot_cell s v u.1 _ t rfl).symm) ?_
  intro i old w
  have he : (f a).addr.mask = (f b).addr.mask :=
    (pilot_mask s v u.1 _).trans (pilot_mask s v u.1 _).symm
  refine (Direct.advance_eq (pilot s v) t (blend r a) (f a).addr (f b).addr he rfl i old w).trans ?_
  rfl

/-- Forget all primary inputs and all key-switch errors in the label.
The probabilities still integrate over their actual primitive draws. -/
def rotation (u : Frame) : Response.Fixed × Frame :=
  ((x.1.1,x.1.2.1,blend x.1.2.2 0),u)

theorem blend_self (r : RowWords) : blend r r = r := by
  funext i;cases i <;>rfl

theorem rotation_tag : sufficientTag t d bits os o rotation (wrong t d bits os o) := by
  intro a u
  have h := replace_switch t a.1.1 a.1.2.1 a.1.2.2 0 a.1.2.2 u
  rw [blend_self] at h
  change (¬Aggregate.close _ _ (ciphertext t (_,_,blend _ 0) u) _) ↔ _
  rw [h]
  rfl
end

section
open Merge (Frame)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (x : Hybrid.Base n)
local notation "V" => logic (Hybrid.source bits) os
local notation "P" => stockLaw rows (n+1)

local notation "S" => admit t d bits os o x
local notation "T" => screen t d bits os o x
local notation "Y" => current t bits os o x
local notation "Z" => report t bits os o x
local notation "M" => miss t d bits os o x

local notation "A" => Tilt.failure bits t d os
local notation "B" => Tilt.failure bits t d (o::os)
variable (p q r : ℕ)

variable {D : Type} [Fintype D] (g : Hybrid.Base n → Frame → D) (c : ℝ)
variable (m h : D → Prop)

local notation "α" => realMass t d bits rows os o g
local notation "β" => refMass t d bits rows os o g

variable {E : Type} [Fintype E] (f : Hybrid.Base n → Frame → E) (u : E → Prop)

theorem coarsening (k : E → D)
    (hg : ∀ x z, k (f x z) = g x z) (hu : ∀ y, m (k y) → u y) :
    discrepancy α β c m ≤ discrepancy (realMass t d bits rows os o f)
      (refMass t d bits rows os o f) c u := by
  let p := choose α β c m
  have he (x : Hybrid.Base n) : (p ∘ k) ∘ f x = p ∘ g x :=
    funext fun z => congrArg p (hg x z)
  rw [attained]
  refine le_trans ?_ (variational _ _ _ _ (p ∘ k) fun i hi => hu i hi.1)
  change valueOf α β c p ≤ _
  rw [evaluate,evaluate]
  simp only [he,le_refl]

def pool := discrepancy α β c m

theorem pool_nonneg : 0 ≤ pool t d bits rows os o g c m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_right _ _) (flag_nonneg _)

theorem pool_le (hg : sufficientTag t d bits os o g m) :
    pool t d bits rows os o g c m ≤ slice t d bits rows os o c :=
  data_processing t d bits rows os o g c m hg

theorem phase_rotation :
    pool t d bits rows os o (phaseWord t) c (incorrect d bits os o) ≤
      pool t d bits rows os o rotation c (wrong t d bits os o) := by
  refine coarsening t d bits rows os o _ _ _ _ _
    (fun w => readPhase (secret w.1.1) (ciphertext t w.1 w.2)) ?_ ?_
  · intro a z
    have h := replace_switch t a.1.1 a.1.2.1 a.1.2.2 0 a.1.2.2 z
    rw [blend_self] at h
    exact congrArg (readPhase _) h
  intro w
  have hc : ((readPhase (secret w.1.1) (ciphertext t w.1 w.2)).val:ℤ) ≡
      Native.phase (secret w.1.1) (ciphertext t w.1 w.2) [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  exact fun h' e => h' ((close_congr hc).mpr e)
end
end Circuit.Occupancy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
