import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountFrequent

/-! # Small phase periods and approximate cancellation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

open Correction.Affine.Digits
open Fragile (transport eraseMap leg signedPrefix possible plantedMass)
local notation "read" => unpack (native k) (publicSamples k)
local notation "j₀" => Swap.first k

variable {L : Type} (p : View k → L) (m : ℕ)

local notation "R" => ZMod (modulus k)
local notation "cap" => (narrowPrecision k + GSWOneCircular.weight k)
variable (t : L)

theorem quiet_zero : quiet k 0 := ⟨fun _ ↦ rfl,rfl,fun _ ↦ ⟨fun _ ↦ rfl,rfl⟩⟩

theorem quiet_add (U V : Batch k) (hu : quiet k U) (hv : quiet k V) : quiet k (U + V) := by
  simpa using quiet_sub k U _ hu (quiet_sub k 0 V (quiet_zero k) hv)

theorem holds_add {x y : Body k} (hx : holdsPrefix k f s p t x) (hy : holdsPrefix k f s p t y) :
    holdsPrefix k f s p t (x+y) := by
  obtain ⟨U,hu,h₁,ha⟩ := hx
  obtain ⟨V,hv,h₂,hb⟩ := hy
  refine ⟨U+V,quiet_add k U V hu hv,?_,?_⟩
  · rw [← h₁,← h₂,Prod.snd_add,Prod.fst_add,vecMul_add]
    abel
  intro v hp hf
  obtain ⟨h₃,h₄⟩ := ha v hp hf
  simpa only [moveView,unpack,readView_storeTranscript,add_assoc] using hb _ h₃ h₄

def periods (z : holdsPrefix k f s p t 0) : AddSubmonoid (Body k) where
  carrier := {x | holdsPrefix k f s p t x}
  zero_mem' := z
  add_mem' := holds_add k f s p t

def smallPeriod (j : Fin M) : Prop :=
  ∃ h : ℕ, 0 < h ∧ h ≤ cap+1 ∧ holdsPrefix k f s p t (Pi.single j (h : R))

theorem approximate_single (hz : holdsPrefix k f s p t 0)
    (j : Fin M) (x : R) (h : x ≠ 0 → smallPeriod k f s p t j) :
    ∃ d : R, (LatticeCrypto.centeredRepr d).natAbs ≤ cap ∧
      holdsPrefix k f s p t (Pi.single j (x-d)) := by
  by_cases he : x = 0
  · refine ⟨0,?_,by simpa [he] using hz⟩
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le ((narrowPrecision k + GSWOneCircular.weight k)))
  obtain ⟨a,ha,hb,hp⟩ := h he
  refine ⟨↑(x.val % a),(TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
    (by have := Nat.mod_lt x.val ha; omega),?_⟩
  have eq : x - (↑(x.val % a) : R) = (x.val / a) • (a : R) := by
    have hh := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div x.val a)
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at hh
    rw [nsmul_eq_mul,mul_comm]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hh.symm)
  rw [eq,Pi.single_smul]
  exact (periods k f s p t hz).nsmul_mem hp _

theorem approximate_sum (hz : holdsPrefix k f s p t 0)
    (w : Body k) (h : ∀ j, w j ≠ 0 → smallPeriod k f s p t j) :
    approxHolds k f s p t w := by
  choose d hd he using fun j ↦ approximate_single k f s p t hz j (w j) (h j)
  refine ⟨d,hd,?_⟩
  have hh : (∑ j, Pi.single j (w j - d j)) = w-d := by
    funext u
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hh]
  exact (periods k f s p t hz).sum_mem (fun j _ ↦ he j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
