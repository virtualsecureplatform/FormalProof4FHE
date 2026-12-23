import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitSupport

/-! # Certified short relations in a common record -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
variable (G : Algorithm k)

def certified (s : Secret k) (X : Batch k) : Prop :=
  X ∈ support (freshKey s) ∧ validVec k (table k X) (G (table k X)) ∧ result k G X = s

theorem planted_bits (s : Secret k) (X : Batch k) : bitsOf k (solution k X s) = s := by
  funext i
  cases hs : s i <;> simp [bitsOf,solution,binaryEmbed,hs,ZMod.neg_eq_self_mod_two]
  decide

set_option maxHeartbeats 1000000 in
theorem complete_certifies (f : Guess k) (s : Secret k) (X : Batch k)
    (hx : X ∈ support (freshKey s)) (hf : f (save X) = s) :
    certified k (complete k f) s X := by
  have he : complete k f (table k X) = solution k X s := by
    simp only [complete,read,extract_table,hf]
  unfold certified result
  rw [he]
  exact ⟨hx,planted k s X hx,planted_bits k s X⟩

def solved (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) := certified k G s (drawBatch k H C E s e)

noncomputable def witnesses (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) : Finset (Secret k) :=
  Finset.univ.filter fun s ↦ counts k C s = u ∧ solved k G H C E e s

theorem witness_iff (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) (s : Secret k) :
    s ∈ witnesses k G H C E e u ↔ counts k C s = u ∧
      certified k G s (variant k (setup k H C E e u) s) := by
  constructor
  · intro h
    obtain ⟨_,hc,hs⟩ := Finset.mem_filter.mp h
    subst u
    exact ⟨rfl,hs⟩
  rintro ⟨rfl,hs⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hs⟩

theorem distinct (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :
    Set.InjOn (fun s ↦ table k (variant k (setup k H C E e u) s))
      (witnesses k G H C E e u) := by
  intro s hs t ht h
  have a := ((witness_iff k G H C E e u s).mp hs).2.2.2
  have b := ((witness_iff k G H C E e u t).mp ht).2.2.2
  unfold result at a b
  dsimp only at h
  rw [h] at a
  exact a.symm.trans b

noncomputable def solveRate (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) :=
  expectation secrets fun s ↦ if solved k G H C E e s then (1:ℝ) else 0

noncomputable def mass (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) :=
  expectation secrets fun s ↦ if solved k G H C E e s ∧
    threshold k < (witnesses k G H C E e (counts k C s)).card then (1:ℝ) else 0

theorem mass_le (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) : mass k G H C E e ≤ hit k (reader k G) C (base k H C E e) := by
  apply Span.mono_E
  intro s
  split
  next h =>
    have hp := (points_iff k G H C E e (counts k C s) s).mpr ⟨rfl,h.1.2.2⟩
    have hm : marked k (reader k G) C (base k H C E e) s := (Finset.mem_filter.mp hp).2.2
    rw [ite_eq_left hm]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
