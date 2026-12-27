import FormalProof4FHE.LWE.GSWOneCircularSharedErrorsInterval
import FormalProof4FHE.LWE.GSWOneCircularNativePublicSwitch
import FormalProof4FHE.LWE.GSWOneCircularNativeAuxMain

/-! # One fresh key and many ordinary zero keys for the same stored transcript -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SimultaneousKeys
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)
open HelperEntropy (modulus_split expand perturb compressed padding)
open NativePublic (offset rowMask row_phase)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## A translation with two prescribed phases -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "orig" => fixedRealView (p := pub) (native k) (fresh k)

local notation "sig" => StoredParity.signal (native k) (publicSamples k)

def delta (s : Ks) (p : Fin N) : Y := if s p then -(sig s) else sig s

def shift (s : Ks) (p : Fin N) : Obs := offset p (!(s p)) (delta k s p)

theorem source (s : Ks) (p : Fin N) :
    (shift k s p).2 = binaryEmbed s ᵥ* (shift k s p).1 + sig s := by
  cases hp : s p <;> simp [shift,NativePublic.offset,delta,hp,row_phase]

theorem target (s t : Ks) (p : Fin N) (h : t p ≠ s p) :
    (shift k s p).2 = binaryEmbed t ᵥ* (shift k s p).1 := by
  cases hs : s p <;> cases ht : t p <;> simp [hs,ht,shift,NativePublic.offset,row_phase] at *

theorem add_source (s : Ks) (p : Fin N) (A : Mask) (e : Y) :
    (A,binaryEmbed s ᵥ* A + e) + shift k s p =
      (A + (shift k s p).1,binaryEmbed s ᵥ* (A + (shift k s p).1) + sig s + e) := by
  refine Prod.ext rfl ?_
  change binaryEmbed s ᵥ* A + e + (shift k s p).2 = _
  rw [source]
  simp only [vecMul_add]
  abel

theorem translated_real (s : Ks) (p : Fin N) :
    evalDist (NativeHints.translated k s (shift k s p)) =
      evalDist (save <$> orig s) := by
  simp only [NativeHints.translated,Tangent.Twin.fixed,fixedRealView,
    GSWBinaryRandomization.realView,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross (Equiv.addRight (shift k s p).1)
    (Equiv.addRight (shift k s p).1).bijective]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun e ↦ ?_
  rw [add_source]
  rfl

end

/-! ## Witnesses for the original stored batch and an ordinary zero batch -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "idx" => atRoot k
local notation "m" => count (atRoot k) + count (atRoot k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "orig" => fixedRealView (p := pub) (native k) (fresh k)
local notation "nullKey" => Tangent.Twin.fixed (fresh k) (count k)

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "Toss" => Recycle.Coins (count (atRoot k) + count (atRoot k)) (count k)
local notation "Err" => Matrix (Fin N) (Fin (m)) (ZMod (modulus (atRoot k)))
local notation "ErrLaw" => matrixErrorSampler N (m) (narrow (atRoot k))

def valid (s : Ks) (X : O) := X ∈ support (save <$> orig s)

def ordinary (t : Ks) (X : O) := X ∈ support (save <$> nullKey t)

def Many (s : Ks) (p : Fin N) (X : O) : Prop :=
  valid k s X ∧ ∃ T : Finset (Ks), 2^ProjectionFibers.depth k ≤ T.card ∧
    ∀ t ∈ T, t p ≠ s p ∧ ordinary k t X

theorem valid_of (s : Ks) (A : Mask) (e : Y) (he : e ∈ support Noise) :
    valid k s (save (A,binaryEmbed s ᵥ* A + sig s + e)) := by
  unfold valid
  rw [support_map]
  refine ⟨_,?_,rfl⟩
  simp only [fixedRealView,GSWBinaryRandomization.realView,support_bind,Set.mem_iUnion,
    support_pure,Set.mem_singleton_iff]
  exact ⟨A,by simp,e,he,rfl⟩

theorem ordinary_of (t : Ks) (A : Mask) (e : Y) (he : e ∈ support Noise) :
    ordinary k t (save (A,binaryEmbed t ᵥ* A + e)) := by
  unfold ordinary
  rw [support_map]
  refine ⟨_,?_,rfl⟩
  simp only [Tangent.Twin.fixed,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff]
  exact ⟨A,by simp,e,he,rfl⟩

theorem small (hk : idx ≤ k) (c : Low) (h : Toss) (E : Err) (hE : E ∈ support ErrLaw)
    (s : Ks) (j : Fin M) :
    (mag (perturb (modulus_split k hk) c h E s j)).natAbs ≤ displacement k := by
  refine HelperEntropy.perturb_bound _ _ _ _ (narrowPrecision idx) ?_ s j
  intro i u
  unfold matrixErrorSampler at hE
  rw [support_map] at hE
  obtain ⟨x,hx,rfl⟩ := hE
  exact narrow_support_bound idx _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ x hx i) u)

end

/-! ## Simultaneous openings of the complete translated batch -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Y" => Affine.Body k
local notation "idx" => atRoot k
local notation "m" => count (atRoot k) + count (atRoot k)
local notation "Pmat" => HelperEntropy.Projection k

local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "Toss" => Recycle.Coins (count (atRoot k) + count (atRoot k)) (count k)
local notation "Err" => Matrix (Fin N) (Fin (m)) (ZMod (modulus (atRoot k)))
local notation "ErrLaw" => matrixErrorSampler N (m) (narrow (atRoot k))
local notation "Safe" => SharedErrors.Robust (wideRadius k) (retries k) (displacement k)

def raw (hk : idx ≤ k) (C : Pmat) (c : Low) (h : Toss) (H : Base k)
    (E : Err) (e : Y) (s : Ks) : Obs :=
  (expand (modulus k) c h (C * H + E),
    compressed (modulus_split k hk) h H (binaryEmbed s ᵥ* C) + e)

theorem realize (hk : idx ≤ k) (C : Pmat) (c : Low) (h : Toss) (H : Base k)
    (E : Err) (e : Y) (s : Ks) :
    raw k hk C c h H E e s =
      (expand (modulus k) c h (C * H + E),
       binaryEmbed s ᵥ* expand (modulus k) c h (C * H + E) +
       (e - perturb (modulus_split k hk) c h E s)) := by
  rw [raw,HelperEntropy.factor (modulus_split k hk)]
  congr 1
  abel

theorem realize_zero (hk : idx ≤ k) (C : Pmat) (c : Low) (h : Toss) (H : Base k)
    (E : Err) (e : Y) (s t : Ks) (p : Fin N) (ht : t p ≠ s p)
    (htC : binaryEmbed t ᵥ* C = binaryEmbed s ᵥ* C) :
    raw k hk C c h H E e s + shift k s p =
      (expand (modulus k) c h (C * H + E) + (shift k s p).1,
       binaryEmbed t ᵥ* (expand (modulus k) c h (C * H + E) + (shift k s p).1) +
       (e - perturb (modulus_split k hk) c h E t)) := by
  have hh : raw k hk C c h H E e s = raw k hk C c h H E e t := by rw [raw,raw,htC]
  rw [hh,realize]
  refine Prod.ext rfl ?_
  simp only [Prod.snd_add,vecMul_add,target k s t p ht]
  abel

theorem common (hk : idx ≤ k) (C : Pmat) (c : Low) (h : Toss) (H : Base k)
    (E : Err) (hE : E ∈ support ErrLaw) (e : Y) (he : Safe e)
    (s : Ks) (p : Fin N)
    (hC : 2^ProjectionFibers.depth k ≤ (ProjectionFibers.pool k s p C).card) :
    Many k s p (save (raw k hk C c h H E e s + shift k s p)) := by
  refine ⟨?_,ProjectionFibers.pool k s p C,hC,?_⟩
  · rw [realize,add_source]
    exact valid_of k s _ _ (he _ (small k hk c h E hE s))
  intro t ht
  obtain ⟨htp,htC⟩ := (ProjectionFibers.member k s t p C).mp ht
  refine ⟨htp,?_⟩
  rw [realize_zero k hk C c h H E e s t p htp htC]
  exact ordinary_of k t _ _ (he _ (small k hk c h E hE t))

end

end FormalProof4FHE.LWE.GSWOneCircular.SimultaneousKeys
