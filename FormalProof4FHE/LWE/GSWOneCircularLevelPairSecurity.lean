import FormalProof4FHE.LWE.GSWOneCircularLevelRoundSecurity
import FormalProof4FHE.LWE.GSWOneCircularOnePairPhaseSecurity

/-! # From one approximate product to full stored security -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelPair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open IntervalCover (noise)
open FreeSet (aux)
open ActiveSet (Full)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate

open OnePairPhase (Cost change rekey route send table)
open LevelRound (hit rate)

section
variable (k z : ℕ)
local notation "b" => (width (FreeSet.index k) - z)
local notation "q" => modulus k
local notation "n" => Nat.choose (aux k) 2
local notation "D" => 2^(width (FreeSet.index k) - 2*z)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Z" => Triangle.signal («q» := modulus (FreeSet.index k)) (width (FreeSet.index k) - z)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

def target (i j : I) (s : Ks) : R := -((2:R)^b * binaryEmbed s i * binaryEmbed s j)

def Good (i j : I) (s : Ks) (Y : Row) :=
  (mag (Y.2 - binaryEmbed s ⬝ᵥ Y.1 - target k z i j s)).natAbs ≤ D/2

noncomputable def miss (i j : I) (U : Map) (s : Ks) (X : Tr) : ℝ :=
  if Good k z i j s (U X) then 0 else 1

noncomputable def error (i j : I) (U : Map) :=
  𝔼 s : Ks, expectation (trial s) (miss k z i j U s)

variable {i j : Fin (aux k)} (h : i < j)

theorem move (s : Ks) (c : Col) :
    target k z i j (rekey k (route h c) s) = Z s c := by
  have he : route h c i = (Half.pair c).1 ∧ route h c j = (Half.pair c).2 :=
    (send h (ChoiceTable.pair_lt c)).choose_spec
  obtain ⟨u,v,hu,rfl⟩ := Triangle.covers c
  rw [Half.pair_rank] at he
  rw [Triangle.signal_rank]
  simp only [target,binaryEmbed,rekey,Equiv.arrowCongr_apply,Function.comp_apply,
    Equiv.symm_symm,Equiv.refl_apply,he.1,he.2]

variable (U : IntervalTriangle.Table k →
  (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k)))

noncomputable def bad (s : Ks) (X : Tr) (c : Col) :=
  miss k z i j U (rekey k (route h c) s) (change k (route h c) X)

theorem point (s : Ks) (X : Tr) :
    1 ≤ hit k z s (table k h U X) + ∑ c, bad k z h U s X c := by
  have hn (c : Col) (_ : c ∈ Finset.univ) : 0 ≤ bad k z h U s X c := by
    unfold bad miss
    split <;> norm_num
  unfold LevelRound.hit
  split
  · exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  next ht =>
    unfold LevelRound.Near at ht
    push Not at ht
    obtain ⟨c,hc⟩ := ht
    rw [zero_add]
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ c))
    unfold bad miss
    split
    next hg =>
      rw [Good,move,← OnePairPhase.dot] at hg
      exact (hc.not_ge hg).elim
    exact le_rfl

theorem union :
    1 ≤ rate k z (table k h U) + (n:ℝ) * error k z i j U := by
  have hm (c : Col) :
      (𝔼 s : Ks, expectation (trial s) fun X ↦ bad k z h U s X c) = error k z i j U :=
    OnePairPhase.distribution k (route h c) (miss k z i j U)
  have hh (s : Ks) := UniversalShuffle.integrate (trial s) (point k z h U s)
  have he := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ hh s)
  simp only [expectation_const,expectation_add,OnePairPhase.exchange,Finset.expect_add_distrib,
    Finset.expect_sum_comm,hm,Finset.expect_const Finset.univ_nonempty,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he

def Enough (m : ℕ) :=
  ∃ (i j : I) (U : Map), i < j ∧ Cost k U m ∧ (n:ℝ) * error k z i j U ≤ 1/2

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P : Polynomial ℕ, ∀ᶠ i in atTop, Enough i (Query.depth c i) (P.eval i)

theorem programs (h : Programs) : LevelRound.Programs := by
  intro c
  obtain ⟨P,hp⟩ := h c
  refine ⟨OnePairPhase.size P,2,?_⟩
  filter_upwards [hp] with k hk
  obtain ⟨i,j,U,hi,hu,he⟩ := hk
  refine ⟨_,OnePairPhase.build k hi P hu,?_⟩
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  linarith [union k (Query.depth c k) hi U]

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelRound.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelPair
