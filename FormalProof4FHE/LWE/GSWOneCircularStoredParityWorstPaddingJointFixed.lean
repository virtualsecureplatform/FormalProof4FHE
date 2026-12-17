import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointQueries

/-! # Common fixed vectors determine the exact guessing loss -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

local notation "K₂" => ZMod 2
local notation "RowIx" => Fin m × Edge k
local notation "PC" => Matrix (Fin m × Edge k) (Edge k) K₂
local notation "PM" => Matrix (Fin m × Edge k) (Fin N) K₂
local notation "PB" => (Fin m × Edge k) → K₂

def actParity (hk : 1 ≤ k) (C : Relations k) (v : ParityLabels k) : ParityLabels k :=
  fun j ↦ ∑ l, parityHom k hk (lower k (C j l)) * v l

theorem common_fixed (hk : 1 ≤ k) (C : Fin m → Relations k) (v : ParityLabels k) :
    jointMatrix k hk C *ᵥ v = 0 ↔ ∀ t, actParity k hk (C t) v = v := by
  have he (t : Fin m) (j : Edge k) :
      (jointMatrix k hk C *ᵥ v) (t,j) = v j - actParity k hk (C t) v j := by
    simp only [jointMatrix,Matrix.mulVec,Matrix.of_apply,dotProduct,sub_mul,ite_mul,one_mul,
      zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,actParity]
  constructor
  · intro h t
    funext j
    exact (sub_eq_zero.mp ((he t j).symm.trans (congrFun h (t,j)))).symm
  intro h
  funext ⟨t,j⟩
  rw [he,h,sub_self]
  rfl

theorem joint_le_image (hk : 1 ≤ k) (C : Fin m → Relations k) (t : Fin m) :
    Eigen.ambiguity (jointMatrix k hk C) ≤ imageCount k hk (C t) := by
  rw [Eigen.ambiguity_eq,imageCount]
  have hs {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
      (f : G →+ H) : rangeSize f = Nat.card f.range := Nat.card_eq_fintype_card.symm
  rw [hs]
  let u := parityImage k hk (C t)
  have h (v : ParityLabels k) (hv : jointMatrix k hk C *ᵥ v = 0) : v ∈ u.range := by
    refine ⟨bitLift k ∘ v,?_⟩
    refine Eq.trans ?_ ((common_fixed k hk C v).mp hv t)
    funext j
    simp only [u,parityImage,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_mul,
      Function.comp_apply,parity_lift,actParity]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (fun v ↦ (⟨v.val,h v.val v.property⟩ : u.range))
    (fun _ _ e ↦ Subtype.ext (congrArg (fun z : u.range ↦ z.val) e))

def links (g : Edge k → Edge k) : Relations k :=
  fun j l ↦ if l = g j then 1 else 0

theorem links_action (hk : 1 ≤ k) (g : Edge k → Edge k) (v : ParityLabels k) :
    actParity k hk (links k g) v = v ∘ g := by
  funext j
  simp [actParity,links,apply_ite (lower k),apply_ite (parityHom k hk),ite_mul]

def oneOrbit (g : Edge k → Edge k) (a : Edge k) :=
  ∀ j, ∃ n : ℕ, g^[n] a = j

theorem orbit_bound (hk : 1 ≤ k) (g : Edge k → Edge k) (a : Edge k) (hg : oneOrbit k g a) :
    Eigen.ambiguity (jointMatrix k hk (fun _ : Fin 1 ↦ links k g)) ≤ 2 := by
  let A := jointMatrix k hk (fun _ : Fin 1 ↦ links k g)
  let U := {v : ParityLabels k // A *ᵥ v = 0}
  have he (v : U) (j : Edge k) : v.val j = v.val a := by
    have h := (common_fixed k hk (fun _ : Fin 1 ↦ links k g) v.val).mp v.property 0
    rw [links_action] at h
    obtain ⟨n,rfl⟩ := hg j
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (congrFun h _).trans ih
  rw [Eigen.ambiguity_eq]
  refine le_trans ?_ (ZMod.card 2).le
  apply Fintype.card_le_of_injective (fun v : U ↦ v.val a)
  exact fun x y h ↦ Subtype.ext (funext fun j ↦ (he x j).trans (h.trans (he y j).symm))

theorem links_margin (hk : 1 ≤ k) (X : System k) (g : Edge k → Edge k) (b : ℕ) :
    marginFits k X (links k g) b ↔
      ∀ j, 2*(2*b+spread k ((X j).1 - (X (g j)).1)) < D := by
  have hm (j : Edge k) : mixMasks k X (links k g) j = (X j).1 - (X (g j)).1 := by
    funext i
    simp [mixMasks,mixRow,links,ite_mul]
  have hq : 2 ≤ D*D := by
    have ht : 1 < D := by
      rw [Disclosure.Selective.Counts.radix_size k hk]
      exact Nat.one_lt_two_pow (by unfold scale; omega)
    nlinarith
  have h₁ : (mag (1:T)).natAbs = 1 := by
    rw [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,
      ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega),min_eq_left (by omega)]
  have hl (j : Edge k) : loadRow k (links k g j) = 2 := by
    have hh (l : Edge k) :
        (mag (links k g j l)).natAbs = if l = g j then 1 else 0 := by
      unfold links
      split
      · exact h₁
      simp [LatticeCrypto.centeredRepr_eq_valMinAbs]
    simp [loadRow,hh]
  simp only [marginFits,hm,hl]

theorem permutation_image (hk : 1 ≤ k) (g : Equiv.Perm (Edge k)) :
    imageCount k hk (links k g) = 2^E₀ := by
  let u := parityImage k hk (links k g)
  have hu : Function.Surjective u := by
    intro v
    refine ⟨bitLift k ∘ (v ∘ g.symm),?_⟩
    have he : u (bitLift k ∘ (v ∘ g.symm)) = actParity k hk (links k g) (v ∘ g.symm) := by
      funext j
      simp only [u,parityImage,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_mul,
        Function.comp_apply,parity_lift,actParity]
    rw [he,links_action]
    funext j
    simp
  have ht {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
      (f : G →+ H) (hf : Function.Surjective f) : rangeSize f = Fintype.card H := by
    let e : f.range ≃ H := Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective,fun y ↦ ⟨⟨y,hf y⟩,rfl⟩⟩
    exact Fintype.card_congr e
  exact (ht u hu).trans (by simp [ParityLabels,ZMod.card])

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
