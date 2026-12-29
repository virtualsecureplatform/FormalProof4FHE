import FormalProof4FHE.LWE.GSWOneCircularPackingDegreeInterpolation

/-! # Sums with bounded dependence on pairs of secret positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackingDegree
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

open PairPacking (Packing Meets hit)
open CliquePacking (blockSize delta scoreGap pack)
open Interaction (Groups mean layer)

/-! ## Support on a different set of pairs for each summand -/

section
variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "W" => width k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Qs" u:arg => Fin u → Finset (Fin (dimension k))
local notation "modes" u:arg => Fin u → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Packs" u:arg => pack (dimension k) (blockSize k) (Fin u)
local notation "Pairs" => Finset (Fin (dimension k) × Fin (dimension k))

def Supported (V : Pairs) (F : Y → ℝ) :=
  ∀ A : Rows, (∀ p ∈ V, ¬ Meets A p) → ∀ v s, F (v + IntervalOrder.change k A s) = F v

def Expansion (r : ℕ) (F : Y → ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (V : J → Pairs) (G : J → Y → ℝ),
    (∀ j, (V j).card ≤ r ∧ Supported k (V j) (G j)) ∧ ∀ v, F v = ∑ j, G j v

theorem uses {V : Pairs} {F : Y → ℝ}
    (h : ∀ v w' : Y, (∀ p ∈ V, ∀ l : Fin W, p.1 ≠ p.2 → W-w ≤ l.val →
      v (levelRow k (p.1,p.2.succ) l) = w' (levelRow k (p.1,p.2.succ) l)) → F v = F w') :
    Supported k V F := by
  intro A ha v s
  refine h _ _ fun p hp l hn _ ↦ ?_
  erw [Pi.add_apply,add_eq_left]
  by_contra he
  obtain ⟨i,j,t,hi,hj,_,_,hc,_⟩ := IntervalOrder.support k he
  have hq := congrArg (NativeHints.address k) hc
  erw [NativeHints.address_pair,NativeHints.address_pair] at hq
  obtain ⟨hx,hy,_⟩ := Prod.mk.inj (Option.some.inj hq) |>.imp_right Prod.mk.inj
  exact ha p hp ⟨hx.symm ▸ hi,hy.symm ▸ hj,hn⟩

variable {u r t : ℕ}

theorem restrict {V : Pairs} {F : Y → ℝ} (hf : Supported k V F)
    (H : Qs u) (a : modes u) (S : Groups u) (v : Y) :
    F (delta k a H S + v) = F (delta k a H (S ∩ hit H V) + v) := by
  induction S using Finset.induction_on generalizing v with
  | empty => simp
  | @insert i S hi ih =>
    have he : delta k a H (insert i S) =
        IntervalOrder.change k (H i) (a i (H i)) + delta k a H S := Finset.sum_insert hi
    rw [he]
    by_cases hx : i ∈ hit H V
    · rw [Finset.insert_inter_of_mem hx]
      have ht : i ∉ S ∩ hit H V := fun h ↦ hi (Finset.mem_inter.mp h).1
      rw [show delta k a H (insert i (S ∩ hit H V)) =
        IntervalOrder.change k (H i) (a i (H i)) + delta k a H (S ∩ hit H V) from
        Finset.sum_insert ht,add_comm _ (delta k a H S),add_assoc,
          add_comm _ (delta k a H (S ∩ hit H V)),add_assoc]
      exact ih _
    rw [Finset.insert_inter_of_notMem hx,add_assoc,add_comm, hf _ (PairPacking.misses hx)]
    exact ih _

theorem in_packing {F : Y → ℝ} (hf : Expansion k r F)
    {H : Qs u} (hp : Packing H t) (a : modes u) (v : Y) :
    Degree r (fun S ↦ F (delta k a H S + v)) := by
  obtain ⟨J,hJ,V,G,hg,he⟩ := hf
  simp_rw [he]
  exact sum fun j ↦ depends ((PairPacking.hits hp (V j)).trans (hg j).1) _
    (fun S ↦ restrict k (hg j).2 H a S v)

noncomputable def profile (a : modes u) (F : Y → ℝ) (v : Y) (S : Groups u) :=
  𝔼 H ∈ Packs u, F (delta k a H S + v)

theorem polynomial {F : Y → ℝ} (hf : Expansion k r F)
    (a : modes u) (v : Y) : Degree r (profile k a F v) := by
  have he (S : Groups u) : profile k a F v S =
      𝔼 H : ↥(Packs u), F (delta k a H.val S + v) :=
    ActiveSet.subtype_mean (Packs u) fun H ↦ F (delta k a H S + v)
  simp_rw [show profile k a F v = _ from funext he]
  exact average fun H ↦ in_packing k hf (CliquePacking.mem.mp H.property) a v

end

/-! ## Interpolation with the signed gap on the genuine view -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "modes" u:arg => Fin u → Finset (Fin (dimension k)) → Bits (dimension k)

variable {u r b : ℕ} {ε δ : ℝ}

theorem origin (hs : CliquePacking.Fits k u) (a : modes u) (F : Y → ℝ) (v : Y) :
    profile k a F v ∅ = F v := by
  have hn := CliquePacking.supply k (J := Fin u) (by simpa using hs)
  simp only [profile,delta,Finset.sum_empty,zero_add,Finset.expect_const hn]

theorem samples (hs : CliquePacking.Fits k u) (hu : SparseSigns.Bound k b ε)
    (a : modes u) {D : offer} (hd : Mixture wire D b) (v : Y)
    (j : ℕ) (hj : 1 ≤ j) (hh : j ≤ u) :
    |mean (profile k a (scoreGap k D) v) j| ≤ ε := by
  rw [law]
  have hn : (layer u j).Nonempty := by
    rw [← Finset.card_pos,Interaction.count]
    exact Nat.choose_pos hh
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le hn fun S hS ↦ ?_)
  have hp : S.Nonempty := by
    rw [← Finset.card_pos,(Finset.mem_powersetCard.mp hS).2]
    exact hj
  refine (Finset.abs_expect_le _ _).trans ?_
  exact CliquePacking.joint k (by simpa using hs) hu a hp hd v

def Approximates (r : ℕ) (F : Y → ℝ) (δ : ℝ) :=
  ∃ G, Expansion k r G ∧ ∀ v, |F v - G v| ≤ δ

theorem near (hs : CliquePacking.Fits k u) (hn : (r+1)^2 ≤ u)
    {F : Y → ℝ} (hf : Approximates k r F δ) (a : modes u) (v : Y) :
    Near r (profile k a F v) δ := by
  obtain ⟨G,hG,he⟩ := hf
  obtain ⟨P,hp,he'⟩ := polynomial k hG a v
  refine ⟨P,hp,fun j hj ↦ ?_⟩
  have hj' := hj.trans hn
  have hl : (layer u j).Nonempty := by
    rw [← Finset.card_pos,Interaction.count]
    exact Nat.choose_pos hj'
  rw [← he' j hj',law,law,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le hl fun S _ ↦ ?_)
  rw [profile,profile,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  exact Finset.expect_le (CliquePacking.supply k (by simpa using hs)) (fun _ _ ↦ he _)

theorem finite (hs : CliquePacking.Fits k u) (hu : SparseSigns.Bound k b ε)
    (hn : (r+1)^2 ≤ u) (a : modes u) {D : offer} (hd : Mixture wire D b) (v : Y)
    (hp : Near r (profile k a (scoreGap k D) v) δ) :
    |scoreGap k D v| ≤ δ + (2*((r+1:ℕ):ℝ)) * (δ + ε) := by
  rw [← origin k hs a (scoreGap k D) v]
  exact recover _ hp (fun j hj hh ↦ samples k hs hu a hd v j hj (hh.trans hn))

theorem reference (D : offer) :
    |(adv) D - (|scoreGap k D 0|)| ≤ IntervalTriangle.baseline k D := by
  rw [CliquePacking.original]
  unfold advantage score
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact le_rfl

theorem comparison (hs : CliquePacking.Fits k u) (hu : SparseSigns.Bound k b ε)
    (hn : (r+1)^2 ≤ u) (a : modes u) {D : offer} (hd : Mixture wire D b) :
    |(adv) D - residual r (profile k a (scoreGap k D) 0)| ≤
      IntervalTriangle.baseline k D + (2*((r+1:ℕ):ℝ)) * ε := by
  have he := centered (profile k a (scoreGap k D) 0) hn
    (fun j hj hh ↦ samples k hs hu a hd 0 j hj (hh.trans hn))
  rw [origin k hs] at he
  exact (abs_sub_le _ _ _).trans (add_le_add (reference k D) he)

end

end FormalProof4FHE.LWE.GSWOneCircular.PackingDegree
