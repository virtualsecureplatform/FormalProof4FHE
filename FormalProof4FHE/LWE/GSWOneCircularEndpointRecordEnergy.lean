import FormalProof4FHE.LWE.GSWOneCircularEndpointRecordSplit

/-! # Controlling the projected coefficient by endpoint records -/

open Matrix Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.EndpointRecord

open MarkedCells (Pairs)
open BlockChoice (support Draw)
open WalkLocal (Restricted Bounded Agrees)

open GSWSelfKey Prediction
open NativeDiagonal (probe)
open PairRecord (active coef links trim Stable)

open OmittedSites (short)

/-! ## Local queries after specifying the active endpoints -/

section
variable {n r b : ℕ} [NeZero r] [NeZero b] (e : Fin r × Fin b ↪ Fin n)
local notation "Places" => Finset (Fin r)
local notation "Place" => Fin r
local notation "X" => Draw r b
local notation "Dom" => Draw r b × Bits n

open RecordEnergy (Fits form packet Knows)
variable {J : Type} [Fintype J] (key : Draw r b → Bits n) (tag : Draw r b → J)
    (G : Draw r b × Bits n → Pairs n → Pairs n) (f : Draw r b × Bits n → Pairs n → ℝ)

noncomputable def factor (d : ℕ) (U : Places) (p : Dom) :=
  weight e p.1 (G p) (f p) d U

def relation (U : Places) (p : Dom) := missing e p.1 (G p) U

theorem unit (hu : ∀ p T, |f p T| ≤ 1) (d : ℕ) (U : Places) (p : Dom) :
    |factor e G f d U p| ≤ 1 := by
  simp only [factor,weight]
  split
  · exact hu _ _
  norm_num

omit [Fintype J] in
theorem coincides {U V : Places} {d : ℕ} (hG : Knows tag G) (hf : Knows tag f)
    {w : Dom → ℝ} (hw : WalkLocal.Local (relation e G U) V w)
    (i j : X) (he : packet (U ∪ V) ∅ e tag i = packet (U ∪ V) ∅ e tag j)
    (z : Bits n) :
    factor e G f d U (i,z) * w (i,z) = factor e G f d U (j,z) * w (j,z) := by
  simp only [packet,Prod.mk.injEq] at he
  have hh (u : Place) (hu : u ∈ U ∪ V) : i u = j u := congrFun he.2.1 ⟨u,hu⟩
  have hs := same e i j U (fun u hu ↦ hh u (Finset.mem_union_left _ hu))
  have hg := hG i j he.1 z
  have hm := hf i j he.1 z
  have ha : Agrees (relation e G U) V (i,z) (j,z) := by
    intro a ha b hb
    simp only [relation,missing,PairRecord.relation,hg,hs,
      hh a (Finset.mem_union_right _ ha),hh b (Finset.mem_union_right _ hb)]
  simp only [factor,weight,hs,hg,hm,hw.2 _ _ ha]

theorem restricted {c k d : ℕ} (a : X → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hi : Function.Injective key) (hG : Knows tag G) (hf : Knows tag f)
    (hu : ∀ p T, |f p T| ≤ 1)
    (hs : Fits k r b (2*d+c) (Fintype.card J)) (U : Places) (hU : U.card ≤ 2*d) :
    Restricted (PairRecord.weighted (form key a) (factor e G f d U))
      (relation e G U) c ((1/2:ℝ)^k) := by
  intro V w hc hw
  have hv := (Finset.card_union_le U V).trans (Nat.add_le_add hU hc)
  refine RecordEnergy.select key k a ha (fun p ↦ factor e G f d U p * w p)
    ?_ (packet (U ∪ V) ∅ e tag) hi (coincides e tag G f hG hf hw) (RecordEnergy.card hs hv)
  intro p
  rw [abs_mul]
  exact (mul_le_mul (unit e G f hu d U p) (hw.1 p) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

end

/-! ## A Walsh coefficient bound charged to sets of endpoints -/

section
variable {n r b : ℕ} [NeZero r] [NeZero b] (e : Fin r × Fin b ↪ Fin n)
local notation "Places" => Finset (Fin r)
local notation "Dom" => Draw r b × Bits n
local notation "all" => (Finset.univ : Finset (Fin r))

open RecordEnergy (Fits form packet Knows)
variable {J : Type} [Fintype J] (key : Draw r b → Bits n) (tag : Draw r b → J)
    (G : Draw r b × Bits n → Pairs n → Pairs n) (f : Draw r b × Bits n → Pairs n → ℝ)

theorem diagonal {d c t : ℕ}
    (hi : Function.Injective key) (hG : Knows tag G) (hf : Knows tag f)
    (hu : ∀ p T, |f p T| ≤ 1) (hst : ∀ p, Stable (G p) (f p))
    (hs : Fits (42*t) r b (2*d+c) (Fintype.card J))
    (ht : 0 < t) (hr : 16777216*t ≤ r) (hc : r ≤ c+7*t)
    (hn : (short all (2*d)).card ≤ 2^t) :
    (𝔼 i, |probe (key i) (fun z ↦
      trim d (active (support e i)) (G (i,z)) (f (i,z)))|) ≤ (1/2:ℝ)^t := by
  let F (p : Dom) := trim d (active (support e p.1)) (G p) (f p)
  obtain ⟨a,ha,he⟩ := RecordEnergy.dual key F
  refine he.le.trans ((le_abs_self _).trans ?_)
  let Z (U : Places) (p : Dom) := factor e G f d U p *
    (if PairWalk.empty (relation e G U p) then 1 else 0)
  let S := short all (2*d)
  have hz : F = ∑ U ∈ S, Z U := by
    funext p
    rw [Finset.sum_apply]
    exact split_test e p.1 _ _ (hst p) d
  rw [hz,map_sum]
  have hj : ∀ U ∈ S, |form key a (Z U)| ≤ (1/2:ℝ)^(2*t) := by
    intro U hU
    have hd := restricted e key tag G f a ha hi hG hf hu hs U (OmittedSites.mem.mp hU).2
    exact OmittedSites.pairs (PairRecord.unit (RecordEnergy.bounded key a ha)
      (unit e G f hu d U)) ht hr hc hd
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hj)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hp : (S.card:ℝ) ≤ 2^t := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    (OmittedSites.scaled (show t+t ≤ 2*t by omega))

end

end FormalProof4FHE.LWE.GSWOneCircular.EndpointRecord
