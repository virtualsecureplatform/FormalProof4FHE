module
public import FormalProof4FHE.TFHE.PBSFrontierProfile
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Frontier
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q k K b e m u g : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => expr n (o::os) 0

structure Plan (k b e : ℕ) : Prop where
  low : 1 ≤ k
  space : k ≤ b-2
  supply : ∃ m, DoubleView.fits k e m
  room : b+4*e ≤ 2472

theorem plan42 : Plan 1912 2304 42 := ⟨by decide,by decide,⟨9,by decide⟩,by decide⟩
theorem plan52 : Plan 1876 2264 52 := ⟨by decide,by decide,⟨9,by decide⟩,by decide⟩
theorem plan55 : Plan 1865 2252 55 := ⟨by decide,by decide,⟨9,by decide⟩,by decide⟩

theorem rank (h : (graph n os).Nodup) (hf : fits G k b) (hc : Plan k b e)
    (hn : os.length ≤ 5517) :
    (P).real (Set.ofPred (Fiber.broke bits t os)) ≤
      (b-2:ℕ) * (1/2^e) + Leaf.balance os.length := by
  have he : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h,Chronology.graph_length]
  have hh : 0 ≤ Leaf.balance os.length := Parity.charge_nonneg _
  obtain ⟨m,hm⟩ := hc.supply
  refine Leaf.rank t bits rows os h (by positivity) ?_
  rw [←he]
  exact budget G hf hc.low hc.space (by omega) hm hc.room (FanIn.order os n) (he.trans_le hn)

theorem price (H : Hybrid.Budget d p q) (h : (graph n os).Nodup) (hf : fits G k b)
    (hc : Plan k b e) (hn : os.length ≤ 5517) :
    (F) os ≤ (b-2:ℕ) * (1/2^e) + Leaf.balance os.length + os.length*(1/2^p) :=
  (Forward.bound t d bits rows os H (rank bits t rows os h hf hc hn)).trans
    (add_le_add le_rfl (Hybrid.estimate_le H.finer _ _ (Hybrid.pairs_le os)))

theorem limit {r : ℚ} (H : Hybrid.Budget d p q) (hp : u ≤ p)
    (h : (graph n os).Nodup) (hf : fits G k b)
    (hc : Plan k b e) (hn : os.length ≤ g) (hg : g ≤ 5517)
    (hr : Leaf.bill g (b-2) e u ≤ r) : (F) os ≤ r := by
  have he := (Rat.cast_le (K := ℝ)).mpr hr
  unfold Leaf.bill at he
  push_cast at he
  have hu : (1:ℝ)/2^p ≤ 1/2^u :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hp)
  refine (price bits t d rows os H h hf hc (hn.trans hg)).trans ?_
  exact (add_le_add (add_le_add le_rfl (Leaf.monotone hn))
    (mul_le_mul (Nat.cast_le.mpr hn) hu (by positivity) (by positivity))).trans he
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
