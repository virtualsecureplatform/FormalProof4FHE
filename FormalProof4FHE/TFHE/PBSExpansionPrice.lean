module
public import FormalProof4FHE.TFHE.PBSExpansionValue
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

variable (rows : RowLaws stock)
variable {p q k g m e : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits w d ps)
local notation "G" => List.toFinset (Chronology.graph n os)

theorem start (h : FanIn.fits k e m) : Leaf.startPrice k (k*(1/2^e)) := by
  intro s hs hc ρ _ _ v hv
  exact (FanIn.supply h s hs hc v hv).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))

theorem rank (ha : Leaf.accepts k n os) (hc : FanIn.fits k e m)
    (hn : os.length ≤ g) (hg : g ≤ 5517) :
    (P).real (Set.ofPred (Fiber.broke bits w os)) ≤
      k*(1/2^e) + Leaf.balance g := by
  have he : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup ha.1,Chronology.graph_length]
  refine le_trans ?_ (add_le_add (le_refl _) (Leaf.monotone hn))
  have hh : 0 ≤ Leaf.balance os.length := Parity.charge_nonneg _
  refine Leaf.rank w bits rows os ha.1 (by positivity) ?_
  rw [←he]
  exact Leaf.total G k (by positivity) (start hc) (FanIn.order os n)
    ha.2 (he.trans_le (hn.trans hg))

theorem incrementWith {c : ℝ} (H : Charge.Fee d c) {b : ℝ}
    (h : (P).real (Set.ofPred (Fiber.broke bits w (code T))) ≤ b) :
    (P).real (F (o::os)) ≤ (P).real (F os) + c + b := by
  have hn := nonempty T (positive os o n)
  cases hc : code T with
  | nil => rw [hc] at hn;contradiction
  | cons a l =>
    refine Rooted.transfer P (F (o::os)) (F os) (F l) (F (code T))
      (fun v hv => transfer bits w d os o v hv)
      (fun v hv => preceding bits w d os o a l hc v hv) ?_
    rw [hc] at h ⊢
    exact H.last bits w rows l a h

theorem increment (H : Hybrid.Budget d p q) {b : ℝ}
    (h : (P).real (Set.ofPred (Fiber.broke bits w (code T))) ≤ b) :
    (P).real (F (o::os)) ≤ (P).real (F os) + 1/2^p + b :=
  incrementWith bits w d os o rows (Charge.hybrid H) h

def compact (k g : ℕ) (t : Term n) :=
  (front t).card ≤ k ∧ (pool t).card ≤ g

def covers (n k g : ℕ) (os : List Op) :=
  ∀ i < os.length, compact k g (expr n os i)

theorem bound_failureWith {c : ℝ} (H : Charge.Fee d c) (hc : FanIn.fits k e m)
    (hn : covers n k g os) (hg : g ≤ 5517) :
    (P).real (F os) ≤ os.length * (c + (k*(1/2^e) + Leaf.balance g)) := by
  induction os with
  | nil => simp [Rooted.base bits w d rows]
  | cons o ps ih =>
    have hs := ih (fun i hi => hn (i+1) (Nat.succ_lt_succ hi))
    have h := hn 0 (Nat.zero_lt_succ _)
    have hm := fits _ (shape n (o::ps) 0).1 h.1
    have hx := rank bits w _ rows hm hc ((code_length _).trans_le h.2) hg
    refine (incrementWith bits w d ps o rows H hx).trans ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_assoc]
    exact add_le_add hs le_rfl

theorem bound_failure (H : Hybrid.Budget d p q) (hc : FanIn.fits k e m)
    (hn : covers n k g os) (hg : g ≤ 5517) :
    (P).real (F os) ≤ os.length * (1/2^p + (k*(1/2^e) + Leaf.balance g)) :=
  bound_failureWith bits w d os rows (Charge.hybrid H) hc hn hg
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
