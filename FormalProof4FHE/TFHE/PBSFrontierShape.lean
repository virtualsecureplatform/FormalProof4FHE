module
public import FormalProof4FHE.TFHE.PBSFrontierLengths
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

/-- A comparison budget for a single requested output. -/
structure Price where
  start : ℕ
  room : ℕ
  exponent : ℕ
  length : ℕ

def Price.ok (a : Price) :=
  Plan a.start a.room a.exponent ∧ a.length ≤ 5517

def Price.fee (a : Price) : ℚ :=
  ((a.room - 2 : ℕ):ℚ) * (1/2^a.exponent) +
    209/28*(2^40*(181/209)^(5516-(a.length-1)))

def Price.passes (a : Price) (n : ℕ) (ps : List Op) :=
  ps.length ≤ a.length ∧ fits (graph n ps).toFinset a.start a.room

instance decidablePass (a : Price) : Decidable (a.passes n os) := by
  unfold Price.passes;infer_instance

theorem pay {a : Price} (ha : a.ok) (h : (graph n os).Nodup) (hs : a.passes n os) :
    (P).real (Set.ofPred (Fiber.broke bits t os)) ≤ a.fee := by
  have hx := rank bits t rows os h hs.2 ha.1 (hs.1.trans ha.2)
  unfold Price.fee
  push_cast
  exact hx.trans (add_le_add le_rfl (Leaf.monotone hs.1))

def Price.permuted (a : Price) (n : ℕ) (ps : List Op) :=
  ps.length ≤ a.length ∧ ∃ σ : Equiv.Perm (Fin (n+1)),
    Balanced.covered (Relabel.image σ (graph n ps).toFinset) a.start (a.room-2) a.room

theorem reorder {a : Price} (ha : a.ok) (h : (graph n os).Nodup)
    (hs : a.permuted n os) :
    (P).real (Set.ofPred (Fiber.broke bits t os)) ≤ a.fee := by
  obtain ⟨hn,σ,hp⟩ := hs
  have hl : (Relabel.image σ G).card ≤ a.length :=
    Finset.card_image_le.trans ((List.toFinset_card_le _).trans
      ((Chronology.graph_length _ _).trans_le hn))
  have hz : 0 ≤ Leaf.balance a.length := Parity.charge_nonneg _
  obtain ⟨m,hm⟩ := ha.1.supply
  unfold Price.fee
  push_cast
  refine Relabel.rank σ t bits rows _ h (add_nonneg (by positivity) hz) ?_
  intro ρ _ _ v hv
  exact (Balanced.total _ ha.1.low ha.1.space hm ha.1.room
    (Relabel.sorted _ _) hp (hl.trans ha.2) v hv).trans (Balanced.last hl)

def Price.accepts (a : Price) (n : ℕ) (ps : List Op) := a.passes n ps ∨ a.permuted n ps

theorem accepted {a : Price} (ha : a.ok) (h : (graph n os).Nodup) (hs : a.accepts n os) :
    (P).real (Set.ofPred (Fiber.broke bits t os)) ≤ a.fee :=
  hs.elim (pay bits t rows os ha h) (reorder bits t rows os ha h)

/-- Two schedules for the same gate, one preserving the ancestor order
and one grouping the early parts of its expression. -/
def someOrder (a : Price) (n : ℕ) (ps : List Op) :=
  a.accepts n (Cone.slice n ps [0]).code ∨ a.accepts n (Expansion.code (expr n ps 0))

theorem step {a : Price} {c : ℝ} (H : Charge.Fee d c)
    (ha : a.ok) (hs : someOrder a n (o::os)) :
    (F) (o::os) ≤ (F) os + c + a.fee := by
  rcases hs with hs | hs
  · have hc := (Rooted.properties n (o::os) [0]).1.2.1
    have hh := accepted bits t rows C ha hc hs
    exact Rooted.incrementWith bits t d rows os o H (measureReal_nonneg.trans hh) hh
  have he := Expansion.nodup T (shape n (o::os) 0).1
  exact Expansion.incrementWith bits t d os o rows H
    (accepted bits t rows _ ha he hs)

theorem cheap {a : Price} {c : ℝ} (H : Charge.Fee d c)
    (ha : a.ok) (hs : someOrder a n (o::os)) (hb : c + a.fee ≤ (1:ℝ)/2^u) :
    (F) (o::os) ≤ (F) os + 1/2^u := by
  refine (step bits t d rows os o H ha hs).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl hb
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
