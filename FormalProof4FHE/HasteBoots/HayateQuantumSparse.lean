module
public import FormalProof4FHE.HasteBoots.HayateQuantumOpening

@[expose] public section
/-!
# Quantum soundness of sparse batching through the scalar WHIR statement

Both stages use the same adversary and a single ideal oracle on disjoint
round domains. The proof commits to a request packet and two DEEP replies.
No intermediate state or verifier challenge needs to appear in it.
The residual events are accepted proofs whose prefixes fail to bind the
local tests, or whose final scalar WHIR statement is false.
-/
namespace FormalProof4FHE.HasteBoots.HayateQuantumSparse

open HayateReplay HayateFiatShamir Quantum MeasureTheory
open HayateQuantumBatchFold (Packet State Test algebraCost)
open HayateQuantumOpening (Opening Mode Local tailCost)
open scoped Classical ENNReal
noncomputable section

variable {E X U : Type} [Field E] {d s m r q w : ℕ}

abbrev Domain (X U : Type) (mode : Mode) (d r : ℕ) :=
  (Fin (d+2) × X) ⊕ (Fin (mode.rounds r) × U)

structure Format (X U E : Type) (mode : Mode) (d s m r q w : ℕ) where
  encode : Fin (d+2) → State E d s m r q w → X
  row : Fin (mode.rounds r) → Opening E r → U
  decode : Fin (d+2) → X → Test E m q w
  decodeRow : Fin (mode.rounds r) → U → Local E r

structure Submission (E : Type) (d s m r q w : ℕ) where
  packet : Packet E d s m r q w
  reply : (Fin r → E) × (Fin r → E)

variable {mode : Mode} (fmt : Format X U E mode d s m r q w)

namespace Format
variable (f : Domain X U mode d r → E) (p : Submission E d s m r q w)

def core := HayateQuantumBatchFold.result fmt.encode (f ∘ Sum.inl) p.packet

def start := HayateQuantumOpening.start (fmt.core f p) p.reply

def finalState := (HayateQuantumOpening.verifier mode fmt.row).run (f ∘ Sum.inr)
  (fmt.start f p) (mode.rounds r)

def linked : Prop :=
  HayateQuantumBatchFold.boundPrefix fmt.encode fmt.decode (f ∘ Sum.inl) p.packet ∧
  (HayateQuantumOpening.verifier mode fmt.row).linked (HayateQuantumOpening.mark mode)
    fmt.decodeRow (f ∘ Sum.inr) (fmt.start f p)

theorem finalShape :
    let b := fmt.finalState f p
    b.rows = p.packet.rows ∧ b.xs.length = d ∧ b.opened = p.packet.opened ∧ b.reply = p.reply := by
  have ⟨hp,hx⟩ := HayateQuantumBatchFold.result_shape fmt.encode (f ∘ Sum.inl) p.packet
  have ⟨h₁,h₂,h₃,h₄⟩ := HayateQuantumOpening.fixed_data mode fmt.row (f ∘ Sum.inr)
    (fmt.start f p) (mode.rounds r)
  exact ⟨h₁.trans (congrArg Packet.rows hp), (congrArg List.length h₂).trans hx,
    h₃.trans (congrArg Packet.opened hp), h₄⟩

end Format


section Quantum
variable [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
    [Fintype U] [DecidableEq U]
    {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec (Domain X U mode d r) E) W A)
    (ρ : SubState A)
    (submit : (Σ B, W B) → Submission E d s m r q w)

def batchLoss (f : Domain X U mode d r → E) (b : Σ B, W B) : Prop :=
  HayateQuantumBatchFold.linkedFailure fmt.encode fmt.decode
    (fun leaf => (submit leaf).packet) (f ∘ Sum.inl) b

def openingLoss (f : Domain X U mode d r → E) (b : Σ B, W B) : Prop :=
  HayateQuantumOpening.active mode 0 (fmt.start f (submit b)) ∧
  (fmt.finalState f (submit b)).valid mode ∧
  (HayateQuantumOpening.verifier mode fmt.row).linked (HayateQuantumOpening.mark mode)
    fmt.decodeRow (f ∘ Sum.inr) (fmt.start f (submit b))

theorem algebra {t Q : ℕ} (ht : adv.IsTotalQueryBound t) (hQ : adv.IsPointBound Q)
    (small : q*w + m + 2*d < Fintype.card E) (rows : mode.degree r < Fintype.card E) :
    success I adv ρ (batchLoss fmt submit) + success I adv ρ (openingLoss fmt submit) ≤
      algebraCost d m q w (Fintype.card E) t Q + tailCost mode r (Fintype.card E) t Q := by
  refine add_le_add (HayateQuantumBatchFold.linked_bound_in fmt.encode fmt.decode I ρ
    (fun b => (submit b).packet) adv Sum.inl Sum.inl_injective ht hQ small) ?_
  apply HayateQuantumOpening.linked_bound_in I adv ρ mode fmt.row fmt.decodeRow
    Sum.inr Sum.inr_injective (fun f b => fmt.start f (submit b)) _ ht hQ rows
  intro f g hg
  have hfg : f ∘ Sum.inl = g ∘ Sum.inl := by
    funext z
    apply hg
    rintro ⟨_,h⟩
    cases h
  simp only [Format.start, Format.core, hfg]

variable (accept : (Domain X U mode d r → E) → (Σ B, W B) → Prop)

def bindingLoss (f : Domain X U mode d r → E) (b : Σ B, W B) : Prop :=
  accept f b ∧ ¬fmt.linked f (submit b)

def scalarLoss (f : Domain X U mode d r → E) (b : Σ B, W B) : Prop :=
  accept f b ∧ ¬(fmt.finalState f (submit b)).valid mode

theorem sound {t Q : ℕ} (ht : adv.IsTotalQueryBound t) (hQ : adv.IsPointBound Q)
    (small : q*w + m + 2*d < Fintype.card E) (rows : mode.degree r < Fintype.card E)
    (checked : ∀ f b, accept f b → (fmt.core f (submit b)).check) :
    success I adv ρ (fun f b => accept f b ∧ (submit b).packet.falseClaim) ≤
      (algebraCost d m q w (Fintype.card E) t Q + tailCost mode r (Fintype.card E) t Q) +
      (success I adv ρ (bindingLoss fmt submit accept) +
        success I adv ρ (scalarLoss fmt submit accept)) := by
  let left := fun f b => batchLoss fmt submit f b ∨ openingLoss fmt submit f b
  let right := fun f b => bindingLoss fmt submit accept f b ∨ scalarLoss fmt submit accept f b
  refine le_trans (split_success I adv ρ _ left right ?_) ?_
  · intro f b h
    by_cases hl : fmt.linked f (submit b)
    · by_cases hs : (fmt.finalState f (submit b)).valid mode
      · by_cases ho : (fmt.core f (submit b)).correct
        · exact Or.inl (Or.inl ⟨h.2, checked f b h.1, ho, hl.1⟩)
        · exact Or.inl (Or.inr ⟨HayateQuantumOpening.initial _ _ _ ho, hs, hl.2⟩)
      · exact Or.inr (Or.inr ⟨h.1, hs⟩)
    · exact Or.inr (Or.inl ⟨h.1,hl⟩)
  · exact add_le_add ((split_success I adv ρ left _ _ (fun _ _ h => h)).trans
      (algebra fmt I adv ρ submit ht hQ small rows))
      (split_success I adv ρ right _ _ (fun _ _ h => h))

end Quantum


/-- With six Goldilocks coordinates, even the sequential row bound fits
    into the small algebraic part of the error budget. This charge is for
    one sparse opening, before either of the two residual events. -/
theorem pq128_cost (mode : Mode) {d m r q w t Q : ℕ} (hd : d ≤ 18)
    (hm : m ≤ 320 * 1024 + 96) (hr : r ≤ 320 * 1024 + 96)
    (hq : q ≤ 2^64) (hw : w ≤ 8) (ht : t ≤ 2^64) (hQ : Q ≤ 2^64) :
    algebraCost d m q w (Fintype.card HayateGoldSix.K) t Q +
      tailCost mode r (Fintype.card HayateGoldSix.K) t Q ≤
        ENNReal.ofReal (1 / (2^184 : ℝ)) := by
  have hn := HayateGoldSix.size.1
  have hp := Nat.mul_le_mul hq hw
  have hl : mode.rounds r * mode.degree r ≤ r + 4 := by
    cases mode <;> simp [Mode.rounds, Mode.degree]
  have h : (q*w + m + 2*d + mode.rounds r * mode.degree r) * 2^315 ≤
      Fintype.card HayateGoldSix.K := by omega
  have he : (((q*w + m + 2*d + mode.rounds r * mode.degree r : ℕ) : ℝ) /
      Fintype.card HayateGoldSix.K) ≤ 1 / (2^315 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h
  have hx : Real.sqrt ((t : ℝ) * Q) ≤ (2:ℝ)^64 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [sq]
    exact mul_le_mul (by exact_mod_cast ht) (by exact_mod_cast hQ) (by positivity) (by positivity)
  have hb : (1 + 2 * Real.sqrt ((t : ℝ) * Q)) ^ 2 ≤ (1 + 2 * (2:ℝ)^64)^2 := by gcongr
  unfold algebraCost tailCost
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, ← Nat.cast_add]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal he) (ENNReal.ofReal_le_ofReal hb)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  norm_num

end
end FormalProof4FHE.HasteBoots.HayateQuantumSparse
