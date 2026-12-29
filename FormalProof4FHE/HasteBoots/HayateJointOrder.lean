module
public import FormalProof4FHE.HasteBoots.HayatePublicMessages
public import FormalProof4FHE.HasteBoots.HayateSingle

@[expose] public section
/-!
# Direct witness grouping and public header timing

These are the lengths and comparisons made by the two v16
verifiers. Setup tables can use their own trees. The projected
header ignores every borrow digest until the corresponding
parent frame has arrived.
-/
namespace FormalProof4FHE.HasteBoots.HayateJointOrder

open NativeRootMessage (Digest)
open WhirMultiProof (Descriptor)
open HayateDelayed (Plan rotation switching)
open HayateDelayedSupply (visible)
open HayateAnnouncements (Header header)
open HayatePublicMessages (Contents main key stamp publicHeader)
open HayateAuthenticated (Main Key)
open HayateTables (Layout)
open HayateSingle (mainEarly keyEarly)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

variable {n : ℕ} (p : Plan) (late : ℕ) (d : Fin n → Descriptor)

/-- Positions and arities are those of the proof's authenticated descriptor vector. -/
def Witness :=
  n = p.early + p.keys + late ∧ ∃ root, ∀ i : Fin n,
    i.val < p.early ∨ p.early + p.keys ≤ i.val →
    (d i).tree = root ∧ (d i).slot.val = (if i.val < p.early then i.val else i.val - p.keys) ∧
      (d i).count.val = p.early + late

theorem joined (pos : 0 < p.early) (ok : Witness p late d) : p.joined d := by
  obtain ⟨size,root,order⟩ := ok
  intro i
  unfold Plan.anchor Plan.replace
  by_cases early : i.val < p.early + p.keys
  · rw [ite_eq_left early,ite_eq_left early]
  rw [ite_eq_right early,ite_eq_right early]
  let z : Fin n := ⟨0, by omega⟩
  have first := order z (Or.inl pos)
  have now := order i (Or.inr (Nat.le_of_not_lt early))
  have e : (d z).tree = (d i).tree := first.1.trans now.1.symm
  have c : (d z).count = (d i).count := Fin.ext (first.2.2.trans now.2.2.symm)
  have s : Fin.ofNat (2^32) (i.val - p.keys) = (d i).slot := by
    have eq := now.2.1
    rw [ite_eq_right (by omega : ¬ i.val < p.early)] at eq
    rw [← eq]
    exact Fin.ext (Nat.mod_eq_of_lt (d i).slot.isLt)
  rw [s]
  exact congrArg₂ (fun a b => Descriptor.mk a (d i).slot b) e c

theorem known (i : Fin n) : (p.anchor i).val < p.early + p.keys ∨ p.early + p.keys = 0 := by
  unfold Plan.anchor
  split
  · exact Or.inl (by assumption)
  change 0 < _ ∨ _
  omega

theorem hidden (a : Layout n) (c : Fin n → Digest) (pos : 0 < p.early)
    (eq : ∀ i : Fin n, i.val < p.early + p.keys → a.commit i = c i) :
    visible p ⟨n,a⟩ = visible p ⟨n,{ a with commit := c }⟩ := by
  have h : a.commit ∘ p.anchor = c ∘ p.anchor := by
    funext i
    exact eq _ ((known p i).resolve_right (by omega))
  simp only [visible,Plan.cover,h]

variable (prof : Protocol16BlowupProfile)
abbrev first := main (k := 1) (r := 162) prof (by decide) (by decide)
abbrev second := key (k := 1) (r := 162) prof (by decide) (by decide)

theorem at_rotation (h : Header) (m : Main prof 162) (w : Key prof 1) (i : ℕ) :
    publicHeader (first prof) (i < mainEarly.length) h =
      stamp (first prof) (i < mainEarly.length) (m,w) ↔
    if i < 19 then rotation.joined m.blocks.desc ∧
      visible rotation h = visible rotation (header m.source)
    else h = header m.source := by
  have len : mainEarly.length = 19 := by decide
  rw [len]
  split
  · next early => exact HayatePublicMessages.precommitted (first prof) early rfl h (m,w)
  next after =>
    simp only [publicHeader,stamp,HayatePublicMessages.pending,after,false_and,ite_false,
      Sum.inl.injEq]
    rfl

theorem at_switch (h : Header) (m : Main prof 162) (w : Key prof 1) (i : ℕ) :
    publicHeader (second prof) (i < keyEarly.length) h =
      stamp (second prof) (i < keyEarly.length) (m,w) ↔
    if i < 17 then switching.joined w.blocks.desc ∧
      visible switching h = visible switching (header w.source)
    else h = header w.source := by
  have len : keyEarly.length = 17 := by decide
  rw [len]
  split
  · next early => exact HayatePublicMessages.precommitted (second prof) early rfl h (m,w)
  next after =>
    simp only [publicHeader,stamp,HayatePublicMessages.pending,after,false_and,ite_false,
      Sum.inl.injEq]
    rfl

theorem groups (d : Fin 36 → Descriptor) (e : Fin 39 → Descriptor)
    (a : Witness rotation 2 d) (b : Witness switching 12 e) :
    rotation.joined d ∧ switching.joined e :=
  ⟨joined rotation _ _ (by decide) a, joined switching _ _ (by decide) b⟩

theorem full {k r : ℕ} (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (other : k ≠ 1 ∨ r ≠ 162) (early : Prop) (h : Header) :
    publicHeader (main prof size small) early h = .inl h ∧
    publicHeader (key prof size small) early h = .inl h := by
  have no : ¬ (k = 1 ∧ r = 162) := by omega
  simp [publicHeader,main,key,no]

end
end FormalProof4FHE.HasteBoots.HayateJointOrder
