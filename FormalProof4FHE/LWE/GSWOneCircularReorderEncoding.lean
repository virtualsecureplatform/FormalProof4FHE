import FormalProof4FHE.LWE.GSWOneCircularReorderAdder

/-! # Bit encoding and a gate bound for preparing the observer's input -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open GSWSampling GSWStoredSecurityView GSWMixedStoredView

variable {q n d m w : ℕ}

abbrev Index (n m w : ℕ) := Option (Fin n) × Fin m × Fin w

def bit (i : Index n m w) (x : BatchTranscript (ZMod q) n m) : Bool :=
  let v := match i.1 with
    | none => x.2 i.2.1
    | some r => x.1 r i.2.1
  (word w v).getLsbD i.2.2

def batch (q n m w : ℕ) : Signals (BatchTranscript (ZMod q) n m) :=
  Set.range (bit (w := w))

variable (g : GSWGadget.Parameters q) (p : ℕ) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M

def stored (n w : ℕ) : Signals (StoredView g n p) :=
  pull (fun v ↦ readView g (maskingView g v)) (batch q n (errorCount g n p) w)

def prepare (j : Fin M → Fin m) (z : Raw) (x : BatchTranscript (ZMod q) d m) :
    StoredView g n p := storeTranscript g (wire g p e x j z)

theorem input_eq (j : Fin M → Fin m) (z : Raw) :
    pull (prepare g p e j z) (stored g p n w) =
      Set.range (fun i : Index n M w ↦ fun x ↦ bit i (wire g p e x j z)) := by
  unfold stored pull batch prepare
  rw [Set.image_image,← Set.range_comp]
  simp only [Function.comp_def,readView_storeTranscript]

theorem coordinate (hq : q = 2^w) (j : Fin M → Fin m) (z : Raw) (i : Index n M w) :
    Builds (batch q d m w) {fun x ↦ bit i (wire g p e x j z)} w := by
  rcases i with ⟨_|r,t,u⟩
  · simp only [bit,body]
    exact add (S := batch q d m w) hq (fun x ↦ x.2 (j t)) (z.2 t)
      (fun v hv ↦ single (S := batch q d m w) ⟨(none,j t,⟨v,hv⟩),rfl⟩) u
  obtain ⟨a,rfl⟩ := e.surjective r
  cases a with
  | inl a =>
    simp only [bit,copy]
    exact add (S := batch q d m w) hq (fun x ↦ x.1 a (j t)) (z.1 (e (.inl a)) t)
      (fun v hv ↦ single (S := batch q d m w) ⟨(some a,j t,⟨v,hv⟩),rfl⟩) u
  | inr a =>
    simp only [bit,constant]
    exact .budget (.constant _ _) (Nat.zero_le _)

theorem prep_size (hq : q = 2^w) (j : Fin M → Fin m) (z : Raw) :
    Builds (batch q d m w) (pull (prepare g p e j z) (stored g p n w))
      ((n+1) * M * w * w) := by
  rw [input_eq]
  simpa only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,mul_assoc] using
    bank _ (coordinate g p e hq j z)

theorem compose (hq : q = 2^w) (j : Fin M → Fin m) (z : Raw)
    {f : StoredView g n p → Bool} {b : ℕ} (h : Builds (stored g p n w) {f} b) :
    Builds (batch q d m w) {f ∘ prepare g p e j z} ((n+1)*M*w*w+b) := by
  have hs := h.subst (prepare g p e j z)
  rw [show pull (prepare g p e j z) {f} = {f ∘ prepare g p e j z} from Set.image_singleton] at hs
  exact .series (prep_size g p e hq j z) hs

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
