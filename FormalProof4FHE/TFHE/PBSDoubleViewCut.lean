module
public import FormalProof4FHE.TFHE.PBSDoubleViewFixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
variable {ρ α β : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Fintype β]
variable (v : Exposure.Trace ρ) (a b c t : ℕ)
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (R : RingTape) (x x' : Space) (s w : Finset Op)

def source (P : RingTape → Space → Prop) :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (J : Cell → RingTape → σ → Space),
    Supplies v b J ∧ P = heavy J t

omit [Nonempty ρ] in
theorem exist_source (h : Available v b) :
    ∃ P, source v b t P := by
  obtain ⟨σ,fi,ne,J,hj⟩ := h
  exact ⟨_,σ,fi,ne,J,hj,rfl⟩

open scoped Classical in
def thick := if h : Available v b then (exist_source v b t h).choose else fun _ _ => False

omit [Nonempty ρ] in
theorem chosen (h : Available v b) :
    source v b t (thick v b t) := by
  rw [thick,dite_eq_left h]
  exact (exist_source v b t h).choose_spec

theorem normal (h : Available v b) :
    Tent.GoodCut v b t (thick v b t) := by
  obtain ⟨σ,_,_,J,hj,he⟩ := chosen v b t h
  rw [he]
  exact Tent.usable v b t J hj

theorem expose (hb : Supplies v b G) (hc : Supplies v c H) (hl : c < b)
    (P : ρ → Space → Space → Prop)
    (hp : ∀ z z' y w, (∀ j < c, v.get R z j = v.get R z' j) → P z y w → P z' y w)
    {r : ℝ} (h : ∀ z, (∑ i, 𝔼 u, ∑ j, 𝔼 w, flag (P z (G i R u) (H j R w))) ≤ r) :
    (𝔼 z, flag (v.ok R z b ∧ P z (v.get R z b) (v.get R z c))) ≤ r := by
  let Q := fun z y => P z y (v.get R z c)
  have hq : ∀ z z' y, (∀ j < b, v.get R z j = v.get R z' j) → Q z y → Q z' y := by
    intro z z' y hh hv
    unfold Q
    rw [←hh _ hl]
    exact hp z z' _ _ (fun j hj => hh j (hj.trans hl)) hv
  refine (hb.2 R Q hq).trans ?_
  have hk (i : Cell) : (𝔼 z, 𝔼 u, flag (v.ok R z b ∧ Q z (G i R u))) ≤
      𝔼 z, 𝔼 u, ∑ j, 𝔼 w, flag (P z (G i R u) (H j R w)) := by
    rw [Finset.expect_comm,Finset.expect_comm (f := fun z u => ∑ j, 𝔼 w, flag (P z (G i R u) (H j R w)))]
    refine Finset.expect_le_expect fun u _ => ?_
    rw [Finset.expect_sum_comm]
    refine le_trans ?_ ((hc.2 R (fun z w => P z (G i R u) w)
      (fun z z' w => hp z z' _ _)).trans ?_)
    · exact Finset.expect_le_expect fun z _ => monoFlag fun h => ⟨v.earlier _ z b c hl h.1,h.2⟩
    exact Finset.sum_le_sum fun _ _ => Finset.expect_le_expect fun _ _ =>
      Finset.expect_le_expect fun _ _ => monoFlag And.right
  refine (Finset.sum_le_sum fun i _ => hk i).trans ?_
  rw [←Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty (fun z _ => h z)
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
