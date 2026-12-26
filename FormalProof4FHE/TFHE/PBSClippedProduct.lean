module
public import FormalProof4FHE.TFHE.PBSClippedTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Clipped
open Triple.Dormant
variable {X Y U V : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y] [Fintype U] [Fintype V]
  (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

theorem full (f : X → U) :
    ∑ y, Transport.mass ν (fun _ => True) f y = 1 := by
  rw [← Transport.partition,Set.ofPred_true,probReal_univ]

theorem product (f : X → U) (g : Y → V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (P : U → Prop) (Q : V → Prop) (J : U × V → Prop) :
    (ν.prod ρ).real {w | P (f w.1) ∨ Q (g w.2) ∨ J (f w.1,g w.2)} ≤
      Overflow.excess ν (fun _ => True) f a + Overflow.excess ρ (fun _ => True) g b +
        risk a b P Q J := by
  let h := fun w : X × Y => (f w.1,g w.2)
  have he : Transport.mass (ν.prod ρ) (fun _ => True) h = fun w =>
      Transport.mass ν (fun _ => True) f w.1 * Transport.mass ρ (fun _ => True) g w.2 := by
    funext w
    unfold Transport.mass
    rw [←measureReal_prod_prod]
    congr 1
    ext p
    rcases w with ⟨u,v⟩
    simp only [h,Set.mem_ofPred_eq,Prod.mk.injEq,Set.mem_prod,true_and]
  have hp := Profile.exactly (ν.prod ρ) (fun _ => True) h (fun v => P v.1 ∨ Q v.2 ∨ J v)
  rw [he] at hp
  simp only [h,true_and] at hp
  rw [hp]
  exact table _ _ (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    (full ν f) (full ρ g) ha hb P Q J
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
