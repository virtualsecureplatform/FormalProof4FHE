module
public import FormalProof4FHE.TFHE.PBSFourStepTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

open Circuit
open Circuit.Radius (missed base)
set_option exponentiation.threshold 8192
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem sorted (o : Op) : (ordered o).2 ≤ (ordered o).1 := by
  unfold ordered
  split
  · change o.1 ≤ o.2; omega
  omega

theorem cleared (os : List Op) (o : Op) (v : Batch (n+1))
    (h : ¬Signed.interrupted bits t (o::os) v) : verified bits t os o v := by
  let f := Circuit.inputs bits v.1 v.2.1
  have hc := not_not.mp (show ¬¬Signed.clear t (secret v.1) f v.2.2 (o::os) from h)
  have he : request (secret v.1) t f v.2.2 os (ordered o) =
      request (secret v.1) t f v.2.2 os o := by
    unfold ordered
    split
    · exact swap_query _ _
    rfl
  have hp : Signed.mobile (secret v.1) t f os (ordered o) v.2.2 := by
    rw [Signed.mobile,Fiber.plan,he]
    exact hc.1
  exact ready _ _ _ _ _ os _ (sorted o) hp (pin_of_clear _ _ _ _ _ _ hc.2)
    (pin_of_clear _ _ _ _ _ _ hc.2)

theorem first (hd : 55 ≤ d) (hd' : d ≤ 256) (v : Batch (n+1)) (os : List Op) (o : Op)
    (hp : ¬ missed bits t d v os) (hf : missed bits t d v (o::os))
    (hi : Radius.safeInputs v (o::os)) : miss d bits t os o v := by
  have hl := Radius.read_ok bits t (by omega : 42 ≤ d) hd' v os hp o.1 hi.2.1
  have hr := Radius.read_ok bits t (by omega : 42 ≤ d) hd' v os hp o.2 hi.2.2
  rw [Radius.missed] at hf
  exact ⟨Radius.shrink (by decide) hd hl,Radius.shrink (by decide) hd hr,
    ((hf.resolve_left hp).resolve_left (not_not.mpr hl)).resolve_left (not_not.mpr hr)⟩

theorem miss_cone (os : List Op) (o : Op) (v : Batch (n+1)) :
    miss d bits t (Cone.code n os o) (Cone.root n os o) v ↔ miss d bits t os o v := by
  obtain ⟨hl,hr⟩ := Cone.logic_pair bits os o
  obtain ⟨hu,hv⟩ := Cone.wires_pair bits v.1 v.2.1 v.2.2 t os o
  simp only [miss,Coupled.accurate,Cone.gate_value,Cone.gate_logic,hl,hr,hu,hv]

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
