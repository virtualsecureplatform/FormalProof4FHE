import FormalProof4FHE.LWE.GSWOneCircularMaskTransportSharedEliminate

/-! # A finite separation from the unrestricted mixed certificate test -/

namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Example
open Mixed.Normal

def X : BatchTranscript (ZMod 4096) 4 1 :=
  (Matrix.of fun i _ ↦ if i = 0 then 0 else if i = 1 then 768 else 256, 0)

def D : Data 4 1 where
  B := fun i _ ↦ if i = 0 then 1 else 0
  digits := fun _ ↦ ⟨0,0⟩

def C := eliminate X D 0 1 512 0 (-1048576)

theorem passes : Valid X C 0 1 512 0 1 6 := by
  rw [C, cost_iff]
  decide +kernel

theorem no_mixed (Y : Mixed.Witness 4 1) : ¬Mixed.Valid X Y 0 1 512 1 6 := by
  intro h
  have ha (j : Fin 4) :
      (Mixed.residual X Y 0 1 512 0 j).natAbs ≤ 4096 ∧
      (Mixed.residual X Y 0 1 512 j 0).natAbs ≤ 4096 := by
    let R := Mixed.residual X Y 0 1 512
    have hb (i l : Fin 4) : (R i l).natAbs ≤ ∑ a, ∑ b, (R a b).natAbs :=
      (Finset.single_le_sum (f := fun b ↦ (R i b).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ l)).trans (Finset.single_le_sum
          (f := fun a ↦ ∑ b, (R a b).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hc : (∑ a, ∑ b, (R a b).natAbs) ≤ 4096 := by
      unfold Mixed.Valid at h
      unfold R
      omega
    exact ⟨(hb _ _).trans hc,(hb _ _).trans hc⟩
  have h1 := ha 1
  have h2 := ha 2
  have hz (a : Fin 1) : Carry.lift (X.1 0 a) = 0 := by rfl
  have hx (a : Fin 1) : Carry.lift (X.1 1 a) = 768 := by rfl
  have hy (a : Fin 1) : Carry.lift (X.1 2 a) = 256 := by rfl
  norm_num [Mixed.residual, Fraction.delta, Fraction.tensor, Fin.sum_univ_one,
    hz, hx, hy] at h1 h2
  omega

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Example
