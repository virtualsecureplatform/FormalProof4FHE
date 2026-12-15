module
public import FormalProof4FHE.HasteBoots.WhirPbsTransfer

@[expose] public section
/-! The honest gate memory satisfies the full Boolean cube identity,
including the zero extension past the last real gate. -/
namespace FormalProof4FHE.HasteBoots.WhirGateHonest
open WhirGoldFour (K)
open WhirGateLayout WhirGateMask WhirGateCubic WhirOtp Finset
open WhirPbsWord (memory correct)
noncomputable section

variable {n m k d : ℕ} (c : Circuit n m k) (a : Memory)

theorem padded (j : ℕ) (h : m+1 ≤ j) : pad (memory c a) (j*4) = 0 := by
  have eq : (fun i : Fin 4 => memory c a (j*4+i.val)) = 0 := by
    funext i
    rw [memory,dite_eq_right (by omega)]
    rfl
  rw [pad,eq,map_zero]

theorem absent (v : Vec d) (le : d ≤ 2^k) (j : Fin (2^k)) (h : d ≤ j.val) :
    atPoint (point (bits k j.val)) v = 0 := by
  apply sum_eq_zero
  intro l _
  have diff : bits k l.val ≠ bits k j.val :=
    fun e => (Nat.ne_of_lt (l.isLt.trans_le h)) (inject _ _ (l.isLt.trans_le le) j.isLt e)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp diff
  have zero : eqTable (point (bits k j.val)) l.val = 0 := by
    apply prod_eq_zero (mem_univ p)
    simp only [point,bits] at hp ⊢
    by_cases hl : l.val.testBit p.val = true <;> by_cases hj : j.val.testBit p.val = true <;> simp_all
  rw [zero,zero_mul]

theorem vanishes (u : Cube k) : gap c a (memory c a) (point u) = 0 := by
  have cover : Function.Bijective (fun j : Fin (2^k) => bits k j.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun i j eq => Fin.ext (inject _ _ i.isLt j.isLt eq),by simp [Cube]⟩
  obtain ⟨j,rfl⟩ := cover.2 u
  rw [gap,at_bits _ (le_refl (2^k)) j,zero_add]
  by_cases h : j.val < m+1
  · let i : Fin (m+1) := ⟨j.val,h⟩
    rw [at_bits _ c.padded i,at_bits _ c.padded i,at_bits _ c.padded i,sub_eq_zero]
    exact correct c a i
  · have le := Nat.le_of_not_gt h
    rw [absent _ c.padded j le,absent _ c.padded j le,absent _ c.padded j le,
      padded _ _ _ le,zero_mul,sub_zero,sub_zero]

theorem start (r : Vec k) (rho : K) :
    ∑ u : Cube k, masked c a (memory c a) r rho (point u) =
      rho * maskValue a c.gm (sw (k := k)) := by
  simp only [masked,vanishes,mul_zero,zero_add,← mul_sum,boolean_sum]

def sent (g : Memory) (z : Vec k) : Fin 4 → K :=
  ![atPoint z (fun i => affine a (c.gates i).a),
    atPoint z (fun i => affine a (c.gates i).b),
    atPoint z (fun i : Fin (2^k) => pad g (0+i.val*4)),
    atPoint z (fun i => pad a (c.gates i).offset)]

theorem terminal_ok (g : Memory) (t : Round k) (out : t.sent = sent c a g t.z)
    (first : t.initial = t.rho * maskValue a c.gm (sw (k := k)))
    (last : t.current = masked c a g t.r t.rho t.z) :
    ((terminal c t).bind a g).Consistent := by
  simp only [WhirAuxLinear.Terminal.Consistent,WhirStageWeights.End.bind,terminal,out,first,last,
    sent,masked,equality,gap,Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀ a b c d e : Terms, ![a,b,c,d,e] 2 = c from fun _ _ _ _ _ => rfl,
    show ∀ a b c d e : Terms, ![a,b,c,d,e] 3 = d from fun _ _ _ _ _ => rfl,
    show ∀ a b c d e : Terms, ![a,b,c,d,e] 4 = e from fun _ _ _ _ _ => rfl,
    WhirGateLayout.value,coeffs,eval_block,atPoint,affine,mul_add,sum_add_distrib,maskValue]
  exact ⟨trivial,trivial,rfl,rfl,trivial,trivial⟩

end
end FormalProof4FHE.HasteBoots.WhirGateHonest
