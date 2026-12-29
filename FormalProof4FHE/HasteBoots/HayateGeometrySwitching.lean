module
public import FormalProof4FHE.HasteBoots.HayateGeometryAddresses

@[expose] public section
/-!
# Switching table order and the common lookup slots

A switching table occupies one physical row. The final switching
key occupies thirteen consecutive rows. Its starting table is 14
for one-gate Protocol 16 and 26 times the gate count otherwise.
-/
namespace FormalProof4FHE.HasteBoots.HayateGeometrySwitching

open HayateReadRows (Plan)
open HayateLocations (Version count keyCount perGate side)
open WhirTableRows (offset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable {v : Version} {k r : ℕ}
open HayateGeometry (stride tables height duplicated start within Rotation Switching)
open HayateLocations (digit flag flagRow product accumulator publicKey mainRow keyDigit
  increment borrow switchingKey side_le)
open HayateGeometryAddresses (At)

variable {p : Plan (keyCount k)} (h : Switching k p)
include h

theorem located (i : Fin (keyCount k)) : At p i.val 0 i := by
  let t := i.cast h.count.symm
  let j : Fin (p.layout.rows t) := ⟨0,by rw [p.layout.single h.mode]; decide⟩
  exact ⟨t,rfl,j,rfl,Fin.ext (h.address t j)⟩

theorem digit_at (g : Fin k) (j : Fin 13) : At p (26*g.val+j.val) 0 (keyDigit g j) :=
  located h (keyDigit g j)

theorem increment_at (g : Fin k) : At p (26*g.val+13) 0 (increment g) := located h (increment g)

theorem borrow_at (v : Version) (g : Fin k) (j : Fin 12) :
    At p ((if v = .fused ∧ k = 1 then 27 else 26*g.val+14)+j.val) 0 (borrow v g j) :=
  located h (borrow v g j)

theorem key_at (v : Version) (j : Fin 13) :
    At p ((if v = .fused ∧ k = 1 then 14 else 26*k)+j.val) 0 (switchingKey v k j) :=
  located h (switchingKey v k j)

omit h in
theorem single16 {p : Plan 39} (sw : Switching 1 p) (j : Fin 12) :
    At p (27+j.val) 0 (borrow .fused (0 : Fin 1) j) ∧
    At p (14+j.val) 0 (switchingKey .fused 1 j.castSucc) :=
  ⟨borrow_at sw .fused 0 j,key_at sw .fused j.castSucc⟩

omit h in
theorem single17 {p : Plan 39} (sw : Switching 1 p) (j : Fin 12) :
    At p (14+j.val) 0 (borrow .prefixed (0 : Fin 1) j) ∧
    At p (26+j.val) 0 (switchingKey .prefixed 1 j.castSucc) :=
  ⟨borrow_at sw .prefixed 0 j,key_at sw .prefixed j.castSucc⟩

end
end FormalProof4FHE.HasteBoots.HayateGeometrySwitching
