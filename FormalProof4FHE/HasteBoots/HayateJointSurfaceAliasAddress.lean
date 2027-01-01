module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAliasSingle

@[expose] public section
/-! A resolved projected directory respects the alias relation of the caller's logical table plan. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open NativeRootMessage (Digest)
open WhirTableSlots (Tables count slot key)
open WhirTableRows (globalRow)
open Circuit.Replay.Sheet (address Address)
open Directory (Group Slot rep height width layout owner)
open NativeBatch.Engine (Context)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

namespace Aliases
variable {n cap r : ℕ} {a : Tables n} {ok : WhirTableSlots.Valid a cap}
    {fit : cap < 2^64} {store : Wire.Registry} {i j : Fin n}
    {p : HayateReadRows.Plan r} {c : Context p}

theorem same (bound : Directory.resolved a ok fit store) (eq : a.commit i = a.commit j)
    (s : Fin (a.rows i)) (t : Fin (a.rows j)) (pos : s.val = t.val) :
    address (layout a ok) (globalRow a i s) = address (layout a ok) (globalRow a j t) := by
  obtain ⟨x,k,hx,dx⟩ := Directory.details bound i
  obtain ⟨y,l,hy,dy⟩ := Directory.details bound j
  rw [eq] at hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hy))
  obtain ⟨_,desc,rows⟩ := dx.inject dy
  have arity : WhirTableSlots.count a i = WhirTableSlots.count a j := by
    rw [WhirTableSlots.count,WhirTableSlots.count,desc]
  by_cases one : WhirTableSlots.count a j = 1
  · rw [singleton (arity.trans one),singleton one]
    exact Prod.ext (congrArg WhirMultiProof.Descriptor.tree desc) (row_eq rows pos)
  have keys : WhirTableSlots.key a i = WhirTableSlots.key a j := by
    rw [WhirTableSlots.key,WhirTableSlots.key,arity,ite_eq_right one,ite_eq_right one,desc]
  have slots : WhirTableSlots.slot a i = WhirTableSlots.slot a j := by
    rw [WhirTableSlots.slot,WhirTableSlots.slot,desc]
  have ij := ok.distinct i j keys slots
  subst j
  rw [Fin.ext pos]

theorem transport {m n : ℕ} (eq : m = n) (l : Layout m) (i : Fin m) :
    address (cast (congrArg Layout eq) l) (i.cast eq) = address l i := by
  subst n
  rfl

theorem actual (d : c.Dimensions) (i : Fin p.count) (s : Fin (p.layout.rows i)) :
    address (c.arrangement d) (p.global i s) =
    address (layout (Vectors.tables c.original c.pf) d.valid)
      (globalRow (Vectors.tables c.original c.pf) i s) := by
  let l := layout (Vectors.tables c.original c.pf) d.valid
  let u := globalRow (Vectors.tables c.original c.pf) i s
  exact (transport c.size.symm d.layout (u.cast c.original.total)).trans
    (transport c.original.total l u)

theorem compatible (d : c.Dimensions)
    (bound : Directory.resolved (Vectors.tables c.original c.pf) d.valid c.fit store) :
    HayateTableAliases.Compatible p (address (c.arrangement d)) := by
  intro i j eq _ s t pos
  rw [actual d i s,actual d j t]
  exact same bound eq s t pos

end Aliases

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
