module
public import FormalProof4FHE.HasteBoots.HayateDelayed

@[expose] public section
/-!
# The shape and digests visible to an early role

Only the authentication check needs the actual parameter context.
A candidate probe uses the commitments, row counts and group
descriptors. A constant context here is just a projection of a
layout and never replaces the context passed to a hash.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicLayout

open NativeRootMessage (Digest)
open WhirMultiProof (Cache Descriptor)
open HayateTables (Layout)
open HayateInitial (Source)
open HayateDelayed (Plan)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {n b r : ℕ} {lift : Bool} (a : Layout n) (s : Source lift b r)

def shape : Layout n := { a with ctx := 0 }

theorem rebuild (db : Cache) (d : Fin n → Descriptor) (b : ℕ) :
    Plan.rebuild (shape a) db d b = Plan.rebuild a db d b := by
  have iff : (shape a).Good d ↔ a.Good d := by
    constructor <;> intro h <;>
      exact ⟨h.nonempty,h.sizes,h.range,h.agree,h.distinct,h.full⟩
  unfold Plan.rebuild
  by_cases ok : a.Good d
  · rw [dite_eq_left (iff.mpr ok),dite_eq_left ok]
    rcases a with ⟨l,ctx,rows,c,cap,one⟩
    cases l <;> rfl
  rw [dite_eq_right (mt iff.mp ok),dite_eq_right ok]
  rfl

theorem frozen (db : Cache) (b : ℕ) :
    (shape a).frozen (fun _ => db) b = a.frozen (fun _ => db) b :=
  rebuild a db (a.tags (fun _ => db)) b

theorem predict (p : Plan) (db : Cache) (b : ℕ) :
    Plan.rebuild (p.cover (shape a)) db (p.predict (p.cover (shape a)) db) b =
    Plan.rebuild (p.cover a) db (p.predict (p.cover a) db) b :=
  rebuild (p.cover a) db (p.predict (p.cover a) db) b

theorem transport (c : Layout n) (ha : a.size = r) (hc : c.size = r)
    (eq : shape a = shape c) (db : Cache) (i : Fin r) (b : ℕ) :
    a.frozen (fun _ => db) b (i.cast ha.symm) =
    c.frozen (fun _ => db) b (i.cast hc.symm) := by
  have move (x y : Layout n) (hx : x.size = r) (hy : y.size = r) (same : x = y) :
      x.frozen (fun _ => db) b (i.cast hx.symm) = y.frozen (fun _ => db) b (i.cast hy.symm) := by
    subst y
    rfl
  exact (congrFun (frozen a db b) (i.cast ha.symm)).symm.trans
    ((move (shape a) (shape c) ha hc eq).trans (congrFun (frozen c db b) _))

end
end FormalProof4FHE.HasteBoots.HayatePublicLayout
