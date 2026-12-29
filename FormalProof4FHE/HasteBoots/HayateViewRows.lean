module
public import FormalProof4FHE.HasteBoots.HayateSourceCoverage
public import FormalProof4FHE.HasteBoots.HayateParcel

@[expose] public section
/-!
# One assignment of pulls for every continuation of the hash log

The addresses can be chosen before the final cache is known.
Compare a finite label for each physical row. This gives the address
check for every cache with the same pullback at the sent stage.
-/
namespace FormalProof4FHE.HasteBoots.HayateViewRows

open HayateStage (Stage)
open HayateRegistry (Registry)
open HayateReadOpening (Entry)
open HayateSourcePull (Covers)
open HayateTableAliases (Compatible plan)
open HayateCubic (Point)
open HayateStagePrefix (Format)
open HayateParcel (Parcel)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {r d g j n : ℕ} {bs : List Bool} {fmt : Format d r bs}

def entry (s : Stage d r bs) : Entry r :=
  ⟨⟨s.stages,s.terms,s.queries,s.width⟩,s.batch.req⟩

def rows (t : Parcel fmt) := t.tag

def Realized (a : Registry r d g j n) (t : Parcel fmt) (x : Point (n+1)) :=
  ∃ w : Registry.View a bs x, w.stage = t.sent.stage ∧ t.located w ∧
    ∀ final, w.addresses (t.found final).stage

theorem realize (a : Registry r d g j n) (t : Parcel fmt) (x : Point (n+1))
    (h : ∀ i, Covers (entry t.sent.stage) (rows t) (a.low x) (a.addr i)) :
    Realized a t x := by
  unfold Covers at h
  choose f addr form using h
  let w : Registry.View a bs x := ⟨t.sent.stage,f,form⟩
  exact ⟨w,rfl,addr,t.addresses w addr⟩

variable {prof : Protocol16BlowupProfile} (m : Main prof r) (v : Key prof g)
    (size : r ≤ 138*1024+192) (small : g ≤ 1024)

theorem main (fits : m.source.count < 2^64) :
    Compatible (plan m.source fits) (rows (HayateParcel.main m v size small)) :=
  HayateTableAliases.tags m.source fits

theorem key (fits : v.source.count < 2^64) :
    Compatible (plan v.source fits) (rows (HayateParcel.key m v size small)) :=
  HayateTableAliases.tags v.source fits

end
end FormalProof4FHE.HasteBoots.HayateViewRows
