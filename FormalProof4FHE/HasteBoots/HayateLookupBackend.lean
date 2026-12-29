module
public import FormalProof4FHE.HasteBoots.HayateLookupColumns
public import FormalProof4FHE.HasteBoots.HayateRecognizeLookup

@[expose] public section
/-!
# Realization of the parsed jobs by a finite lookup registry

The compiler only needs the public plan, the parsed integer
multiplicities and the shape of the product tree. Its output
recovers the whole GKR job for every candidate tuple, with the
physical addresses fixed by the same routes as the source columns.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupBackend

open HayateLocations (Version count keyCount)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateBundles (Tuple)
open HayateGkr (Data)
open HayateRegistry (Registry Lookup)
open HayateStack (Layout roundOuter)
open HayateLookupRoutes (Routes main key rotation_sources switching_sources)
open HayateLookupRequests (Spec plan)
open HayateLookupColumns (column column_row)
open HayateMultiplicity (Counts Valid Provided mult fill)
open HayatePayload (Stream)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

variable {r s g j n d k e : ℕ} {v : Version} {xs : Stream}
  (spec : Fin (j+1) → Spec s) (p : Routes s g r) (l : Layout)
  (hlt : j+1 < 2^64) (t : Data (Tuple r) j n)
  (fit : l.split + l.gates ≤ n+1) (split : d ≤ n+1-l.gates)
  (m : Counts (j+1)) (ok : Valid (plan spec (p.sources d l) hlt) (n+1) m)

def compile : Registry r d g j n where
  addr := p.addr
  tasks i :=
    let a := (spec i).table
    ⟨a.degree,a.columns,a.entries,a.bound,a.values,fun q => mult (m i) q.val,
      (ok i).2,column p (spec i)⟩
  path := t.path
  width := t.width
  height := t.height
  layout := l
  fit := fit
  split := split

theorem tasks :
    (compile spec p l hlt t fit split m ok).data.tasks =
      fill (plan spec (p.sources d l) hlt) (n+1) m ok := by
  funext i
  let a := (spec i).table
  apply congrArg (fun f => HayateGrand.Job.mk a.degree a.columns a.entries a.bound a.values
    (fun q => mult (m i) q.val) (show ∑ q : Fin a.entries, mult (m i) q.val = 2^(n+1) from (ok i).2) f)
  funext u q
  exact column_row p d l u (spec i) q

include fit split in
theorem realize {slot : ℕ}
    (h : Provided (plan spec (p.sources d l) hlt) xs slot t.tasks) :
    ∃ a : Registry r d g j n, a.layout = l ∧ a.addr = p.addr ∧ a.data = t := by
  obtain ⟨c,_,valid,eq⟩ := h
  refine ⟨compile spec p l hlt t fit split c valid,rfl,rfl,?_⟩
  have htasks := (tasks spec p l hlt t fit split c valid).trans eq
  exact congrArg (fun z => HayateGkr.Data.mk z t.path t.width t.height) htasks

theorem rotation (size : k ≤ 2^e) (jobs : Data (Tuple (count v k)) 17 (20+e))
    (read : Provided (rotationPlan v k e) xs 0 jobs.tasks) :
    ∃ a : Registry (count v k) 18 (k*54) 17 (20+e),
      a.layout = roundOuter e ∧ a.addr = (main v k).addr ∧ a.data = jobs ∧
        ∀ gate, HayateMapping.Main v gate a := by
  obtain ⟨a,layout,addr,eq⟩ := realize (d := 18) (xs := xs) (slot := 0)
    HayateLookupRequests.main (main v k) (roundOuter e) (by decide) jobs
    (by simp only [roundOuter]; omega) (by simp only [roundOuter]; omega)
    (by rw [rotation_sources]; exact read)
  refine ⟨a,layout,addr,eq,fun gate => HayateRecognizeLookup.main (xs := xs) gate size layout ?_⟩
  rw [eq]
  exact read

theorem switching (size : k ≤ 2^e) (jobs : Data (Tuple (keyCount k)) 12 (10+e))
    (read : Provided (switchingPlan v k e) xs 1 jobs.tasks) :
    ∃ a : Registry (keyCount k) 11 (k*25) 12 (10+e),
      a.layout = HayateStack.switching e ∧ a.addr = (key v k).addr ∧ a.data = jobs ∧
        ∀ gate : Fin k, HayateMapping.SwitchAt v gate a := by
  obtain ⟨a,layout,addr,eq⟩ := realize (d := 11) (xs := xs) (slot := 1)
    HayateLookupRequests.key (key v k) (HayateStack.switching e) (by decide) jobs
    (by simp only [HayateStack.switching]; omega) (by simp only [HayateStack.switching]; omega)
    (by rw [switching_sources]; exact read)
  refine ⟨a,layout,addr,eq,fun gate => HayateRecognizeLookup.key (xs := xs) gate size layout ?_⟩
  rw [eq]
  exact read

end
end FormalProof4FHE.HasteBoots.HayateLookupBackend
