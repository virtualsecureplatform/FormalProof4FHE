module
public import FormalProof4FHE.HasteBoots.HayateParameterLog

@[expose] public section
/-!
# Authentication of all lookup records when the declaration arrives

The lookup child may still be absent on earlier pages. Check the
manifest if it can be read. Once the declaration is accepted the
manifest is present, and every digest must pass the appropriate
test on that page.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupLog

open InputIndexedOracle (Input World block)
open NativeRootMessage (Digest)
open HayateHistory (Page)
open HayateArchive (book cache)
open HayateXofReader (Verifier)
open HayateDigestLog (Test asked logged Stack matrixInput)
open HayateParameterLog (Parameters Rotation Switching)
open HayateRecordedNames (Main Key)
open HayateLocations (Version)
open HayateLookupRead (Manifest Declared)
open HayateLookupManifest (Covers Sent)
open HayateLookupRequests (Spec main key)
open HayateManifestRead (read decoded)
open HayateGeometryBindings (Matches pinned stacked directMain directKey)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {r s j n offset slot i k e : ℕ} {v : Version} {z : Page} {p : Parameters}
    {spec : Fin j → Spec s} {S : Type}

def Auth (test : Test) (v : Version) (k : ℕ) (helper : Input) (matrix : Digest)
    (vars : ℕ) (m : Manifest s) :=
  if v = .fused ∧ k = 1 then test (matrixInput helper) m.helper else Stack test matrix vars m

def Guard (test : Test) (v : Version) (k : ℕ) (helper : Input) (matrix : Digest)
    (vars n offset : ℕ) (pos : 0 < s) (all : Covers spec) (z : Page) :=
  ∀ m, read pos all n offset z = some m → Auth test v k helper matrix vars m

def rotation (test : Test) (p : Parameters) (e : ℕ) (a : Main v k) (z : Page) :=
  Rotation test p a ∧ Guard test v k p.rotationHelper a.matrix (21+e) (2^e*2^21) 0
    (by decide) HayateLookupManifest.rotation z

def switching (test : Test) (v : Version) (p : Parameters) (e : ℕ) (a : Key k) (z : Page) :=
  Switching test p a ∧ Guard test v k p.switchingHelper a.matrix (11+e) (k*2^11) 18
    (by decide) HayateLookupManifest.switching z

theorem manifest {test : Test} {helper : Input} {matrix : Digest} {vars : ℕ}
    {pos : 0 < s} {all : Covers spec} {h : j < 2^64} {m : Manifest s}
    (ok : Guard test v k helper matrix vars n offset pos all z)
    (matchPlan : Matches spec n offset z m) (ready : Declared spec h n slot offset z i) :
    Sent spec n offset z m ∧ Auth test v k helper matrix vars m := by
  have hs := pinned matchPlan ready
  exact ⟨hs,ok m ((decoded pos all m).mpr hs)⟩

variable (machine : Verifier r S) (w : World) (u : S) (t : ℕ)

theorem lookup (helper : Input) (matrix : Digest) (vars : ℕ) (pos : 0 < s) (all : Covers spec) :
    Guard (logged (cache (book machine w u t))) v k helper matrix vars n offset pos all z ↔
      Guard (asked machine w u t) v k helper matrix vars n offset pos all z := by
  unfold Guard Auth
  by_cases solo : v = .fused ∧ k = 1
  · simp only [ite_eq_left solo,HayateParameterLog.matrix]
  simp only [solo,ite_false,HayateDigestLog.stack_receipt]

theorem main_receipt (a : Main v k) :
    rotation (logged (cache (book machine w u t))) p e a z ↔
      rotation (asked machine w u t) p e a z :=
  and_congr (HayateParameterLog.rotation ..) (lookup ..)

theorem key_receipt (a : Key k) :
    switching (logged (cache (book machine w u t))) v p e a z ↔
      switching (asked machine w u t) v p e a z :=
  and_congr (HayateParameterLog.switching ..) (lookup ..)

theorem main_stacked (a : Main v k) (multi : ¬ (v = .fused ∧ k = 1))
    (ok : rotation (asked machine w u t) p e a z)
    (ready : Declared main (by decide) (2^e*2^21) 0 0 z i) :
    Sent main (2^e*2^21) 0 z (stacked 18 (21+e) a.matrix (fun x => block w x 0 64)) := by
  obtain ⟨m,hs⟩ := ready.same
  have h := ok.2 m ((decoded _ _ _).mpr hs)
  rw [Auth,ite_eq_right multi] at h
  rw [← HayateDigestLog.bound _ _ _ _ h]
  exact hs

theorem key_stacked (a : Key k) (multi : ¬ (v = .fused ∧ k = 1))
    (ok : switching (asked machine w u t) v p e a z)
    (ready : Declared key (by decide) (k*2^11) 1 18 z i) :
    Sent key (k*2^11) 18 z (stacked 25 (11+e) a.matrix (fun x => block w x 0 64)) := by
  obtain ⟨m,hs⟩ := ready.same
  have h := ok.2 m ((decoded _ _ _).mpr hs)
  rw [Auth,ite_eq_right multi] at h
  rw [← HayateDigestLog.bound _ _ _ _ h]
  exact hs

theorem main_direct (a : Main .fused 1)
    (ok : rotation (asked machine w u t) p 0 a z)
    (matchPlan : Matches main (2^0*2^21) 0 z ((a.plan 0 z).expected 0))
    (ready : Declared main (by decide) (2^0*2^21) 0 0 z i) :
    Sent main (2^0*2^21) 0 z
      ⟨block w (matrixInput p.rotationHelper) 0 64,a.matrix,a.header.commit ∘ directMain⟩ := by
  have h := manifest ok.2 matchPlan ready
  have valid : asked machine w u t (matrixInput p.rotationHelper)
      (HayateManifestRead.rotation z).helper := h.2
  rw [← valid.1]
  exact h.1

theorem key_direct (a : Key 1)
    (ok : switching (asked machine w u t) .fused p 0 a z)
    (matchPlan : Matches key (1*2^11) 18 z ((a.plan .fused 0 z).expected 0))
    (ready : Declared key (by decide) (1*2^11) 1 18 z i) :
    Sent key (1*2^11) 18 z
      ⟨block w (matrixInput p.switchingHelper) 0 64,a.matrix,a.header.commit ∘ directKey⟩ := by
  have h := manifest ok.2 matchPlan ready
  have valid : asked machine w u t (matrixInput p.switchingHelper)
      (HayateManifestRead.switching z).helper := h.2
  rw [← valid.1]
  exact h.1

end
end FormalProof4FHE.HasteBoots.HayateLookupLog
