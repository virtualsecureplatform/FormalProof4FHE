module
public import FormalProof4FHE.HasteBoots.HayateJointPreflight

@[expose] public section
/-! Check each base opening and add its contributions in group
order. The coefficient index comes from the physical row permutation.
A valid sparse authentication already implies the chunk length test. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay PublicCoin HayateDesign NativeFields
open WhirMultiProof (Raw baseValue)
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Rust (Vec Round elems takeN)
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

namespace Vectors
variable {a : Setup} {i : Fin 6} {w : Fin 1024} {p q : Plan K}

open Verifier (P)
variable {tail : Route q} {op : Opening} {c : Claim w} {u : Authentication}
    {t : ℕ} {g : Fin c.layout.groups} {ids : Fin t → Col i}
    {api : Backend} {keys : List Bytes}

def dotAt (o : Opening) (n : ℕ) (scales : Fin n → K) (pos : ℕ) :=
  (List.ofFn fun j : Fin n =>
    scales j * algebraMap Goldilocks K
      (baseValue (o.symbols.val[n * pos + j.val]?.getD 0))).sum

def combined (c : Claim w) (u : Authentication) (ids : Fin t → Col i)
    (mix : Scales (w.val+1) Ext) (j : Col i) :=
  (List.ofFn fun g : Fin c.layout.groups =>
    dotAt (takeN _ empty u.base.val g) (c.layout.width g)
      (fun k => mix (c.layout.index ⟨g,k⟩)) ((Wire.positions ids).idxOf j.val)).sum

theorem limb (o : Opening) (m : ℕ) :
    baseValue (o.sparse.symbols[m]?.getD 0) = baseValue (o.symbols.val[m]?.getD 0) := by
  rw [Opening.sparse]
  dsimp only
  rw [List.getElem?_map]
  cases o.symbols.val[m]? with
  | none => rfl
  | some x => exact Rust.preserved x

theorem combine_eq (mix : Scales (w.val+1) Ext) :
    combined c u ids mix = c.layout.observe (i := i) (base c u) ids mix := by
  funext j
  simp only [combined,dotAt,List.sum_ofFn,Layout.observe,Layout.combine,unpack,base,limb]

theorem at_position (k : Fin (Wire.positions ids).length) :
    (Wire.positions ids).idxOf ((Wire.positions ids).get k) = k.val := by
  have nd : (Wire.positions ids).Nodup := List.nodup_dedup _
  exact nd.idxOf_getElem _ k.isLt

def valid (c : Claim w) (u : Authentication) (ids : Fin t → Col i) :=
  ∀ g : Fin c.layout.groups, (takeN _ empty u.base.val g).symbols.val.length =
    c.layout.width g * (Wire.positions ids).length

theorem sized (h : c.layout.authenticate (i := i) api (base c u) ids = some keys) :
    valid c u ids := by
  intro g
  obtain ⟨tr,auth,_⟩ := Layout.recorded h g
  simp only [Layout.inspect,Backend.authenticate] at auth
  split at auth
  · next len => simpa only [base,Opening.sparse,List.length_map] using len.symm
  contradiction

def inspect (c : Claim w) (u : Authentication) (api : Backend)
    (mix : Scales (w.val+1) Ext) (ids : Fin t → Col i) (s : Cursor)
    (k : (Col i → Ext) → Cursor → Outcome) : Outcome :=
  match c.layout.authenticate (i := i) api (base c u) ids with
  | none => .reject
  | some keys =>
      if valid c u ids then k (combined c u ids mix) (s.record keys) else .reject

theorem inspect_eq (tail : Route q) (c : Claim w) (u : Authentication) (api : Backend)
    (mix : Scales (w.val+1) Ext) (ids : Fin (stage i).draws → Col i) (s : Cursor)
    (k : (Col i → Ext) → Cursor → Outcome) :
    inspect c u api mix ids s k = (packet i tail c u).inspect api mix ids s k := by
  unfold inspect Verifier.Packet.inspect
  dsimp only [packet]
  cases h : c.layout.authenticate (i := i) api (base c u) ids with
  | none => rfl
  | some keys => simp only [ite_eq_left (sized h),combine_eq]

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
