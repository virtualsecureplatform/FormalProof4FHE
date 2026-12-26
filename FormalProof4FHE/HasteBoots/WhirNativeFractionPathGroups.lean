module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPath

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPathGroups

open InputIndexedOracle (World)
open WhirCacheAgreement (Commitments)
open WhirGroupSlots (Row Blocks Key Table Accepted grouped member)
open WhirNativeFractionInstanceGroups (groups keys slot)
open WhirHonestTree (proof)
open WhirMultiProof (plain Raw)
open NativeRootMessage (Digest)
noncomputable section

variable (w : World) (ctx : Digest) (c : Commitments) (t : Table)
    (a : Blocks) (js : List ℕ) (ok : Accepted (groups c) t)

def pathOf (r : Row) :=
  proof w (fun i => plain ctx i) (fun i (_ : Fin 1) => a r i) 15 js

def byKey (k : Key) := proof w (fun i => plain ctx i) (grouped t a k) 15 js

theorem one (r : Row) (n : ℕ) (owner : ℕ → Row) (len : n = 1) (hit : owner 0 = r) :
    proof w (fun i => plain ctx i) (fun i (j : Fin n) => a (owner j.val) i) 15 js =
      pathOf w ctx a js r := by
  subst n
  have eq : (fun i (j : Fin 1) => a (owner j.val) i) = (fun i (_ : Fin 1) => a r i) := by
    funext i j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact congrArg (fun x => a x i) hit
  rw [eq]; rfl

include ok in
theorem single (r : Row) : byKey w ctx t a js (.inl r) = pathOf w ctx a js r := by
  have width := ((WhirGroupSlots.complete (groups c) ok).2 r).2.1
  have hit := WhirGroupSlots.selected (groups c) ok r
  rw [slot] at width hit
  exact one w ctx a js r _ (member t (.inl r)) width hit

include ok in
theorem four (mask : WhirOpeningRows.Flat) :
    (WhirHonestBase.opening w ctx t a mask js).paths = List.ofFn (pathOf w ctx a js) := by
  have mapped : (WhirHonestBase.opening w ctx t a mask js).paths =
      t.keys.map (byKey w ctx t a js) := by
    have h := List.map_ofFn (f := t.keys.get) (g := byKey w ctx t a js)
    rw [List.ofFn_get] at h
    exact h.symm
  rw [mapped,keys c ok]
  simp only [List.map_cons,List.map_nil,single w ctx c t a js ok]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPathGroups
