module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuthLeaves
public import FormalProof4FHE.HasteBoots.NativeProgramComposition

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuthBase
open InputIndexedOracle (World)
open WhirGroupSlots (Row Table Accepted Key grouped member root)
open WhirProofProgram (Base base each verify ensure)
open WhirForkExecution (Check next)
open WhirCacheAgreement (Commitments)
open WhirNativeFractionInstanceGroups (groups keys slot)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirMultiProof (plain)
open NativeRootMessage (Digest)
noncomputable section

variable (c : Commitments) (t : Table) (mr : Digest) (js : List ℕ) (b : Base)

def row (r : Row) := verify (fun i => plain c.ctx i) (fun i (_ : Fin 1) => b.blocks js r i)
  (c.roots r) 15 js (b.paths[r.val]?.getD [])

def mask := ensure (b.masks.length = js.length) <|
  verify (fun i => plain c.ctx i) (WhirOpeningRows.lanes (b.mask js)) mr 15 js b.maskPath

def byKey (k : Key) (j : ℕ) :=
  verify (fun i => plain c.ctx i) (grouped t (b.blocks js) k)
    (root (groups c) k) 15 js (b.paths[j]?.getD [])

theorem one (r : Row) (n : ℕ) (owner : ℕ → Row) (len : n = 1) (hit : owner 0 = r) :
    verify (fun i => plain c.ctx i) (fun i (j : Fin n) => b.blocks js (owner j.val) i)
        (c.roots r) 15 js (b.paths[r.val]?.getD []) = row c js b r := by
  subst n
  have eq : (fun i (j : Fin 1) => b.blocks js (owner j.val) i) =
      (fun i (_ : Fin 1) => b.blocks js r i) := by
    funext i j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact congrArg (fun x => b.blocks js x i) hit
  rw [eq]; rfl

theorem single (ok : Accepted (groups c) t) (r : Row) :
    byKey c t js b (.inl r) r.val = row c js b r := by
  have width := ((WhirGroupSlots.complete (groups c) ok).2 r).2.1
  have hit := WhirGroupSlots.selected (groups c) ok r
  rw [slot] at width hit
  exact one c js b r _ (member t (.inl r)) width hit

def entries (ks : List Key) := each
  (fun j : Fin ks.length => byKey c t js b (ks.get j) j.val) (List.finRange ks.length)

def keyChecks (f : Key → ℕ → Check Unit) (ks : List Key) :=
  (List.finRange ks.length).map (fun j => f (ks.get j) j.val)

theorem eachMapped {A : Type} (f : A → Check Unit) (xs : List A) :
    each f xs = each id (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [each,List.map_cons,id,ih]

theorem canonicalChecks (f : Key → ℕ → Check Unit) :
    keyChecks f [.inl 0,.inl 1,.inl 2,.inl 3] =
      [f (.inl 0) 0,f (.inl 1) 1,f (.inl 2) 2,f (.inl 3) 3] := by rfl

theorem four (ok : Accepted (groups c) t) :
    entries c t js b t.keys = each (row c js b) [0,1,2,3] := by
  unfold entries
  rw [eachMapped,eachMapped (row c js b)]
  apply congrArg (each id)
  change keyChecks (byKey c t js b) t.keys = _
  rw [keys c ok,canonicalChecks]
  exact congrArg (fun f : Row → Check Unit => [f 0,f 1,f 2,f 3])
    (show (fun r => byKey c t js b (.inl r) r.val) = row c js b from funext (single c t js b ok))

theorem thenNext {A B C : Type} (p : Check A) (f : A → Check B) (g : B → Check C) :
    next (next p f) g = next p (fun x => next (f x) g) := by
  unfold WhirForkExecution.next
  rw [NativeProgramComposition.bind_assoc]
  congr 1
  funext x
  cases x <;> rfl

def chain (work : Row → Check Unit) (tail : Check Unit) : List Row → Check Unit
  | [] => tail
  | i::is => next (work i) fun _ => chain work tail is

theorem seq (work : Row → Check Unit) (tail : Check Unit) (is : List Row) :
    next (each work is) (fun _ => tail) = chain work tail is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [each,thenNext,ih,chain]

theorem reduce (ok : Accepted (groups c) t) :
    base (groups c) c mr t js b =
      ensure (∀ r, (b.rows r).length = js.length)
        (chain (row c js b) (mask c mr js b) [0,1,2,3]) := by
  have eq : base (groups c) c mr t js b = ensure (∀ r, (b.rows r).length = js.length)
    (next (entries c t js b t.keys) (fun _ => mask c mr js b)) := rfl
  rw [eq,four c t js b ok,seq]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuthBase
