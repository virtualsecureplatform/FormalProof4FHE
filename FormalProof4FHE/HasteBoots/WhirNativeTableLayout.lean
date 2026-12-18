module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeComparisons

@[expose] public section
/-! Compute the first-occurrence layout of registered comparison tables.
Use small finite tags to avoid evaluating equality on entire field tables. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeTableLayout
open WhirLookupLayout (Key unique insertKey Req Rep heights rep baseAt)
open WhirHonestNativeLookup (keys brSizes ksSizes)
open WhirHonestNativeComparisons (br ks rotation switching)
open NativeFields (Goldilocks)
noncomputable section

def rotationTag (i : Fin brSizes.length) : Fin 3 :=
  if i.val % 9 < 4 then 0 else if i.val % 9 < 8 then 1 else 2

def switchingTag (i : Fin ksSizes.length) : Fin 5 :=
  if i.val = 0 then 0 else if i.val < 6 then 1 else if i.val = 6 then 2
  else if i.val < 12 then 3 else 4

def rotationSize : Fin 3 → ℕ := ![257,256,1021]
def switchingSize : Fin 5 → ℕ := ![32,64,64,64,31]

def rotationKey (g : Fin 3) : Key :=
  ⟨1,List.ofFn fun j : Fin (rotationSize g) => rotation (![0,4,8] g) j.val⟩

def switchingKey (g : Fin 5) : Key :=
  ⟨1,List.ofFn fun j : Fin (switchingSize g) => switching (![0,1,6,7,12] g) j.val⟩

theorem rotationKeys : keys br = List.ofFn (rotationKey ∘ rotationTag) := by
  unfold keys
  congr 1
  funext i
  fin_cases i <;> rfl

theorem switchingKeys : keys ks = List.ofFn (switchingKey ∘ switchingTag) := by
  unfold keys
  congr 1
  funext i
  fin_cases i <;> rfl

theorem rotationInjective : Function.Injective rotationKey := by
  have inj : ∀ i j, rotationSize i = rotationSize j → i = j := by decide
  intro i j eq
  apply inj
  have same := congrArg (fun k : Key => k.table.length) eq
  simpa only [rotationKey,List.length_ofFn] using same

/-- Middle switching tables have the same height. Entries 1 and 58
separate the three thresholds 0, 28, and 31. -/
private def switchMark (k : Key) :=
  (k.table.length,((k.table[1]?.getD [])[2]?.getD 0).val,
    ((k.table[58]?.getD [])[2]?.getD 0).val)

theorem switchingInjective : Function.Injective switchingKey := by
  have inj : ∀ i j, switchMark (switchingKey i) = switchMark (switchingKey j) → i = j := by
    decide +kernel
  exact fun _ _ eq => inj _ _ (congrArg switchMark eq)

private def addTag {n : ℕ} (ts : List (Fin n)) (g : Fin n) :=
  if g ∈ ts then ts else ts ++ [g]

private theorem uniqueMap {n : ℕ} (key : Fin n → Key) (inj : Function.Injective key)
    (ts acc : List (Fin n)) :
    (ts.map key).foldl insertKey (acc.map key) = (ts.foldl addTag acc).map key := by
  induction ts generalizing acc with
  | nil => rfl
  | cons g ts ih =>
    have step : insertKey (acc.map key) (key g) = (addTag acc g).map key := by
      have mem : key g ∈ acc.map key ↔ g ∈ acc := by simp [inj.eq_iff]
      by_cases h : g ∈ acc <;> simp [insertKey,addTag,mem,h]
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,step,ih]

theorem rotationUnique : unique (keys br) = List.ofFn rotationKey := by
  have order : (List.ofFn rotationTag).foldl addTag [] = List.ofFn (id : Fin 3 → Fin 3) := by decide
  rw [rotationKeys,unique,← List.map_ofFn]
  exact (uniqueMap rotationKey rotationInjective _ []).trans (by rw [order,List.map_ofFn,Function.comp_id])

theorem switchingUnique : unique (keys ks) = List.ofFn switchingKey := by
  have order : (List.ofFn switchingTag).foldl addTag [] = List.ofFn (id : Fin 5 → Fin 5) := by decide
  rw [switchingKeys,unique,← List.map_ofFn]
  exact (uniqueMap switchingKey switchingInjective _ []).trans (by rw [order,List.map_ofFn,Function.comp_id])

private theorem readKey {n : ℕ} {xs : List Key} {f : Fin n → Key}
    (eq : xs = List.ofFn f) (i : Fin xs.length) (j : Fin n) (same : i.val = j.val) :
    xs.get i = f j := by
  subst xs
  rw [List.get_ofFn]
  exact congrArg f (Fin.ext same)

def requestBase (xs : List Key) (i : Req xs) := baseAt (heights xs) (rep xs i)

private theorem taggedBase {n m : ℕ} {xs : List Key} {key : Fin n → Key}
    {tag : Fin m → Fin n} (size : Fin n → ℕ)
    (all : xs = List.ofFn (key ∘ tag)) (groups : unique xs = List.ofFn key)
    (inj : Function.Injective key) (sz : ∀ g, (key g).table.length = size g)
    (i : Req xs) (j : Fin m) (same : i.val = j.val) :
    requestBase xs i = baseAt size (tag j) := by
  have len : (unique xs).length = n := by rw [groups,List.length_ofFn]
  let g : Fin n := ⟨(rep xs i).val,by rw [← len]; exact (rep xs i).isLt⟩
  have eq : g = tag j := by
    apply inj
    rw [← readKey groups (rep xs i) g rfl,WhirLookupLayout.matched,readKey all i j same]
    rfl
  rw [← eq,requestBase,baseAt,baseAt]
  apply Finset.sum_congr rfl
  intro k _
  rw [heights,← sz,readKey groups _ (Fin.castLE g.isLt.le k) rfl]

private theorem taggedLength {n : ℕ} {xs : List Key} {key : Fin n → Key}
    (size : Fin n → ℕ) (groups : unique xs = List.ofFn key)
    (sz : ∀ g, (key g).table.length = size g) :
    WhirLookupLayout.length xs = ∑ g, size g := by
  have len : (unique xs).length = n := by rw [groups,List.length_ofFn]
  refine Fintype.sum_equiv (finCongr len) _ _ ?_
  intro g
  rw [heights,← sz,readKey groups _ (finCongr len g) rfl]

theorem rotationLength : WhirLookupLayout.length (keys br) = 1534 := by
  rw [taggedLength rotationSize rotationUnique (fun g => List.length_ofFn)]
  decide +kernel

theorem switchingLength : WhirLookupLayout.length (keys ks) = 255 := by
  rw [taggedLength switchingSize switchingUnique (fun g => List.length_ofFn)]
  decide +kernel

def rotationOffset (i : ℕ) := if i%9 < 4 then 0 else if i%9 < 8 then 257 else 513
def switchingOffset (i : ℕ) :=
  if i = 0 then 0 else if i < 6 then 32 else if i = 6 then 96 else if i < 12 then 160 else 224

theorem rotationBase (i : Req (keys br)) :
    requestBase (keys br) i = rotationOffset i.val := by
  let j : Fin brSizes.length := ⟨i.val,i.isLt.trans_le List.length_ofFn.le⟩
  rw [taggedBase rotationSize rotationKeys rotationUnique rotationInjective
    (fun g => List.length_ofFn) i j rfl]
  exact (by decide +kernel : ∀ t, baseAt rotationSize (rotationTag t) = rotationOffset t.val) j

theorem switchingBase (i : Req (keys ks)) :
    requestBase (keys ks) i = switchingOffset i.val := by
  let j : Fin ksSizes.length := ⟨i.val,i.isLt.trans_le List.length_ofFn.le⟩
  rw [taggedBase switchingSize switchingKeys switchingUnique switchingInjective
    (fun g => List.length_ofFn) i j rfl]
  exact (by decide +kernel : ∀ t, baseAt switchingSize (switchingTag t) = switchingOffset t.val) j

end
end FormalProof4FHE.HasteBoots.WhirNativeTableLayout
