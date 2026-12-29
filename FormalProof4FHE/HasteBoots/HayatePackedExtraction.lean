module
public import FormalProof4FHE.HasteBoots.HayatePackedSwitching

@[expose] public section
/-!
# The extraction mask and public target

The scalar at zero uses the first mask word. Index i from 1
through 727 selects the negated word at position 1024-i. The
first coefficient of the second half uses the ciphertext body,
the handoff and the public LUT bias. All other pairs are zero.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedExtraction

open HayateRadix (F p)
open HayateAffine (literal)
open HayatePackedOrder (small halves)
open HayateLocations (Version keyCount)
open HayateKeyMap (value)
open HayateTransform (Index Pair Key)
open HayatePackedSwitching (pub free_value)
open HayateNative (Product)
open NativeKeySwitch (zeroIndex)
open Protocol13NoPowSecurity (GoldPbsInstance GoldPbsOutput)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {k : ℕ} (v : Version) (sk : Key) (g : Fin k) (acc : Pair) (out : GoldPbsOutput)

def select (acc : Pair) (out : GoldPbsOutput) (b : Bool) (i : Index) : F × F :=
  if i.val = 0 then
    if b then (1,out.body - acc true zeroIndex - ((p/8 : ℕ) : F))
    else (1,out.mask 0)
  else if h : b = false ∧ 1024-i.val < 728 then
    (1,-out.mask ⟨1024-i.val,h.2⟩)
  else (0,0)

theorem reverse (i : Fin 728) (hi : i.val ≠ 0) :
    select acc out false ⟨1024-i.val,by omega⟩ = (1,-out.mask i) := by
  have lt : 1024-(1024-i.val) < 728 := by omega
  simp only [select,ite_eq_right (show 1024-i.val ≠ 0 by omega),lt,and_self,↓reduceDIte]
  have eq : (⟨1024-(1024-i.val),lt⟩ : Fin 728) = i :=
    Fin.ext (show 1024-(1024-i.val) = i.val by omega)
  rw [eq]

theorem unused (b : Bool) (i : Index) (nz : i.val ≠ 0) (omitRow : b = true ∨ i.val ≤ 296) :
    select acc out b i = (0,0) := by
  unfold select
  have h : ¬ (b = false ∧ 1024-i.val < 728) := by
    rintro ⟨rfl,_⟩
    rcases omitRow with no | small
    · contradiction
    omega
  rw [ite_eq_right nz,dite_eq_right h]

def tables (g : Fin k) (acc : Pair) (out : GoldPbsOutput) :=
  HayatePackedFactors.product (n := 7)
    (halves (value g)) (halves fun b i => literal (select acc out b i).1)
      (halves fun b i => literal (select acc out b i).2)

theorem cell (a : Product (keyCount k) 11 7) (eq : a.tables = tables g acc out)
    (b : Bool) (i : Index) {m t : F} (h : select acc out b i = (m,t)) :
    HayateAffine.product (pub v k sk) a (value g b i) (literal m) (literal t) := by
  unfold tables at eq
  apply HayatePackedFactors.single _ _ _ _ _ eq (small (b,i))
  · simp only [HayatePackedOrder.half,free_value]
  · simp only [HayatePackedOrder.half,h,HayatePackedSource.const]
  simp only [HayatePackedOrder.half,h,HayatePackedSource.const]

open HayatePackedSwitching (product input input_cell)
open HayateRegistry (Registry)

theorem layout {d e : ℕ} (size : k+1 ≤ 1024) (gate : Fin (k+1)) (st : GoldPbsInstance)
    (s : Registry (keyCount (k+1)) 11 d 12 (10+e)) (digits : HayateMapping.Switch gate s)
    (a : Product (keyCount (k+1)) 11 7) (eq : a.tables = tables gate acc out) :
    HayateKeyMap.Layout (pub v (k+1) st.key.switching) (product v size) s
      (input gate acc) a gate st acc out := by
  refine ⟨digits,fun b i => input_cell _ _ _ b i _,
    fun b i => HayatePackedSwitching.cell _ _ _ _ b i,?_,?_,?_⟩
  · exact cell v _ _ _ _ a eq false zeroIndex rfl
  · intro i h
    exact cell v _ _ _ _ a eq false _ (reverse _ _ i h)
  exact cell v _ _ _ _ a eq true zeroIndex rfl

end
end FormalProof4FHE.HasteBoots.HayatePackedExtraction
