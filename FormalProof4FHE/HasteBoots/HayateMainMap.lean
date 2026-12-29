module
public import FormalProof4FHE.HasteBoots.HayateAffine

@[expose] public section
/-!
# Shared digit, product and padding checks for the rotation layouts

Every lookup and transformed product reads the same sixteen digit
sources. The two factors for half h use h*8 through h*8+7.
Physical increment rows can contain arbitrary witnesses in rounds
728 through 767. Their public zero multipliers suffice. The final
256 rotations have no physical row and expand to zero.
-/
namespace FormalProof4FHE.HasteBoots.HayateMainMap

open HayateRadix (F)
open HayateLocations (Version count chunk inner)
open HayateRouting (native)
open HayateAffine (Expr Public variableAt literal transform eval agrees)
open HayateTransform (ntt diff Index Pair)
open HayateProjection (halves)
open HayateGate (Round Padded BlindRows slot)
open HayateBundles (Tuple)
open HayateRegistry (Registry)
open HayateHadamard (Data)
open Protocol13NoPowSecurity (GoldPbsInstance)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {k g e : ℕ} (v : Version) (gate : Fin k)

abbrev Term (v : Version) (k : ℕ) := Expr (count v k) 18

def byte (j : Round) (b : Bool) (h : Fin 8) (i : Index) : Term v k :=
  variableAt (HayateLocations.digit v gate b h (chunk j)) (inner (slot j) i)

def delta (j : Round) (b : Bool) (i : Index) : Term v k :=
  ∑ h : Fin 8, ((256 : ℕ) : F)^h.val • byte v gate j b h i

def value (j : Padded) (b : Bool) (i : Index) : Term v k :=
  if h : j.val < 768 then
    variableAt (HayateLocations.product v gate b ⟨j.val/256,by omega⟩) (inner j i)
  else 0

def rows (u : Tuple (count v k)) : BlindRows :=
  ⟨HayateMapping.digits v gate u,fun j b i => eval 18 u (value v gate j b i)⟩

theorem digit (u : Tuple (count v k)) (j : Round) (b : Bool) (h : Fin 8) (i : Index) :
    eval 18 u (byte v gate j b h i) = (rows v gate u).digits j b h i :=
  HayateAffine.read _ _ _ _

theorem joined (u : Tuple (count v k)) (j : Round) (b : Bool) (i : Index) :
    eval 18 u (delta v gate j b i) = diff ((rows v gate u).digits j) b i := by
  simp only [delta,map_sum,map_smul,digit,smul_eq_mul,diff,HayateRadix.join]

theorem absent (u : Tuple (count v k)) (j : Padded) (hj : 768 ≤ j.val) :
    (rows v gate u).products j = 0 := by
  funext b i
  simp [rows,value,Nat.not_lt.mpr hj]

variable {v} {gate : Fin (k+1)} {pub : Public (count v (k+1))}
    {s : Registry (count v (k+1)) 18 g 17 (20+e)}
    {m : Data (count v (k+1)) 18 17 16 k} {st : GoldPbsInstance}

structure Common (pub : Public (count v (k+1))) (m : Data (count v (k+1)) 18 17 16 k)
    (s : Registry (count v (k+1)) 18 g 17 (20+e))
    (gate : Fin (k+1)) (st : GoldPbsInstance) : Prop where
  digits : HayateMapping.Main v gate s
  product : ∀ j b i, HayateAffine.sum pub m gate
    (fun h => transform (byte v gate j (halves.symm h).1 (halves.symm h).2) i)
    (fun h => literal (ntt (st.key.blind j (halves.symm h).1 (halves.symm h).2 b) i))
    (transform (value v gate (slot j) b) i)

theorem main (layout : Common (v := v) pub m s gate st)
    (addr : s.layout = HayateStack.roundOuter e) (size : k+1 ≤ 2^e)
    {u : Tuple (count v (k+1))} (base : native 18 u) (key : agrees 18 u pub) :
    HayateGate.Main m s.data u gate st (rows v gate u) := by
  refine ⟨layout.digits.read addr size base,?_⟩
  intro j b i
  have h := (layout.product j b i).atRow key
  simp only [HayateAffine.eval_transform,HayateAffine.const,digit] at h
  exact h

def PaddedTail (pub : Public (count v (k+1))) (m : Data (count v (k+1)) 18 17 16 k)
    (gate : Fin (k+1)) :=
  ∀ j : Padded, 728 ≤ j.val → j.val < 768 → ∀ b i, ∃ x,
    HayateAffine.sum pub m gate x (fun _ => 0) (transform (value v gate j b) i)

theorem padding (layout : PaddedTail (v := v) pub m gate) {u : Tuple (count v (k+1))}
    (key : agrees 18 u pub) : HayateGate.PaddedKeys m u gate (rows v gate u) := by
  intro j hj
  by_cases stored : j.val < 768
  · right
    intro b i
    obtain ⟨x,h⟩ := layout j hj stored b i
    have row := h.atRow key
    simp only [map_zero,HayateAffine.eval_transform] at row
    exact ⟨_,row⟩
  exact Or.inl (absent v gate u j (by omega))

end
end FormalProof4FHE.HasteBoots.HayateMainMap
