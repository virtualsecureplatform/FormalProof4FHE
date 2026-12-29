module
public import FormalProof4FHE.HasteBoots.HayateGateProjection

@[expose] public section
/-!
# Locating each lookup source in the ordered request

The direct v16 path can omit a repeated commitment. All other
paths keep their gate-major positions. The two cases share a
single statement about the actual table number at each position.
-/
namespace FormalProof4FHE.HasteBoots.HayateSourceOrder

open HayateReadRows (Plan)
open HayateStageOrder
open HayateLocations (Version)
open HayateStageView (equal)
open HayateTerminalMessages (start)
open HayateFirstSource (count ids table kept pos)
open HayateGateProjection (whereAt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

variable {α : Type} {r k d j g : ℕ} {lift : Bool} {v : Version}

theorem length (k : ℕ) (f : ℕ → List α) (size : ∀ i, (f i).length = d) :
    (across k f).length = d*k := by
  induction k with
  | zero => simp [across]
  | succ k ih =>
    unfold across at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,ih,
      size,Nat.mul_succ]

theorem at_gate (f : ℕ → List α) (size : ∀ i, (f i).length = d) (hg : g < k) (hj : j < d) :
    (across k f)[d*g+j]? = (f g)[j]? := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step : across (k+1) f = across k f ++ f k := by
      rw [across,across,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [step]
    by_cases eq : g = k
    · subst g
      rw [List.getElem?_append_right (by rw [length k f size]; omega),length k f size,
        Nat.add_sub_cancel_left]
    have lt : g < k := by omega
    have le := Nat.mul_le_mul_left d lt
    rw [Nat.mul_succ] at le
    rw [List.getElem?_append_left (by rw [length k f size]; omega),ih lt]

theorem block_at (s : ℕ) (h : j < d) : (block s d)[j]? = some (s+j) := by
  rw [List.getElem?_eq_getElem (by simpa [block] using h)]
  simp [block]

def number (base digits first j : ℕ) :=
  if j < digits then base+j else base+first+(j-digits)

theorem at_source (stride digits first len : ℕ) (hg : g < k) (hj : j < digits+len) :
    (sources k stride digits first len)[(digits+len)*g+j]? =
      some (number (stride*g) digits first j) := by
  rw [sources,at_gate _ (fun _ => by simp [block]) hg hj]
  rw [number]
  split
  · next h =>
    rw [List.getElem?_append_left (by simpa [block] using h),block_at _ h]
  · next h =>
    rw [List.getElem?_append_right (by simp [block]; omega)]
    have size (a : ℕ) : (block a digits).length = digits := by simp [block]
    rw [size,block_at _ (by omega)]

def actual (v : Version) (lift : Bool) (k g j : ℕ) :=
  if lift then number (width v*g) 16 (if direct v k then 34 else width v-2) j
  else number (26*g) 13 (if direct v k then 27 else 14) j

def all (v : Version) (lift : Bool) (k : ℕ) :=
  if lift then parts v k else keyParts v k

def retained (p : Plan r) (v : Version) (lift : Bool) (k : ℕ) :=
  selected (direct v k) (equal p) (all v lift k)

theorem source (v : Version) (hg : g < k) (hj : j < count lift) :
    (all v lift k)[count lift*g+j]? = some (actual v lift k g j) := by
  cases lift
  · exact at_source 26 13 _ 12 hg hj
  exact at_source (width v) 16 _ 2 hg hj

theorem direct_iff : direct v k = true ↔ v = .fused ∧ k = 1 := by
  cases v <;> simp [direct]

theorem solo (hg : g < 1) (lift : Bool) : actual .fused lift 1 g j = table lift j := by
  have : g = 0 := by omega
  subst g
  cases lift <;> simp [actual,table,direct,number,width] <;> split <;> omega

theorem located (p : Plan r) (hg : g < k) (hj : j < count lift)
    (bound : actual v lift k g j < p.count) :
    ∃ t, (retained p v lift k)[whereAt p v lift k g j]? = some t ∧
      t ∈ all v lift k ∧ (t = actual v lift k g j ∨ direct v k = true) ∧
      equal p t (actual v lift k g j) = true := by
  by_cases one : direct v k = true
  · obtain ⟨rfl,rfl⟩ := direct_iff.mp one
    rw [solo hg] at bound
    rw [retained,whereAt,one,ite_eq_left rfl,solo hg]
    have e : all .fused lift 1 = ids lift := rfl
    rw [e]
    obtain ⟨t,h,same⟩ := HayateFirstSource.located _ (HayateFirstSource.present lift j hj) bound
    have mem : t ∈ kept p (ids lift) := List.mem_of_getElem? h
    exact ⟨t,h,((HayateStageCost.retain ..).mp mem).1,.inr rfl,same⟩
  have sent := source v hg hj
  rw [retained,selected,whereAt,ite_eq_right one,ite_eq_right one]
  exact ⟨_,sent,List.mem_of_getElem? sent,.inl rfl,HayateFirstSource.header.mpr ⟨bound,bound,rfl⟩⟩

def requests (v : Version) (lift : Bool) (k : ℕ) (same : Same) :=
  if lift then rotation v k same else switching v k same

theorem lookup (p : Plan r) (v : Version) (lift : Bool) (k : ℕ) :
    (requests v lift k (equal p))[start lift k+2]? = some ⟨retained p v lift k,1,false⟩ := by
  cases lift
  · let front := across k fun g => [Request.mk (block (26*g) 13) 1 false]
    have len : front.length = k := (length (d := 1) k _ (fun _ => rfl)).trans (one_mul k)
    simp only [requests,Bool.false_eq_true,↓reduceIte,switching,start,List.append_assoc]
    rw [List.getElem?_append_right (by change front.length ≤ k+2; omega)]
    rw [show front.length = k from len,Nat.add_sub_cancel_left]
    rfl
  rfl

end
end FormalProof4FHE.HasteBoots.HayateSourceOrder
