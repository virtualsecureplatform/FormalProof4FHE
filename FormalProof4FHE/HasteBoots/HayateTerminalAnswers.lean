module
public import FormalProof4FHE.HasteBoots.HayateStageLimits
public import FormalProof4FHE.HasteBoots.HayateDeferredTop

@[expose] public section
/-!
# Reusing terminal values in a deferred declaration

The early messages contain raw words. The sparse declaration is
canonical. Use equality in the field at every lane and require that
every reference names a real stage, column and query.
-/
namespace FormalProof4FHE.HasteBoots.HayateTerminalAnswers

open WhirProofBytes (word Vec)
open WhirMultiProof (Raw baseValue)
open NativeFields (goldilocksModulus)
open NativePrefixCodec (Codec vector fixed)
open HayateAtomic (F)
open HayateReadRows (Plan)
open HayateDeferredLayout (Source item sub)
open HayateDeferredStages (Valid Slot Pos queries ntt original forTable column)
open HayateDeferredParser (dimension)
open HayateDeferredTop (TrueAnswers logical)
open WhirBatchFold (Bank)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 17000

abbrev Row := Vec Raw
abbrev Column := Vec Row
abbrev Group := Vec Column
abbrev Answers := ℕ → ℕ → ℕ → Row → Prop

def row := vector word
def rows := vector row
def group := vector rows
def groups := vector group

def field (w : Row) (lane : Fin 8) : F := baseValue (item w lane.val 0)

theorem reduced (x y : Raw) (bound : y.val < goldilocksModulus) :
    baseValue x = baseValue y ↔ x.val % goldilocksModulus = y.val := by
  change (x.val : ZMod goldilocksModulus) = (y.val : ZMod goldilocksModulus) ↔ _
  rw [← (ZMod.val_injective goldilocksModulus).eq_iff,ZMod.val_natCast,ZMod.val_natCast_of_lt bound]

variable {r : ℕ} {p : Plan r} {lift : Bool} (u : Source p)

abbrev Data := ∀ (s : Slot u), Pos u s → Fin (queries u s).val.length → Fin 8 → F

def recorded : Data u := fun s j q => field (sub (sub (original u s) j.val) q.val)

def computed (h : Valid u lift) (a : Bank F r) : Data u := fun s j q =>
  let t := (column u s (h.stage s) j).table
  logical p a (dimension lift) (ntt u s).isSome (queries u s).val[q.val] t (forTable u t)

/-- A reference outside any of the three lists fails this test. -/
def useAt (v : Data u) : Answers := fun i t k w =>
  w.val.length = 8 ∧
    ∃ (s : Slot u) (j : Pos u s) (q : Fin (queries u s).val.length),
      s.val = i ∧ j.val = t ∧ q.val = k ∧ v s j q = field w

theorem at_index (v : Data u) (s : Slot u) (j : Pos u s)
    (q : Fin (queries u s).val.length) (w : Row) :
    useAt u v s.val j.val q.val w ↔ w.val.length = 8 ∧ v s j q = field w := by
  constructor
  · rintro ⟨n,s',j',q',hs,hj,hq,h⟩
    obtain rfl := Fin.ext hs
    obtain rfl := Fin.ext hj
    obtain rfl := Fin.ext hq
    exact ⟨n,h⟩
  exact fun ⟨n,h⟩ => ⟨n,s,j,q,rfl,rfl,rfl,h⟩

theorem all_rows {a : Bank F r} {h : Valid u lift} (ok : TrueAnswers a u h) :
    recorded u = computed u h a := by
  funext s j q lane
  exact (ok s j q lane).symm

theorem transport {a : Bank F r} {h : Valid u lift} (ok : TrueAnswers a u h)
    (test : Answers → Prop) (read : test (useAt u (recorded u))) :
    test (useAt u (computed u h a)) := by
  rw [← all_rows u ok]
  exact read

def Each {A : Type} (n : ℕ) (v : Vec A) (test : ℕ → A → Prop) :=
  v.val.length = n ∧ ∀ i : Fin v.val.length, test i.val v.val[i.val]

theorem each_iff {A : Type} (n : ℕ) (v : Vec A) (test : ℕ → A → Prop) :
    Each n v test ↔ v.val.length = n ∧ ∀ i < n, ∃ x, v.val[i]? = some x ∧ test i x := by
  constructor
  · rintro ⟨eq,ok⟩
    refine ⟨eq,?_⟩
    intro i hi
    have lt : i < v.val.length := by omega
    exact ⟨_,List.getElem?_eq_getElem lt,ok ⟨i,lt⟩⟩
  rintro ⟨eq,ok⟩
  refine ⟨eq,fun i => ?_⟩
  obtain ⟨x,h,e⟩ := ok i.val (by omega)
  rw [List.getElem?_eq_getElem i.isLt] at h
  rw [Option.some.inj h]
  exact e

end
end FormalProof4FHE.HasteBoots.HayateTerminalAnswers
