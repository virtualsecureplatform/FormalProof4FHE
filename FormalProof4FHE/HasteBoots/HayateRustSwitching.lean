module
public import FormalProof4FHE.HasteBoots.HayateRustFactor
public import FormalProof4FHE.HasteBoots.HayatePackedExtraction
@[expose] public section

/-!
# The switching input and extraction equations at their sampled points

The known-input test compares a radix reconstruction against the
negated first half of the handoff. Extraction uses one private
table and two public tables computed from that same handoff.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSwitching

open HayateAtomic (F V)
open HayateMatrix (Point Table Certificate)
open HayateAffine (literal)
open HayatePackedSource (compile position)
open HayatePackedOrder (halves small)
open HayateTransform (Pair Index)
open HayateLocations (keyCount keyDigit increment)
open HayateDeferredStages (Valid stages forTable)
open HayateDeferredTop (logical)
open HayateDeferredLayout (Source)
open HayateReadRows (Plan)
open HayateGeometry (Switching)
open HayateHadamard (Factor)
open HayateRustCertificate (FromOpening certificate)
open HayateRustLanes (Served)
open HayateRustFactor (compiled value Plain raw variable_value)
open HayateKeyMap (digit reconstructed)
open HayatePackedSwitching (input)
open HayatePackedExtraction (select tables)
open Protocol13NoPowSecurity (GoldPbsOutput)
open WhirBatchFold (Bank)

open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {k r d n : ℕ} {p : Plan (keyCount k)} {u : Source p}
    {g : Fin k} {pt : Point 8} {acc : Pair} {out : GoldPbsOutput} {ans : V}
def supplied (f : Pair) : Table 8 := fun c l =>
  let x := small.symm (position c l)
  f x.1 x.2

def offset (acc : Pair) : Table 8 := supplied fun _ i => -acc false i
def mask (acc : Pair) (out : GoldPbsOutput) : Table 8 :=
  supplied fun b i => (select acc out b i).1
def target (acc : Pair) (out : GoldPbsOutput) : Table 8 :=
  supplied fun b i => (select acc out b i).2

theorem constant (a : Bank F r) (x : F) : value d a (literal x) = x := by
  simp [value,literal]

theorem known (f : Pair) (a : Bank F r) :
    (compile (d := d) (halves fun b i => literal (f b i))).table a = supplied f := by
  funext c l
  rw [compiled]
  exact constant a _

def digits (g : Fin k) (j : Fin 13) := compile (halves fun b i => digit g b j i)
def power (j : Fin 13) : F := ((32 : ℕ) : F)^j.val

theorem reconstruction (a : Bank F (keyCount k)) (g : Fin k) (acc : Pair) :
    (input g acc).table a =
      (∑ j, power j • (digits g j).table a) - offset acc := by
  funext c l
  simp only [input,compiled,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    digits,halves,reconstructed,map_sum,map_smul,map_sub,constant,offset,supplied,power]

theorem evaluated (pt : Point 8) (a : Bank F (keyCount k)) (g : Fin k) (acc : Pair) :
    pt.fold ((input g acc).table a) =
      (∑ j, power j • pt.fold ((digits g j).table a)) - pt.fold (offset acc) := by
  rw [reconstruction]
  change HayateMatrix.linear pt (_ - _) =
    (∑ j, power j • HayateMatrix.linear pt ((digits g j).table a)) -
      HayateMatrix.linear pt (offset acc)
  rw [map_sub,map_sum]
  simp only [map_smul]
theorem opened (ok : Valid u false) (shape : Switching k p) (g : Fin k) (j : Fin 13)
    (paid : Served u ok false (26*g.val+j.val) pt ans) (lane : Fin 8) :
    FromOpening ((stages u ok).request 11) 11 (ans lane)
      (fun a => pt.fold ((digits g j).table a) lane) := by
  have plain : Plain false (keyDigit g j) (halves fun b i => digit g b j i) := by
    intro a b i
    rw [HayatePackedOrder.half,digit,variable_value,raw]
  obtain ⟨i,q,eq,rfl,all⟩ := paid
  have layout : u.layout = none := by
    have z := ok.grouped
    cases he : u.layout <;> simp [he] at z ⊢
  have addr : (i.cast shape.count).cast shape.size.symm = keyDigit g j := Fin.ext eq
  apply (all lane).congr rfl
  intro a
  rw [digits,plain.evaluation]
  simp only [forTable,layout,Option.map_none,logical,HayateDeferredParser.dimension,
    Bool.false_eq_true,↓reduceIte,HayateGeometryAnswers.single a shape,addr]

theorem input_certificate (ok : Valid u false) (shape : Switching k p)
    (rows : Fin 13 → V)
    (paid : ∀ j, Served u ok false (26*g.val+j.val) pt (rows j))
    (equal : ∑ j, power j • rows j = pt.fold (offset acc)) :
    Nonempty (Certificate (input g acc) ((stages u ok).request 11) pt 0) := by
  apply certificate
  intro lane
  have h := FromOpening.sum Finset.univ (fun j => power j * rows j lane)
    (fun j a => power j * pt.fold ((digits g j).table a) lane)
    (fun j _ => (opened ok shape g j (paid j) lane).scale (power j))
  apply (h.sub (FromOpening.fixed (pt.fold (offset acc) lane))).congr
  · rw [← equal]
    simp only [Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_self]
  intro a
  rw [evaluated]
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
theorem public_certificate (ok : Valid u false) (pt : Point 8) (f : Pair) :
    Nonempty (Certificate (compile (d := 11) (halves fun b i => literal (f b i)))
      ((stages u ok).request 11) pt (pt.fold (supplied f))) := by
  apply certificate
  intro lane
  apply (FromOpening.fixed _).congr rfl
  intro a
  rw [known]

theorem extraction_certificate (ok : Valid u false) (shape : Switching k p)
    (answers : Factor 1 → V)
    (paid : ∀ j, Served u ok false (26*g.val+13) pt (answers (.inl (some j))))
    (first : ∀ j, answers (.inr j) = pt.fold (mask acc out))
    (last : answers (.inl none) = pt.fold (target acc out)) (j : Factor 1) :
    Nonempty (Certificate (tables g acc out j) ((stages u ok).request 11) pt (answers j)) := by
  rcases j with ((_ | j) | j)
  · rw [last]
    exact public_certificate ok pt (fun b i => (select acc out b i).2)
  · have plain : Plain false (increment g) (halves (HayateKeyMap.value g)) := by
      intro a b i
      rw [HayatePackedOrder.half,HayateKeyMap.value,variable_value,raw]
    exact HayateRustFactor.key ok shape plain (paid j)
  rw [first]
  exact public_certificate ok pt (fun b i => (select acc out b i).1)
end
end FormalProof4FHE.HasteBoots.HayateRustSwitching
