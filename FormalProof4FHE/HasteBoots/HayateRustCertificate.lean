module
public import FormalProof4FHE.HasteBoots.HayateDeferredEval

@[expose] public section
/-!
# Constructing terminal certificates from the opened claims

Use the same finite linear combination twice, on the submitted
answers and on evaluations of an arbitrary base-field bank. Testing
it on single coefficients recovers the weight equality required by
`HayateMatrix.Certificate`. The construction needs no solution of the
opening equations, so it also applies to inconsistent submissions.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustCertificate

open HayateGoldSix (K)
open HayateAtomic (F V)
open HayateBase (up)
open HayateBatchFold (Requests)
open WhirBatchFold (Bank)
open HayateMatrix (Point Table Coeff Source Link Certificate applyTo)
open HayateDeferredEval (embed)
open MatrixFold (Cube)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

variable {s m r q w d n : ℕ} {req : Requests K s m r q w}
abbrev Slot (m q w : ℕ) := Fin m × Fin (q*w)

def mix (c f : Slot m q w → K) := ∑ i, c i * f i

def announced (req : Requests K s m r q w) (i : Slot m q w) := req.claims i.1 i.2
def evaluated (req : Requests K s m r q w) (d : ℕ) (a : Bank F r) (i : Slot m q w) :=
  req.values (embed a) d i.1 i.2

/-- A base-field answer and its action on an arbitrary bank are
    represented by a common affine combination of opening slots. -/
def FromOpening (req : Requests K s m r q w) (d : ℕ)
    (v : F) (f : Bank F r → F) :=
  ∃ (base : K) (c : Slot m q w → K),
    up v = base + mix c (announced req) ∧
    ∀ a, up (f a) = base + mix c (evaluated req d a)

variable {v u : F} {f g : Bank F r → F}

theorem FromOpening.fixed (v : F) : FromOpening req d v (fun _ => v) :=
  ⟨up v,0,by simp [mix],by simp [mix]⟩

theorem FromOpening.opened (i : Fin m) (j : Fin (q*w))
    (claim : req.claims i j = up v)
    (action : ∀ a, req.values (embed a) d i j = up (f a)) :
    FromOpening req d v f := by
  refine ⟨0,(fun p => if p = (i,j) then 1 else 0),?_,?_⟩
  · simp [mix,announced,claim]
  simp [mix,evaluated,action]

theorem FromOpening.add (x : FromOpening req d v f) (y : FromOpening req d u g) :
    FromOpening req d (v+u) (fun a => f a + g a) := by
  obtain ⟨b,c,x,h⟩ := x
  obtain ⟨e,l,y,k⟩ := y
  refine ⟨b+e,c+l,?_,?_⟩
  · simp only [map_add,x,y,mix,Pi.add_apply,add_mul,sum_add_distrib];ring
  intro a
  simp only [map_add,h,k,mix,Pi.add_apply,add_mul,sum_add_distrib];ring

theorem FromOpening.scale (x : FromOpening req d v f) (k : F) :
    FromOpening req d (k*v) (fun a => k*f a) := by
  obtain ⟨b,c,x,h⟩ := x
  refine ⟨up k*b,(fun i => up k * c i),?_,?_⟩
  · simp only [map_mul,x,mix,mul_add,mul_sum,mul_assoc]
  intro a
  simp only [map_mul,h,mix,mul_add,mul_sum,mul_assoc]

theorem FromOpening.sum {I : Type} (l : Finset I) (v : I → F) (f : I → Bank F r → F)
    (h : ∀ i ∈ l, FromOpening req d (v i) (f i)) :
    FromOpening req d (∑ i ∈ l, v i) (fun a => ∑ i ∈ l, f i a) := by
  induction l using Finset.induction_on with
  | empty => simpa using (FromOpening.fixed (req := req) (d := d) 0)
  | @insert i l hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
def toLink (c : Slot m q w → K) : Link m q w :=
  let e := (Fintype.equivFin (Slot m q w)).symm
  ⟨Fintype.card (Slot m q w),fun i => (e i).1,fun i => (e i).2,fun i => c (e i)⟩

theorem claim_link (c : Slot m q w → K) (req : Requests K s m r q w) :
    (toLink c).value req = mix c (announced req) :=
  Equiv.sum_comp (Fintype.equivFin (Slot m q w)).symm (fun i => c i * announced req i)

theorem value_link (c : Slot m q w → K) (req : Requests K s m r q w)
    (d : ℕ) (a : Bank F r) :
    applyTo d (embed a) ((toLink c).weights req d) = mix c (evaluated req d a) := by
  let vals : Requests K s m r q w := { req with claims := req.values (embed a) d }
  exact ((toLink c).eval vals (embed a) d (fun _ _ => rfl)).symm.trans (claim_link c vals)

theorem coefficients {x y : K} {c l : Coeff r d}
    (h : ∀ a : Bank F r, x + applyTo d (embed a) c = y + applyTo d (embed a) l) :
    x = y ∧ c = l := by
  have same : x = y := by simpa [applyTo,embed] using h 0
  refine ⟨same,?_⟩
  subst x
  funext i j
  have eq := add_left_cancel (h (fun t k => if t = i ∧ k = j.val then 1 else 0))
  simp only [applyTo,embed,ite_and,Fin.val_inj,apply_ite (⇑up),map_zero,map_one] at eq
  simpa [ite_mul] using eq

theorem certificate {src : Source r d n} {p : Point n} {row : V}
    (h : ∀ i, FromOpening req d (row i) (fun a => p.fold (src.table a) i)) :
    Nonempty (Certificate src req p row) := by
  unfold FromOpening at h
  choose b c pass using h
  have agree (i : Fin 8) :
      b i = up (p.fold src.offset i) ∧ (toLink (c i)).weights req d = src.weights p i := by
    apply coefficients
    intro a
    rw [value_link,← (pass i).2 a]
    exact src.eval p i a
  exact ⟨fun i => toLink (c i),fun i => (agree i).2,fun i => by
    rw [(pass i).1,(agree i).1,claim_link]⟩
theorem FromOpening.congr (h : FromOpening req d v f) (eq : v = u)
    (ext : ∀ a, f a = g a) : FromOpening req d u g := by
  rw [← eq,← funext ext]
  exact h

theorem FromOpening.sub (x : FromOpening req d v f) (y : FromOpening req d u g) :
    FromOpening req d (v-u) (fun a => f a - g a) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using x.add (y.scale (-1))

theorem fold (p : Point n) (view : Table n) (other : Bank F r → Table n)
    (offered : ∀ c j, FromOpening req d (view c j) (fun a => other a c j))
    (lane : Fin 8) :
    FromOpening req d (p.fold view lane) (fun a => p.fold (other a) lane) := by
  let weight := MatrixFold.weight p.toList
  let cell := p.cubeEquiv.symm
  simp only [PackedSumcheckSubclaim.Query.fold_eq_list, MatrixFold.foldAll_eq_weightedEvaluation,
    MatrixFold.weightedEvaluation,Finset.sum_apply,Matrix.mulVec,dotProduct]
  apply FromOpening.sum _ _ (fun c a => ∑ j, weight c lane j * other a (cell c) j)
  intro c _
  apply FromOpening.sum _ _ (fun j a => weight c lane j * other a (cell c) j)
  intro j _
  exact (offered (cell c) j).scale (weight c lane j)
end
end FormalProof4FHE.HasteBoots.HayateRustCertificate
