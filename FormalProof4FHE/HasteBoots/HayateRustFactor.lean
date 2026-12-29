module
public import FormalProof4FHE.HasteBoots.HayateRustLanes
public import FormalProof4FHE.HasteBoots.HayateGeometryAnswers
public import FormalProof4FHE.HasteBoots.HayatePackedRotation
public import FormalProof4FHE.HasteBoots.HayatePackedSwitching

@[expose] public section
/-!
# Evaluating packed factors from the rows in the opening plan

The first fifteen matrix pairs act within a rotation row. The final
three operate on the eight logical blocks. Switching has one physical
row per table and uses all eight pairs on that row. The identities
below hold for every assignment to the rows of the bank.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFactor

open HayateAtomic (F V)
open HayateMatrix (Point Table Certificate)
open HayateAffine (Expr Poly variableAt transform)
open HayatePackedSource (Cells compile position)
open HayatePackedOrder (rounds halves large small)
open HayateDeferredBytes (Question)
open HayateDeferredWeights (point view fetch)
open HayateDeferredEval (low)
open HayateDeferredStages (Valid stages forTable)
open HayateDeferredLayout (Source)
open HayateDeferredTop (logical row)
open HayateGeometry (Rotation Switching duplicated)
open HayateGeometryAnswers (table)
open HayateGeometryAddresses (At)
open HayateGeometryPlans (maps)
open HayateLocations (Version count keyCount inner coordinate block stored)
open HayateReadRows (Plan)
open HayateGate (Padded)
open HayateTransform (Index)
open HayateRustLanes (Served)
open WhirBatchFold (Bank)
open FlatMatrixFold (index)
open MatrixFold (Cube foldFirst)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {d m r n k : ℕ} {v : Version} {p : Plan r} {q : Question}
    {t : ℕ} {x : Bool}
def join : {n : ℕ} → Cube n → Cube m → Cube (m+n)
  | 0,_,top => top
  | n+1,c,top => (c.1,join (n := n) c.2 top)

theorem joined (bottom : Cube n) (top : Cube m) :
    (index (m+n) (join bottom top)).val =
      (index n bottom).val + 2^n*(index m top).val := by
  induction n with
  | zero =>
    have small := (index 0 bottom).isLt
    change (index m top).val = (index 0 bottom).val + 1*(index m top).val
    omega
  | succ n ih =>
    obtain ⟨bit,c⟩ := bottom
    change (index (m+n+1) (bit,join c top)).val = _
    simp only [FlatMatrixFold.index_succ_val,ih,pow_succ]
    ring

theorem split_fold (q : Question) (off : ℕ) (a : Table (m+n)) :
    (point q (m+n) off).fold a =
      (point q m (off+n)).fold (fun h => (point q n off).fold (fun l => a (join l h))) := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    change (point q (m+n) (off+1)).fold (foldFirst (HayateDeferredWeights.pair q off) a) = _
    rw [ih,show off+1+n = off+(n+1) by omega]
    rfl

def value (d : ℕ) (a : Bank F r) : Expr r d →ₗ[F] F where
  toFun f := f none + ∑ i, ∑ l, a i l.val * f (some (i,l))
  map_add' f g := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring)

theorem compiled (f : Cells r d n) (a : Bank F r) (c : Cube n) (l : Fin 8) :
    (compile f).table a c l = value d a (f (position c l)) := by
  simp only [compile,HayateMatrix.Source.table,value,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem variable_value (a : Bank F r) (i : Fin r) (j : Fin (2^d)) :
    value d a (variableAt i j) = a i j.val := by
  simp [value,variableAt,ite_and]

theorem transformed (a : Bank F r) (f : Poly r d) (i : Index) :
    value d a (transform f i) = HayateTransform.ntt (fun j => value d a (f j)) i := by
  have h := congrArg (fun z => HayateTransform.ntt z i)
    (HayateAffine.basis (fun j => value d a (f j)))
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simpa only [transform,map_sum,map_smul,smul_eq_mul,mul_comm] using h
def part (a : Bank F r) (d : ℕ) (x : Bool) (i : Fin r) (j : Fin (2^d)) : F :=
  fetch x (fun k : Fin (2^d) => a i k.val) j.val

theorem raw (a : Bank F r) (i : Fin r) (j : Fin (2^d)) :
    part a d false i j = a i j.val := by
  simp only [part,fetch,Bool.false_eq_true,↓reduceIte,HayateDeferredWeights.atWord,
    j.isLt,↓reduceDIte]

theorem aligned (a : Bank F r) (i : Fin r) (h : ℕ) (j : Index)
    (atBlock : Index → Fin (2^d)) (eq : ∀ j : Index, (atBlock j).val = 1024*h+j.val) :
    part a d true i (atBlock j) = HayateTransform.ntt (fun z => a i (atBlock z).val) j := by
  have size : (atBlock j).val/1024 = h := by rw [eq];omega
  have rem : (atBlock j).val%1024 = j.val := by rw [eq];omega
  simp only [part,fetch,ite_true,rem,Fin.eta]
  apply congrArg (fun y => HayateTransform.ntt y j)
  funext z
  rw [HayateDeferredWeights.block,size,show h*1024+z.val = (atBlock z).val by rw [eq];omega]
  simp only [HayateDeferredWeights.atWord,(atBlock z).isLt,↓reduceDIte]

theorem main_part (a : Bank F r) (i : Fin r) (j : Padded) (z : Index) :
    part a 18 true i (inner j z) =
      HayateTransform.ntt (fun w => a i (inner j w).val) z :=
  aligned a i (j.val%256) z (inner j) (fun _ => rfl)

theorem key_part (a : Bank F r) (i : Fin r) (b : Bool) (z : Index) :
    part a 11 true i (coordinate b z) =
      HayateTransform.ntt (fun w => a i (coordinate b w).val) z :=
  aligned a i (HayateLocations.side b) z (coordinate b) (fun _ => rfl)
def Placed (p : Plan r) (v : Version) (k : ℕ) (x : Bool) (t : ℕ)
    (f : Cells r 18 18) : Prop :=
  ∀ (a : Bank F r) (b : Bool) (j : Padded) (i : Index),
    match stored (decide (duplicated v k t)) (block b j) with
    | none => value 18 a (f (large (b,j,i))) = 0
    | some l => ∃ y, At p t l y ∧ value 18 a (f (large (b,j,i))) = part a 18 x y (inner j i)

theorem joined_position (lo : Cube 15) (hi : Cube 3) (l : Fin 8) :
    (position (join lo hi) l).val = 2^18*(index 3 hi).val + (position lo l).val := by
  simp only [position,joined]
  omega

theorem split_position (lo : Cube 15) (hi : Cube 3) (l : Fin 8) :
    ∃ (b : Bool) (j : Padded) (i : Index),
      position (join lo hi) l = large (b,j,i) ∧ index 3 hi = block b j ∧
      position lo l = inner j i := by
  obtain ⟨⟨b,j,i⟩,atPos⟩ := large.surjective (position (join lo hi) l)
  have eq := (joined_position lo hi l).symm.trans
    ((congrArg Fin.val atPos.symm).trans (HayatePackedOrder.chunks b j i))
  have := (position lo l).isLt
  have := (inner j i).isLt
  exact ⟨b,j,i,atPos.symm,Fin.ext (by omega),Fin.ext (by omega)⟩

variable {f : Cells r 18 18}

theorem Placed.padded (h : Placed p v k x t f)
    (a : Bank F r) (hi : Cube 3)
    (eq : stored (decide (duplicated v k t)) (index 3 hi) = none) :
    (fun lo : Cube 15 => (compile f).table a (join lo hi)) = 0 := by
  funext lo l
  obtain ⟨b,j,i,st,addr,_⟩ := split_position lo hi l
  have ok := h a b j i
  rw [← addr,eq] at ok
  rw [compiled,st]
  exact ok

theorem Placed.present (h : Placed p v k x t f)
    (a : Bank F r) (hi : Cube 3)
    (eq : stored (decide (duplicated v k t)) (index 3 hi) = some m) :
    ∃ y, At p t m y ∧ (fun lo : Cube 15 => (compile f).table a (join lo hi)) =
        view 18 15 x (fun i => a y i.val) := by
  obtain ⟨b,j,i,_,addr,_⟩ := split_position ((index 15).symm 0) hi 0
  have ok := h a b j i
  rw [← addr,eq] at ok
  obtain ⟨y,whereY,_⟩ := ok
  refine ⟨y,whereY,?_⟩
  funext lo l
  obtain ⟨bb,jj,ii,st,atHi,atLo⟩ := split_position lo hi l
  have ok := h a bb jj ii
  rw [← atHi,eq] at ok
  obtain ⟨y',whereY',eq'⟩ := ok
  obtain ⟨e,ee,u,eu,rfl⟩ := whereY
  obtain ⟨e',ee',u',eu',rfl⟩ := whereY'
  obtain rfl := Fin.ext (ee'.trans ee.symm)
  obtain rfl := Fin.ext (eu'.trans eu.symm)
  rw [compiled,st,eq',← atLo]
  rfl

theorem Placed.evaluation (h : Placed p v k x t f) (a : Bank F r)
    (i : Fin p.count) (which : i.val = t) (q : Question) :
    (point q 18 0).fold ((compile f).table a) =
      (point q 3 15).fold (table v k p a x q i) := by
  rw [split_fold (m := 3) (n := 15)]
  apply congrArg ((point q 3 15).fold)
  funext hi
  simp only [table,which]
  cases eq : stored (decide (duplicated v k t)) (index 3 hi) with
  | none =>
    rw [h.padded a hi eq]
    exact PackedSumcheckSubclaim.Query.fold_zero _
  | some m =>
    obtain ⟨y,atY,slice⟩ := h.present a hi eq
    rw [slice]
    exact (HayateGeometryAnswers.address a x q atY i which).symm
def Plain (x : Bool) (t : Fin r) (g : Cells r 11 8) : Prop :=
  ∀ (a : Bank F r) (b : Bool) (i : Index),
    value 11 a (g (small (b,i))) = part a 11 x t (coordinate b i)

theorem Plain.evaluation {t : Fin r} {g : Cells r 11 8} (h : Plain x t g)
    (a : Bank F r) (q : Question) :
    (point q 8 0).fold ((compile g).table a) = low 11 x q (a t) := by
  apply congrArg ((point q 8 0).fold)
  funext c lane
  obtain ⟨⟨b,i⟩,hit⟩ := small.surjective (position c lane)
  rw [compiled,← hit,h,← HayatePackedOrder.short,hit]
  rfl

theorem main_lane {u : Source p} (ok : Valid u true) (layout : u.layout = some (maps v k p))
    {pt : Point 18} {ans : V} (h : Placed p v k x t f) (paid : Served u ok x t pt ans) :
    ∀ lane, HayateRustCertificate.FromOpening ((stages u ok).request 18) 18
      (ans lane) (fun a => pt.fold ((compile f).table a) lane) := by
  obtain ⟨i,q,eq,rfl,all⟩ := paid
  intro lane
  apply (all lane).congr rfl
  intro a
  rw [h.evaluation a i eq]
  simp only [forTable,layout,Option.map_some,logical,HayateDeferredParser.dimension,
    ite_true,HayateGeometryAnswers.unfolds]

theorem main {u : Source p} (ok : Valid u true) (layout : u.layout = some (maps v k p))
    {pt : Point 18} {ans : V} (h : Placed p v k x t f) (paid : Served u ok x t pt ans) :
    Nonempty (Certificate (compile f) ((stages u ok).request 18) pt ans) := by
  exact HayateRustCertificate.certificate (main_lane ok layout h paid)

theorem key {u : Source p} (ok : Valid u false) (shape : Switching k p)
    {pt : Point 8} {ans : V} {g : Cells r 11 8} {t : Fin r}
    (h : Plain x t g) (paid : Served u ok x t.val pt ans) :
    Nonempty (Certificate (compile g) ((stages u ok).request 11) pt ans) := by
  obtain ⟨i,q,eq,rfl,all⟩ := paid
  have layout : u.layout = none := by
    have z := ok.grouped
    cases he : u.layout <;> simp [he] at z ⊢
  have addr : (i.cast shape.count).cast shape.size.symm = t := Fin.ext eq
  apply HayateRustCertificate.certificate
  intro lane
  apply (all lane).congr rfl
  intro a
  rw [h.evaluation]
  simp only [forTable,layout,Option.map_none,logical,HayateDeferredParser.dimension,
    Bool.false_eq_true,↓reduceIte,HayateGeometryAnswers.single a shape,addr]
end
end FormalProof4FHE.HasteBoots.HayateRustFactor
