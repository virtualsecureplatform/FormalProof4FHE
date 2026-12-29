module
public import FormalProof4FHE.HasteBoots.HayateRustPrefix

@[expose] public section
/-!
# Gate axis of the V17 verification query

Earlier coefficients are the low address bits. The gate bits come
last and the high unused gates contribute zero.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustGateFold

open HayateAtomic (F V)
open HayateMatrix (Point Table Certificate)
open HayateAffine (Expr literal)
open HayatePackedSource (Cells position compile)
open HayatePackedOrder (rounds large stack stacked gates)
open HayateRustFactor (value compiled)
open HayateLocations (count)
open HayateGate (Padded start)
open HayateTransform (Index)
open HayateGeometry (Rotation)
open HayateReadRows (Plan)
open WhirBatchFold (Bank)
open MatrixFold (Cube)
open PackedSumcheckSubclaim (Query)
open FlatMatrixFold (index)
open AccumulatorPackedQueries (whole coordinate fold_append append fold_zero)
open AccumulatorQuerySplit (append_split querySplit)
open HayateRustCyclic (Half constant read_round)
open HayateRustPrefix (r initial)
open HayateRustMonomial (publicValue public_fold)
open HayateDeferredLayout (Source)
open HayateDeferredStages (stages Valid)
open HayateGeometryPlans (maps)
open HayateRustLanes (Served)
open HayateRustCertificate (FromOpening certificate)
open Protocol13NoPowSecurity (GoldPbsInstance)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 26000

variable {k e n m : ℕ}

theorem dimensions (e : ℕ) : e+18 = 17+e+1 := by omega

def resize (eq : m = n) (q : Point m) : Point n := eq ▸ q
def slot (eq : m = n) (c : Cube m) : Cube n := eq ▸ c
def query (pt : Point 18) (gate : Point e) := resize (dimensions e) (append pt gate)
def divide (pt : Point (17+e+1)) := querySplit 18 e (resize (dimensions e).symm pt)

theorem resize_back (eq : m = n) (q : Point n) : resize eq (resize eq.symm q) = q := by
  subst m;rfl

theorem split_eq (pt : Point (17+e+1)) : query (divide pt).1 (divide pt).2 = pt := by
  rw [query,divide,append_split]
  exact resize_back _ _

theorem resize_list (eq : m = n) (q : Point m) : (resize eq q).toList = q.toList := by
  subst n;rfl

theorem query_list (pt : Point 18) (gate : Point e) :
    (query pt gate).toList = pt.toList ++ gate.toList := by
  rw [query,resize_list,AccumulatorPackedQueries.append_toList]

theorem resize_fold (eq : m = n) (q : Point m) (t : Table n) :
    (resize eq q).fold t = q.fold (fun i => t (slot eq i)) := by subst n;rfl

theorem slot_index (eq : m = n) (c : Cube m) :
    (index n (slot eq c)).val = (index m c).val := by subst n;rfl
def extend (g : Cube e) (x : Cube 18) := slot (dimensions e) (MonomialBitOrder.append x g)

theorem address (g : Cube e) (x : Cube 18) (l : Fin 8) :
    position (extend g x) l =
      stack e (index e g,large.symm (position x l)) := by
  apply Fin.ext
  obtain ⟨⟨b,j,i⟩,eq⟩ := large.surjective (position x l)
  rw [← eq,Equiv.symm_apply_apply,stacked]
  have same := congrArg Fin.val eq
  rw [HayatePackedOrder.long] at same
  change _ = 8*(index 18 x).val+l.val at same
  change 8*(index _ _).val+l.val = _
  rw [extend,slot_index,MonomialBitOrder.flat_append]
  omega

def pad (x : Fin k → V) (g : Cube e) : V :=
  if h : (index e g).val < k then x ⟨(index e g).val,h⟩ else 0

def across (gate : Point e) (x : Fin k → V) := gate.fold (pad x)
theorem gates_fold (pt : Point 18) (gate : Point e)
    (f : Fin k → Bool → Padded → Index → Expr n 18) (a : Bank F n) :
    (query pt gate).fold ((compile (gates e f)).table a) =
      across gate (fun i => pt.fold ((compile (rounds (f i))).table a)) := by
  rw [query,resize_fold,fold_append,across]
  apply congrArg gate.fold
  funext g
  rw [pad]
  split
  next inside =>
    apply congrArg pt.fold
    funext x l
    change (compile (gates e f)).table a (extend g x) l = _
    rw [compiled,compiled,address,gates,Equiv.symm_apply_apply]
    simp only [inside,↓reduceDIte]
    rfl
  next outside =>
    rw [← fold_zero pt]
    apply congrArg pt.fold
    funext x l
    change (compile (gates e f)).table a (extend g x) l = _
    rw [compiled,address,gates,Equiv.symm_apply_apply]
    simp only [outside,↓reduceDIte,map_zero]
    rfl

theorem right_fold (st : GoldPbsInstance) (c : Point 7) (q : Point 10) (h : Half)
    (a : Bank F (r k)) :
    (whole c q h).fold ((compile (rounds (d := 18) fun _ j i =>
      if h : j.val < 728 then
        literal (HayateTransform.shift (HayateGate.plan st ⟨j.val,h⟩) i - 1)
      else 0)).table a) = publicValue true st c q h := by
  apply public_fold
  intro b j i l
  rw [read_round,HayateRustMonomial.table]
  split
  · rw [constant];rfl
  rw [map_zero];rfl

variable {p : Plan (r k)} {u : Source p} {ok : Valid u true}

def Covered (ok : Valid u true) (x : V) (f : Bank F (r k) → V) :=
  ∀ i, FromOpening ((stages u ok).request 18) 18 (x i) (fun a => f a i)

theorem combine {x : Fin k → V} {f : Fin k → Bank F (r k) → V} (gate : Point e)
    (paid : ∀ g, Covered ok (x g) (f g)) :
    Covered ok (across gate x) (fun a => across gate (fun i => f i a)) := by
  apply HayateRustCertificate.fold
  intro g j
  rw [pad]
  split
  next inside =>
    apply (paid ⟨(index e g).val,inside⟩ j).congr rfl
    intro a
    rw [pad,dite_eq_left inside]
  next outside =>
    apply (FromOpening.fixed _).congr rfl
    intro a
    rw [pad,dite_eq_right outside]
theorem stacked_certificate {x : Fin k → V} (pt : Point 18) (gate : Point e)
    (f : Fin k → Bool → Padded → Index → Expr (r k) 18)
    (paid : ∀ g, Covered ok (x g)
      (fun a => pt.fold ((compile (rounds (f g))).table a))) :
    Nonempty (Certificate (compile (gates e f)) ((stages u ok).request 18)
      (query pt gate) (across gate x)) := by
  apply certificate
  intro i
  apply (combine gate paid i).congr rfl
  intro a
  exact congrFun (gates_fold pt gate f a).symm i

open HayateRustGreater (points)
open HayateRustDigit (reconstruct)
open HayateHadamard (Factor)
open HayateCircuit (Claim)

structure Values (k : ℕ) where
  rows : Fin k → List V
  digits : Fin k → Bool → Fin 8 → V

variable (c : Point 7) (q : Point 10) (h : Half) (gate : Point e)
    (claim : Claim k) (ans : Values k)

structure Supplied (ok : Valid u true) : Prop where
  rows : ∀ g : Fin k, List.Forall₂ (Served u ok true (19*g.val+16))
    (points c q h) (ans.rows g)
  digits : ∀ g : Fin k, HayateRustDigit.Supplied g c q h .prefixed ok (ans.digits g)

def record (v : Factor 1 → V) :=
  v (.inl (some 0)) = across gate
    (fun g => initial (claim.statement.gate g) c q h + (ans.rows g).sum) ∧
  v (.inr 0) = across gate (fun g => publicValue true (claim.statement.gate g) c q h) ∧
  v (.inl none) = across gate (fun g => reconstruct (ans.digits g))

theorem linked (shape : Rotation .prefixed k p)
    (layout : u.layout = some (maps .prefixed k p))
    (given : Supplied c q h ans ok)
    {v : Factor 1 → V} (actual : record c q h gate claim ans v) (j : Factor 1) :
    Nonempty (Certificate (HayatePrefixProduct.tables claim e j)
      ((stages u ok).request 18) (query (whole c q h) gate) (v j)) := by
  rcases j with (t|z)
  · cases t
    case some t =>
      obtain rfl : t = 0 := Subsingleton.elim _ _
      rw [actual.1]
      exact stacked_certificate (whole c q h) gate
        (fun g b j => HayateAffine.transform (HayatePrefixProduct.prior g
          (claim.statement.gate g) j b)) (fun g =>
            HayateRustPrefix.left_lane g (claim.statement.gate g) c q h shape layout (given.rows g))
    case none =>
      rw [actual.2.2]
      exact stacked_certificate (whole c q h) gate
        (fun g b j => HayateAffine.transform (HayatePackedColumns.joined .prefixed g j b))
        (fun g => HayateRustDigit.provided g c q h shape layout (given.digits g))
  obtain rfl : z = 0 := Subsingleton.elim _ _
  rw [actual.2.1]
  apply stacked_certificate (whole c q h) gate
    (fun g _ j i => if a : j.val < 728 then
      literal (HayateTransform.shift (HayateGate.plan (claim.statement.gate g) ⟨j.val,a⟩) i - 1)
      else 0)
  intro g i
  apply (FromOpening.fixed _).congr rfl
  intro a
  exact congrFun (right_fold (claim.statement.gate g) c q h a).symm i
end
end FormalProof4FHE.HasteBoots.HayateRustGateFold
