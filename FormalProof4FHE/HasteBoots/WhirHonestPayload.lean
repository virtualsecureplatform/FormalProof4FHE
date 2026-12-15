module
public import FormalProof4FHE.HasteBoots.WhirHonestLanes

@[expose] public section
/-! Scatter the present lanes and missing cross values into the two
stage frames. Shared destinations may be reused for the same word. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPayload
open WhirGoldFour (K)
open WhirMultiProof (Raw Quartic)
open WhirOtp (Memory)
open WhirStageWire (Book Shape rows crosses Present Missing)
open WhirHonestLanes (Filled cell crossWord)
open WhirHonestTransforms (Mode)
open WhirJointSource (Values)
open WhirPulled (Lane)
noncomputable section

variable {sh : Shape} {p r t : ℕ} (bk : Book sh p r t)

structure Address where
  j : Fin (t+1)
  i : Fin r
  ref : Present sh p (finCongr bk.count j)
  route : (bk.parts j).route i = .inl ref
  q : Fin (sh.queries (finCongr bk.count j)).val
  k : Lane p

structure Gap where
  j : Fin (t+1)
  i : Fin r
  ref : Missing sh
  route : (bk.parts j).route i = .inr ref

abbrev Pos := ℕ × ℕ × ℕ × ℕ
abbrev Pair := ℕ × ℕ

def position (x : Address bk) : Pos :=
  ((finCongr bk.count x.j).val,x.ref.table.val,x.q.val,x.ref.row * (4+p) + x.k.val)

def pair (x : Gap bk) : Pair := (x.ref.vector.val,x.ref.row.val)

structure Source where
  v : Values r
  mode : Fin (t+1) → Mode
  layout : ∀ j, (bk.parts j).transpose = (mode j).reader
  upper : Pos → Bool
  flags : Pair → Fin 4 → Bool
  unused : Pos → Raw
  extra : Pair → Quartic

variable (s : Source bk) (a : Memory) (gamma : K)

def base (x : Address bk) :=
  cell (s.v x.i) a (bk.parts x.j) (s.mode x.j) x.ref x.q x.k (s.upper (position bk x))

def values : (rows sh).Val := fun i j q k =>
  Function.extend (position bk) (base bk s a) s.unused (i.val,j.val,q.val,k.val)

def ext (x : Gap bk) :=
  crossWord (s.v x.i) a (bk.parts x.j) (s.mode x.j) gamma (values bk s a)
    x.ref (s.flags (pair bk x))

def cross : (crosses sh).Val := fun i j =>
  Function.extend (pair bk) (ext bk s a gamma) s.extra (i.val,j.val)

structure Consistent : Prop where
  lanes : (base bk s a).FactorsThrough (position bk)
  gaps : (ext bk s a gamma).FactorsThrough (pair bk)

theorem distinct (lanes : Function.Injective (position bk)) (gaps : Function.Injective (pair bk)) :
    Consistent bk s a gamma :=
  ⟨lanes.factorsThrough _,gaps.factorsThrough _⟩

theorem filled (ok : Consistent bk s a gamma) (j : Fin (t+1)) (i : Fin r) :
    Filled (s.v i) a (bk.parts j) (s.mode j) gamma (values bk s a) (cross bk s a gamma) i := by
  unfold Filled
  cases e : (bk.parts j).route i with
  | inl ref =>
    intro q k
    let x : Address bk := ⟨j,i,ref,e,q,k⟩
    exact ⟨s.upper (position bk x),congrArg WhirMultiProof.baseValue
      (ok.lanes.extend_apply s.unused x)⟩
  | inr ref =>
    let x : Gap bk := ⟨j,i,ref,e⟩
    exact ⟨s.flags (pair bk x),ok.gaps.extend_apply s.extra x⟩

theorem claims (ok : Consistent bk s a gamma) (i : Fin r) (j : Fin (t+1)) :
    let pkt := WhirStageWire.assemble bk (values bk s a) (cross bk s a gamma) gamma
    WhirJointWeights.actual 18 pkt.weights (WhirJointSource.up s.v i) j =
      (pkt.claims i j).read a :=
  WhirHonestLanes.routed _ _ _ _ _ _ _ i (s.layout j) (filled bk s a gamma ok j i)

end
end FormalProof4FHE.HasteBoots.WhirHonestPayload
