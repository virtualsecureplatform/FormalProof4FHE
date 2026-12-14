module
public import FormalProof4FHE.HasteBoots.WhirMainDemand

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirBlockReader
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMainDemand (Covered Request Demand)
open WhirMainHits (Hits)
open WhirMultiProof (Cache ext extWord word resolve frozen node Quartic extValue)
open TranscriptFrame (littleEndian littleEndian_length)
open scoped Classical
noncomputable section

variable (ctx : Digest) (round : ℕ) {b k : ℕ}

theorem index {i j : Fin (2^b)} (bound : b ≤ 64) {u v : Fin (2^k) → Quartic}
    (eq : ext ctx round i.val u = ext ctx round j.val v) : i = j := by
  unfold ext WhirMultiProof.header at eq
  simp only [List.append_assoc,List.append_cancel_left_eq] at eq
  have eq' := eq
  have h := congrArg (List.take 8) eq'
  have take (n : ℕ) (rest : Input) : (littleEndian 8 n ++ rest).take 8 = littleEndian 8 n := by
    simpa only [littleEndian_length] using List.take_left (l₁ := littleEndian 8 n) (l₂ := rest)
  rw [take,take] at h
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) bound
  have same := congrArg TranscriptFrame.fromLittleEndian h
  rw [TranscriptFrame.fromLittleEndian_littleEndian _ _ (i.isLt.trans_le cap),
    TranscriptFrame.fromLittleEndian_littleEndian _ _ (j.isLt.trans_le cap)] at same
  exact Fin.ext same

/-- This table encodes a mathematical reader only. It is never used as
the oracle history for authenticating a proof. -/
def table (v : Fin (2^b) → Fin (2^k) → Quartic) : Cache :=
  fun x => if ∃ i, ext ctx round i.val (v i) = x then some 0 else none

variable (v : Fin (2^b) → Fin (2^k) → Quartic)

theorem absent (wide : 0 < k) (l i : ℕ) (p : WhirMultiProof.Pair) :
    table ctx round v (node l i p) = none := by
  unfold table
  rw [ite_eq_right]
  rintro ⟨j,h⟩
  have bad := congrArg List.length h
  rw [WhirMultiProof.node_length,ext,List.length_append,
    WhirMultiProof.array_len _ WhirMultiProof.quartic_len] at bad
  simp only [WhirMultiProof.header,List.length_append,List.length_ofFn,littleEndian_length] at bad
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  omega

theorem label (wide : 0 < k) (root : Digest) (h i : ℕ) :
    frozen (table ctx round v) root b (h+1) i = 0 := by
  rw [frozen]
  have no (d : Digest) : ¬ ∃ p, table ctx round v (node (b-h) (i/2) p) = some d := by
    simp [absent ctx round v wide]
  simp only [resolve,dite_eq_right (no _),WhirMultiProof.child,ite_self]

theorem reads (wide : 0 < k) (pos : 0 < b) (bound : b ≤ 64) (root : Digest) (i : Fin (2^b)) :
    extWord ctx round (table ctx round v) root b k i = fun j => extValue (v i j) := by
  have zero : frozen (table ctx round v) root b b i.val = 0 := by
    simpa only [Nat.sub_add_cancel pos] using label ctx round v wide root (b-1) i.val
  have hit : ∃ p : Fin (2^k) → Quartic, table ctx round v (ext ctx round i.val p) = some 0 :=
    ⟨v i,ite_eq_left ⟨i,rfl⟩⟩
  have ok := hit.choose_spec
  unfold table at ok
  split at ok
  next h =>
    obtain ⟨j,eq⟩ := h
    obtain rfl := index ctx round bound (i := j) (j := i) eq
    have same := WhirMultiProof.ext_inj ctx round j.val _ eq
    unfold extWord word resolve
    rw [zero,dite_eq_left hit]
    exact congrArg (fun f : Fin (2^k) → Quartic => fun a => extValue (f a)) same.symm
  next => contradiction

variable {I : Type} (live : I → Prop) (final : I → Cache)

def Overlap (b k : ℕ) (get : I → Request) :=
  ∀ i j, live i → live j → (get i).point = (get j).point →
    ∀ a : Fin (2^b), a.val ∈ (get i).indices → a.val ∈ (get j).indices →
      extWord ctx round (final i) (get i).root b k a =
        extWord ctx round (final j) (get j).root b k a

theorem combine (b k : ℕ) (get : I → Request) (wide : 0 < k) (pos : 0 < b) (bound : b ≤ 64)
    (ok : Overlap ctx round live final b k get) :
    ∃ f : Input → Cache, ∀ i, live i →
      Hits ctx round (f (get i).point) (final i) (get i).root b k (get i).indices := by
  let seen := fun p (a : Fin (2^b)) => ∃ i, live i ∧ (get i).point = p ∧ a.val ∈ (get i).indices
  let data := fun p (a : Fin (2^b)) =>
    if h : seen p a then
      word (fun t => ext ctx round t (n := 2^k)) 0 (final (Classical.choose h))
        (get (Classical.choose h)).root b a.val
    else 0
  refine ⟨fun p => table ctx round (data p),?_⟩
  intro i hi a ha
  have h : seen (get i).point a := ⟨i,hi,rfl,ha⟩
  obtain ⟨hj,eq,mem⟩ := Classical.choose_spec h
  rw [reads ctx round _ wide pos bound]
  simp only [data,dite_eq_left h]
  exact ok _ i hj hi eq a mem ha

open WhirRootReader (digest)
open WhirMainDemand (Anchored)

theorem necessary (b k : ℕ) (get : I → Request)
    (anchor : ∀ i, live i → digest (get i).point = (get i).root)
    (f : Input → Cache)
    (ok : ∀ i, live i → Hits ctx round (f (get i).point) (final i) (get i).root b k (get i).indices) :
    Overlap ctx round live final b k get := by
  intro i j hi hj eq a ai aj
  rw [← ok i hi a ai,← ok j hj a aj,← anchor i hi,← anchor j hj,eq]

def Consistent (d : I → Demand) :=
  Overlap ctx 1 live final 15 4 (fun i => (d i).one) ∧
  Overlap ctx 2 live final 13 4 (fun i => (d i).two) ∧
  Overlap ctx 3 live final 12 3 (fun i => (d i).three)

theorem plan (d : I → Demand) (ok : Consistent ctx live final d) :
    ∃ maps, ∀ i, live i → Covered ctx (final i) maps (d i) := by
  obtain ⟨f,hf⟩ := combine ctx 1 live final 15 4 _ (by decide) (by decide) (by decide) ok.1
  obtain ⟨g,hg⟩ := combine ctx 2 live final 13 4 _ (by decide) (by decide) (by decide) ok.2.1
  obtain ⟨h,hh⟩ := combine ctx 3 live final 12 3 _ (by decide) (by decide) (by decide) ok.2.2
  exact ⟨⟨f,g,h⟩,fun i hi => ⟨hf i hi,hg i hi,hh i hi⟩⟩

theorem criterion (d : I → Demand) (roots : ∀ i, live i → Anchored (d i)) :
    Consistent ctx live final d ↔ ∃ maps, ∀ i, live i → Covered ctx (final i) maps (d i) := by
  refine ⟨plan ctx live final d,?_⟩
  rintro ⟨maps,h⟩
  refine ⟨necessary ctx 1 live final 15 4 _ ?_ maps.one ?_,
    necessary ctx 2 live final 13 4 _ ?_ maps.two ?_,
    necessary ctx 3 live final 12 3 _ ?_ maps.three ?_⟩
  · exact fun i hi => (roots i hi).1
  · exact fun i hi => (h i hi).1
  · exact fun i hi => (roots i hi).2.1
  · exact fun i hi => (h i hi).2.1
  · exact fun i hi => (roots i hi).2.2
  · exact fun i hi => (h i hi).2.2

end
end FormalProof4FHE.HasteBoots.WhirBlockReader
