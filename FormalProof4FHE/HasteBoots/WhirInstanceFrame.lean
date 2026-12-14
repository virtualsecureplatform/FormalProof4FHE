module
public import FormalProof4FHE.HasteBoots.WhirGroupSlots
public import FormalProof4FHE.HasteBoots.WhirAuxMask

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirInstanceFrame
open WhirGroupSlots (Info Row Table Accepted complete width_le)
open WhirMultiProof (Descriptor Quartic array array_len array_inj)
open WhirCacheAgreement (Commitments)
open WhirGateWire (Four four scalar scalar_size four_size read_four)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript TranscriptFrame
noncomputable section

abbrev U32 := Fin (2^32)
def label := utf8 "WHIR shared multi-root instance v2"
def code (x : U32) := NativeUsizeMessage.encode ⟨x.val,by have := x.isLt; omega⟩
def count := NativeUsizeMessage.encode 4
def vector {A : Type} (f : A → Input) (v : Row → A) := count ++ array f v

def payload (c : Commitments) (d : Info) (claims : Four) : Input :=
  List.ofFn c.ctx ++ (vector List.ofFn c.roots ++
    (vector List.ofFn (fun i => (d i).tree) ++
    (vector code (fun i => (d i).slot) ++ (vector code (fun i => (d i).count) ++ vector scalar claims))))

def frame (c : Commitments) (d : Info) (claims : Four) : Frame :=
  ⟨1,label,payload c d claims⟩

theorem count_byte : count = [4] := rfl

theorem small (x : U32) (h : x.val ≤ 4) : code x = [⟨x.val,by omega⟩] := by
  unfold code NativeUsizeMessage.encode
  rw [dite_eq_left (by dsimp; omega)]

theorem code_inj : Function.Injective code := by
  intro a b eq
  exact Fin.ext (congrArg (fun i : NativeUsizeMessage.Usize => i.val) (NativeUsizeMessage.encode_injective eq))

theorem digest_len (xs : Row → Digest) : (vector List.ofFn xs).length = 257 := by
  rw [vector,List.length_append,array_len List.ofFn (fun x : Digest => List.length_ofFn)]
  rfl

theorem digest_inj : Function.Injective (vector (A := Digest) List.ofFn) :=
  fun _ _ eq => array_inj (fun _ => List.length_ofFn) List.ofFn_injective (List.append_cancel_left eq)

theorem short_len (xs : Row → U32) (h : ∀ i, (xs i).val ≤ 4) :
    (vector code xs).length = 5 := by
  let tiny : U32 → Input := fun x => [⟨x.val%256,by omega⟩]
  have eq : array code xs = array tiny xs := by
    simp only [array,List.flatMap_def,List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp_apply,small _ (h i)]
    simp only [tiny,Nat.mod_eq_of_lt (show (xs i).val < 256 by have := h i; omega)]
  rw [vector,List.length_append,eq,array_len tiny (m := 1) (fun _ => rfl)]
  rfl

theorem short_inj (xs ys : Row → U32) (h : ∀ i, (xs i).val ≤ 4) (g : ∀ i, (ys i).val ≤ 4)
    (eq : vector code xs = vector code ys) : xs = ys := by
  let sub := {x : U32 // x.val ≤ 4}
  let f := fun x : sub => code x.val
  have len : ∀ x : sub, (f x).length = 1 := by
    intro x
    rw [show f x = _ from small x.val x.property]
    rfl
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (code_inj h)
  let a : Row → sub := fun i => ⟨xs i,h i⟩
  let b : Row → sub := fun i => ⟨ys i,g i⟩
  have map (v : Row → sub) : array f v = array code (fun i => (v i).val) := by
    unfold array
    rw [show List.ofFn (fun i => (v i).val) = (List.ofFn v).map Subtype.val from
      (List.map_ofFn ..).symm,List.flatMap_map]
  have ea : array f a = array f b := by
    rw [map,map]
    exact List.append_cancel_left eq
  exact funext fun i => congrArg Subtype.val (congrFun (array_inj len inj ea) i)

variable {d e : Info} {t u : Table}

theorem slot_le (h : Accepted d t) (i : Row) : (d i).slot.val ≤ 4 :=
  ((complete d h).2 i).2.2.1.le.trans (width_le d h i)

theorem payload_len (h : Accepted d t) (c : Commitments) (p : Four) :
    (payload c d p).length = 721 := by
  have last : (vector scalar p).length = 133 := by
    rw [vector,List.length_append,array_len scalar scalar_size]; rfl
  simp only [payload,List.length_append,List.length_ofFn,digest_len,
    short_len _ (slot_le h),short_len _ (width_le d h),last]

theorem inject {c c' : Commitments} {p p' : Four} (h : Accepted d t) (g : Accepted e u)
    {suffix suffix' : Input}
    (eq : encode (frame c d p) ++ suffix = encode (frame c' e p') ++ suffix') :
    c = c' ∧ d = e ∧ p = p' ∧ suffix = suffix' := by
  have size := payload_len h c p
  have size2 := payload_len g c' p'
  simp only [frame,encode,sized,size,size2,List.cons_append,List.cons.injEq,
    List.append_assoc,List.append_cancel_left_eq,true_and] at eq
  obtain ⟨same,hs⟩ := List.append_inj eq (size.trans size2.symm)
  unfold payload at same
  obtain ⟨ctx,same⟩ := List.append_inj same (by simp only [List.length_ofFn])
  obtain ⟨roots,same⟩ := List.append_inj same (by rw [digest_len,digest_len])
  obtain ⟨trees,same⟩ := List.append_inj same (by rw [digest_len,digest_len])
  obtain ⟨slots,same⟩ := List.append_inj same (by rw [short_len _ (slot_le h),short_len _ (slot_le g)])
  obtain ⟨counts,claims⟩ := List.append_inj same (by rw [short_len _ (width_le d h),short_len _ (width_le e g)])
  have hctx := List.ofFn_injective ctx
  have hr := digest_inj roots
  have ht := digest_inj trees
  have hi := short_inj _ _ (slot_le h) (slot_le g) slots
  have hw := short_inj _ _ (width_le d h) (width_le e g) counts
  have hp : four p = four p' := List.append_cancel_left claims
  refine ⟨?_,?_,by rw [← read_four p,hp,read_four],hs⟩
  · cases c; cases c'; congr
  · funext i
    have hd (x : Descriptor) : Descriptor.mk x.tree x.slot x.count = x := rfl
    rw [← hd (d i),← hd (e i)]
    exact congrArg₃ (f := Descriptor.mk) (congrFun ht i) (congrFun hi i) (congrFun hw i)

open WhirGoldFour (K)
open WhirMultiProof (Cache extValue)
open WhirAuxLinear (combine)
open WhirBatchBridge (Data packet)
open WhirAuxMask (frozenMask)

section
variable {F : Type} [Field F]

def weighted (v : Row → F) (x : F) :=
  1 * v 0 + x * v 1 + (x*x) * v 2 + (x*x*x) * v 3

theorem weighted_eq (v : Row → F) (x : F) : weighted v x = combine v x := by
  simp only [weighted,combine,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,pow_zero,pow_succ,one_mul,add_assoc]
  rfl

theorem snoc (v : Row → F) (z x : F) :
    combine (Fin.snoc v z) x = weighted v x + x^4 * z := by
  rw [weighted_eq,combine,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,combine]

end

def Claims (a : Data) (beta : K) (p : Four) :=
  ∀ u, extValue (p u) = weighted (a.sent u) beta

def sigma (p : Four) (mask : Quartic) (eta : K) :=
  weighted (fun i => extValue (p i)) eta + eta^4 * extValue mask

def weights (a : Data) (beta : K) (j : ℕ) :=
  weighted (fun i => a.weights i j) beta

theorem initial (c : Commitments) (old : Cache) (a : Data) (beta eta : K)
    (root : Digest) (mask : Quartic) (p : Four) (ok : Claims a beta p) :
    let pack := packet c old a beta (frozenMask old root (extValue mask))
    pack.weight = weights a beta ∧ combine pack.claims eta = sigma p mask eta := by
  constructor
  · funext j
    exact (weighted_eq _ _).symm
  · have eq : (fun i => combine (a.sent i) beta) = fun i => extValue (p i) := by
      funext i
      rw [ok i,weighted_eq]
    change combine (Fin.snoc (fun i => combine (a.sent i) beta) (extValue mask)) eta = _
    rw [eq,snoc]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirInstanceFrame
