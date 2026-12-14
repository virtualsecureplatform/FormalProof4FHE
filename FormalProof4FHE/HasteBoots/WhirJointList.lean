module
public import FormalProof4FHE.HasteBoots.WhirGkrBooks
public import FormalProof4FHE.HasteBoots.WhirMaskedTail

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirJointList
open Polynomial Finset
open WhirGoldFour (K)
open WhirClassicalRounds (Certificate)
open WhirCounting (Close)
open NativeFields (goldilocksModulus)
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {r n k A : ℕ}

/-- Treat the row index as the exponent of a formal indeterminate.
The code variable remains the variable of the outer polynomial. -/
abbrev E (F : Type) [Field F] := FractionRing F[X]
def lift : F[X] →+* E F := algebraMap _ _
def embed : F →+* E F := lift.comp C

def pack (v : Fin r → F) : E F := lift (WhirAuxLinear.poly v)
def join (v : Fin r → F[X]) : (E F)[X] :=
  ∑ i, C (lift (X^i.val)) * (v i).map embed

theorem pack_inj : Function.Injective (pack (F := F) (r := r)) := by
  intro v w eq
  have h : WhirAuxLinear.poly v = WhirAuxLinear.poly w := IsFractionRing.injective _ _ eq
  funext i
  rw [← WhirAuxLinear.coeff v i, h, WhirAuxLinear.coeff]

theorem packed (v : Fin r → F) :
    pack v = ∑ i, lift (X^i.val) * embed (v i) := by
  simp only [pack,WhirAuxLinear.poly,map_sum,← C_mul_X_pow_eq_monomial,map_mul,embed,
    RingHom.comp_apply,mul_comm]

theorem coefficient (v : Fin r → F[X]) (l : ℕ) :
    (join v).coeff l = pack (fun i => (v i).coeff l) := by
  simp only [join,finsetSum_coeff,coeff_C_mul,coeff_map,packed]

theorem inj : Function.Injective (join (F := F) (r := r)) := by
  intro v w eq
  funext i
  ext l
  have h := congrArg (fun q : (E F)[X] => q.coeff l) eq
  simp only [coefficient] at h
  exact congrFun (pack_inj h) i

theorem value (v : Fin r → F[X]) (x : F) :
    (join v).eval (embed x) = pack (fun i => (v i).eval x) := by
  simp only [join,eval_finsetSum,eval_mul,eval_C,eval_map,eval₂_at_apply,packed]

def Common (k A : ℕ) (xs : Fin n → F) (ys : Fin r → Fin n → F) (v : Fin r → F[X]) :=
  (∀ i, (v i).natDegree < k) ∧
    ∃ s : Finset (Fin n), A ≤ s.card ∧ ∀ j ∈ s, ∀ i, (v i).eval (xs j) = ys i j

theorem close {xs : Fin n → F} {ys : Fin r → Fin n → F} {v : Fin r → F[X]}
    (pos : 0 < k) (h : Common k A xs ys v) :
    Close k A (embed ∘ xs) (fun j => pack (fun i => ys i j)) (join v) := by
  obtain ⟨deg,s,size,ok⟩ := h
  refine ⟨?_,s,size,?_⟩
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k-1) ?_) (by omega)
    intro i _
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (Nat.le_sub_one_of_lt (deg i)))
  · intro j hj
    rw [Function.comp_apply,value,show (fun i => (v i).eval (xs j)) = _ from funext (ok j hj)]

variable {α β : ℕ} {agr : ℚ}
theorem bound [CharP F goldilocksModulus] (c : Certificate (2^(α+β)) k agr)
    (limit : c.B ≤ 21) (small : WhirTaylor.small c) (pos : 0 < k)
    (xs : Fin (2^(α+β)) → F) (ys : Fin r → Fin (2^(α+β)) → F) (distinct : Function.Injective xs)
    (t : Finset (Fin r → F[X])) (h : ∀ v ∈ t, Common k c.A xs ys v) :
    t.card ≤ LiftWhirAndGkr.bjListSize α β := by
  let : CharP (E F) goldilocksModulus := charP_of_injective_ringHom
    (embed (F := F)).injective goldilocksModulus
  rw [← card_image_of_injective t inj]
  apply WhirTaylor.gold_list c limit small (embed ∘ xs) (fun j => pack (fun i => ys i j))
    (embed.injective.comp distinct)
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  exact close pos (h v hv)


/-- A common set of RS positions is shared across all physical rows.
The row index can range across several commitment roots. -/
structure Domain (a b k : ℕ) where
  agr : ℚ
  cert : Certificate (2^(a+b)) k agr
  limit : cert.B ≤ 21
  small : WhirTaylor.small cert
  pos : 0 < k
  xs : Fin (2^(a+b)) → K
  distinct : Function.Injective xs

variable (d : Domain α β k)
abbrev Word (r α β : ℕ) := Fin r → Fin (2^(α+β)) → K
abbrev Bundle (r : ℕ) := Fin r → K[X]
abbrev Slot (α β : ℕ) := Fin (LiftWhirAndGkr.bjListSize α β)
def Near (ys : Word r α β) (v : Bundle r) := Common k d.cert.A d.xs ys v

theorem enumerate (ys : Word r α β) :
    ∃ f : Slot α β → Bundle r, ∀ v, Near d ys v → ∃ j, f j = v := by
  let B := LiftWhirAndGkr.bjListSize α β
  have le (t : Finset (Bundle r)) (h : ∀ v ∈ t, Near d ys v) : t.card ≤ B :=
    bound d.cert d.limit d.small d.pos d.xs ys d.distinct t h
  have finite : {v | Near d ys v}.Finite := by
    by_contra inf
    obtain ⟨t,sub,sz⟩ := Set.Infinite.exists_subset_card_eq inf (B+1)
    have h := le t (fun _ hv => sub hv)
    omega
  let t := finite.toFinset
  have cap := le t (fun v hv => finite.mem_toFinset.mp hv)
  let f : Slot α β → Bundle r := fun i =>
    if h : i.val < t.card then (t.equivFin.symm ⟨i.val,h⟩).val else 0
  refine ⟨f,fun v hv => ?_⟩
  let j := t.equivFin ⟨v,finite.mem_toFinset.mpr hv⟩
  refine ⟨Fin.castLE cap j,?_⟩
  simp only [f,Fin.val_castLE,j.isLt,↓reduceDIte,Fin.eta]
  exact congrArg Subtype.val (t.equivFin.symm_apply_apply _)

def slot (ys : Word r α β) := (enumerate d ys).choose
theorem covers (ys : Word r α β) (v : Bundle r) (h : Near d ys v) :
    ∃ i, slot d ys i = v := (enumerate d ys).choose_spec v h


open WhirBooleanRows (decode)
open WhirOodBinding (polynomial)
open WhirMaskedTail (restore)
variable {h q : ℕ}
abbrev Rows (r : ℕ) := Fin r → ℕ → K

def encoded (h : ℕ) (rows : Rows r) (tail : Bundle r) : Bundle r :=
  fun i => restore h (polynomial h (rows i)) (tail i)

def decoded (h : ℕ) (v : Bundle r) : Rows r :=
  fun i => decode h (v i).coeff

theorem undo (rows : Rows r) (tail : Bundle r) (i : Fin r) (j : ℕ) (lt : j < 2^h) :
    decoded h (encoded h rows tail) i j = rows i j := by
  rw [decoded,encoded,WhirBooleanRows.decode_congr h (WhirMaskedTail.low _ _ _) j lt]
  exact WhirOodBinding.represents_poly h (rows i) j lt

variable (code : Domain α β (2^h + q))
def Agrees (ys : Word r α β) (rows : Rows r) (tail : Bundle r) :=
  code.cert.A ≤ (univ.filter fun j => ∀ i,
    WhirCosetEvaluation.value h (rows i) (code.xs j) +
      (code.xs j)^(2^h) * (tail i).eval (code.xs j) = ys i j).card

theorem near (ys : Word r α β) (rows : Rows r) (tail : Bundle r)
    (deg : ∀ i, (tail i).natDegree < q ∨ tail i = 0) (agree : Agrees code ys rows tail) :
    Near code ys (encoded h rows tail) := by
  refine ⟨fun i => WhirMaskedTail.degree _ _ (WhirOodBinding.degree h (rows i)) (deg i),_,agree,?_⟩
  intro j hj i
  have eq := (mem_filter.mp hj).2 i
  rw [encoded,WhirMaskedTail.value,← WhirOodBinding.value_eq (WhirOodBinding.degree h (rows i))
    (WhirOodBinding.represents_poly h (rows i))]
  exact eq

theorem recovered (ys : Word r α β) (rows : Rows r) (tail : Bundle r)
    (deg : ∀ i, (tail i).natDegree < q ∨ tail i = 0) (agree : Agrees code ys rows tail) :
    ∃ l, ∀ i j, j < 2^h → decoded h (slot code ys l) i j = rows i j := by
  obtain ⟨l,eq⟩ := covers code ys _ (near code ys rows tail deg agree)
  exact ⟨l,by rw [eq]; exact undo rows tail⟩

def main (w : K) (half : w^(2^19) = -1) : Domain 18 2 (2^18 + 228) where
  agr := LiftWhirAndGkr.round7AgreementUpper 2
  cert := WhirClassicalRounds.main14 (0 : Fin 4)
  limit := by decide +kernel
  small := by unfold WhirTaylor.small; decide +kernel
  pos := by decide
  xs := WhirCosetEvaluation.domain w 20
  distinct := by
    simpa using WhirCosetEvaluation.injective (b := 20) (k := 0)
      (w := w) WhirGoldFour.two (by decide) (by decide) half

theorem main_threshold (w : K) (half : w^(2^19) = -1) :
    (main w half).cert.A = 498073 := by rfl

theorem two_branches (budget : ℕ) (le : budget ≤ 2^128) :
    WhirGkrBooks.risk budget (LiftWhirAndGkr.bjListSize 18 2) (LiftWhirAndGkr.bjListSize 18 2) ≤
      (budget : ENNReal) * (1 / 2^171) :=
  WhirGkrBooks.numeric _ _ _ 171 le (by decide) (by decide +kernel)

end
end FormalProof4FHE.HasteBoots.WhirJointList
