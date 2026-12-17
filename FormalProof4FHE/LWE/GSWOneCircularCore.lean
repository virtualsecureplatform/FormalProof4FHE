import FormalProof4FHE.LWE.GSWOneCircularTriangleFamily

/-! # Compiling just the hidden triangle inside a full fresh GSW layout -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Core
open GSWSelfKey GSWSampling Recycle Reduction Restriction GSWTranscriptCompiler

variable {q n d l : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (s : Fin d → Bool)
local notation "N" => d.choose 2

def pad := join e Bool (s, fun _ ↦ false)

omit [NeZero q] in
theorem pad_eq : (binaryEmbed (pad e s) : Vec q n) = Restriction.hidden e s := by
  funext i
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u <;> simp [pad, Restriction.hidden, join, binaryEmbed]

def cut (A : Vec q n) : Vec q d := fun i ↦ A (e (.inl i))

omit [NeZero q] in
theorem dot_cut (A : Vec q n) :
    dotProduct (binaryEmbed s) (cut e A) = dotProduct (Restriction.hidden e s) A := by
  unfold dotProduct
  conv_rhs => rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [Restriction.hidden, join, cut]

variable (X : BatchTranscript (ZMod q) d (d.choose 2))

def raiseTerm (h : Product.Term q d) : Product.Term q n := (join e _ (h.1,0), h.2)

def builder (H : BatchTranscript (ZMod q) d (d.choose 2)) : Product.Builder q n 0 := fun _ i j ↦
  match e.symm i, e.symm j with
  | .inl u, .inl v => raiseTerm e (Triangle.read H u v)
  | _, _ => 0

omit [NeZero q] in
theorem raised (h : Product.Term q d) :
    Product.value (binaryEmbed (pad e s)) (raiseTerm e h) =
      Product.value (binaryEmbed s) h := by
  unfold Product.value raiseTerm
  rw [pad_eq, ← dot_cut]
  unfold cut; simp [join]

variable (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p

def term := Product.term g p a (builder e X) 0

def compiler : Compiler (ZMod q) d N M := fun Y ↦
  (fun i j ↦ (term e Y a g p j).1 (e (.inl i)), fun j ↦ (term e Y a g p j).2)

variable (f : Vec q (d.choose 2)) (A : Table (Vec q d) (d.choose 2))
local notation "Y" => encode (binaryEmbed s) A (f + Triangle.signal (q := q) a s)

theorem no_miss (T : ℕ) (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ T) :
    ¬Product.miss g p a (builder e Y) T (pad e s, 0, 0) := by
  rintro ⟨i,j,hij,hbad⟩
  apply hbad.not_ge
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  have hz : (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ T := by
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le T)
  cases u <;> cases v
  case inl.inl u v =>
    have huv : u ≠ v := by intro h; subst v; exact hij rfl
    simp only [builder, Equiv.symm_apply_apply, raised]
    rw [pad_eq]
    have hx : Product.value (binaryEmbed s) (Triangle.read Y u v) +
        2 ^ a * Restriction.hidden e s (e (.inl u)) * Restriction.hidden e s (e (.inl v)) = f (Triangle.slot u v huv) := by
      simp only [Triangle.read, dite_eq_left huv, encode, batch, Product.value, Pi.add_apply,
        Triangle.signal_slot a s u v huv, vecMul, dotProduct, mul_neg, Finset.sum_neg_distrib,
        Restriction.hidden, join, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inl]
      abel
    rw [hx]
    exact hf _
  all_goals simpa [builder, Product.value, pad, binaryEmbed, join] using hz

theorem compile_bound (T : ℕ) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ 2 ^ a)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ T) :
    ¬bad (compiler e a g p) (internal e g p) (2^a) (s, Y, 0) := by
  rintro ⟨i, hi⟩
  have hc := Product.column_bound g p a (builder e Y) T hb hs (pad e s, 0, 0)
    (no_miss e s a g p f A T hf) i
  apply hi.not_ge
  simp only [pad_eq, Product.value] at hc
  rw [← dot_cut] at hc
  simpa only [Reduction.residual, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, zero_add,
    compiler, term, vecMul, cut, internal] using! hc

end FormalProof4FHE.LWE.GSWOneCircular.Core
