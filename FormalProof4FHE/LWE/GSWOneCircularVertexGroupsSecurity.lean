import FormalProof4FHE.LWE.GSWOneCircularVertexGroupsRank

/-! # Relative vertex bits with a further label -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexGroups
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (hint)

open SingleHint (hidden)

open Restriction (join)
open VertexPad (Fits)

/-! ## Covers of the vertex hint by groups with small average rank -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool
local notation "Form" u:arg => Bits u → Bits (aux k)

def Cover (u : ℕ) (D : Joint) (r : ℝ) :=
  ∀ (f : Ks → ℝ) (δ : ℝ), 0 ≤ δ →
    ∃ H : Form u, Valid k H ∧
      (𝔼 h, f h) - r*δ ≤ (𝔼 z, f (H z)) - rank k D H * δ

theorem average {u : ℕ} (D : Joint) {A : Type} [Fintype A] [Nonempty A]
    (H : A → (Form u)) (hv : ∀ a, Valid k (H a))
    (hm : ∀ f : Ks → ℝ, (𝔼 a, 𝔼 z, f (H a z)) = 𝔼 h, f h)
    {r : ℝ} (hr : (𝔼 a, (rank k D (H a):ℝ)) ≤ r) :
    Cover k u D r := by
  intro f δ hδ
  have hh : (𝔼 a, ((rank k D (H a):ℝ)*δ - 𝔼 z, f (H a z))) ≤ r*δ - 𝔼 h, f h := by
    rw [Finset.expect_sub_distrib,← Finset.expect_mul,hm]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hr hδ) le_rfl
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hh
  exact ⟨H a,hv a,by linarith⟩

theorem finite {u : ℕ} {D : Joint} {p : ℕ} (hd : Fits k D p)
    {δ r : ℝ} (h₀ : 0 ≤ δ) (hb : Bound k u p δ) (h : Cover k u D r) :
    loss k D ≤ r*δ := by
  refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
  obtain ⟨H,hh,he⟩ := h (risk k x D) δ h₀
  exact sub_nonpos.mp (he.trans (sub_nonpos.mpr (diagonal k x hd h₀ hb hh)))

end

theorem secure (u : ℕ → ℕ) (hl : OuterLWE.Secure index u) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D, Fits i D (P.eval i) → Cover i (u i) D (Q.eval i : ℕ) →
        loss i D ≤ δ i := by
  obtain ⟨ε,he,hb⟩ := lwe u hl P
  have hq : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by
    simpa only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] using he
  refine ⟨_,scaled Q hq,fun i D hd hc ↦ ?_⟩
  exact finite i hd (le_max_right (ε i) 0)
    (fun H h F hf x ↦ (hb i H h F hf x).trans (le_max_left _ _)) hc

/-! ## A public XOR record with one hidden bit per group -/

section

def mask {u : ℕ} (z : Bits u) : Equiv.Perm (Bits u) where
  toFun b i := b i ^^ z i
  invFun b i := b i ^^ z i
  right_inv b := by funext i; simp
  left_inv b := by funext i; simp

def copy {u v : ℕ} (p : Fin v → Option (Fin u)) (z : Bits u) : Bits v :=
  fun j ↦ (p j).elim false z

end

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (p : Fin v → Option (Fin u))

def group (b : Bits v) (z : Bits u) : Ks := join e Bool (z,mask (copy p z) b)

def record (h : Ks) : Bits v :=
  let a := (join e Bool).symm h
  mask (copy p a.1) a.2

theorem known (b : Bits v) (z : Bits u) : record k e p (group k e p b z) = b := by
  simp only [record,group,Equiv.symm_apply_apply]
  exact (mask (copy p z)).left_inv b

theorem fresh (f : Ks → ℝ) :
    (𝔼 b, 𝔼 z, f (group k e p b z)) = 𝔼 h, f h := by
  rw [BlockLWE.split e,Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun z _ ↦ Fintype.expect_equiv (mask (copy p z)) _ _ (fun _ ↦ rfl)

theorem valid (b : Bits v) : Valid k (group k e p b) := by
  intro x
  obtain ⟨⟨r,y⟩,rfl⟩ := (join e Bool).surjective x
  let f (z : Bits u) := mask y (mask (copy p (mask r z)) b)
  refine ⟨v,e,f,mask r,?_,?_⟩
  · intro j
    cases h : p j with
    | none => exact Or.inl ⟨b j ^^ y j,fun z ↦ by simp [f,mask,copy,h]⟩
    | some i =>
      exact Or.inr ⟨i,fun a ↦ b j ^^ (a ^^ r i) ^^ y j,fun z ↦ by simp [f,mask,copy,h]⟩
  intro z
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  have he : mask r (mask r z) = z := (mask r).left_inv z
  unfold f
  rw [he]
  cases j <;> simp [group,VertexMessage.flip,Restriction.join,mask,Bool.xor_comm]

end

/-! ## Ordinary LWE after recording all relative vertex bits -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Test" => Table k → ProbComp Bool
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool
local notation "FunctionOf" => Table k → ℝ

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (p : Fin v → Option (Fin u))

def Records (D : Joint) (l : ℕ) :=
  ∃ (label : Ks → Fin l) (G : Bits v → Fin l → (FunctionOf)),
    ∀ h, reaction k D h = G (record k e p h) (label h)

theorem rank_bound {D : Joint} {l : ℕ} (h : Records k e p D l) (b : Bits v) :
    rank k D (group k e p b) ≤ l := by
  obtain ⟨label,G,hg⟩ := h
  rw [← Fintype.card_fin l]
  refine HintRank.expanded _ (G b) fun z ↦ Submodule.subset_span ?_
  exact ⟨label (group k e p b z),by rw [Function.comp_apply,hg,known]⟩

theorem grouped {D : Joint} {l : ℕ} (h : Records k e p D l) : Cover k u D l := by
  refine average k D (group k e p) (valid k e p) (fresh k e p) ?_
  exact Finset.expect_le Finset.univ_nonempty fun b _ ↦ Nat.cast_le.mpr (rank_bound k e p h b)

end

section
local notation "Frame" i:arg u:arg v:arg => Fin u ⊕ Fin v ≃ Fin (aux i)
local notation "Test" i:arg => Bits (aux i) → Table i → ProbComp Bool

theorem records {u : ℕ → ℕ} (hl : OuterLWE.Secure index u) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Frame i (u i) v) p (D : Test i), Fits i D (P.eval i) →
        Records i e p D (Q.eval i) → loss i D ≤ δ i := by
  obtain ⟨δ,hn,hb⟩ := secure u hl P Q
  exact ⟨δ,hn,fun i _ e p D hd hh ↦ hb i D hd (grouped i e p hh)⟩

def Covered (u : ℕ → ℕ) (D : VertexPad.Tests) :=
  ∃ Q : Polynomial ℕ, ∀ᶠ i in atTop, Cover i (u i) (D i) (Q.eval i : ℕ)

theorem near {u : ℕ → ℕ} (hl : OuterLWE.Secure index u) (hu : ∀ᶠ i in atTop, u i ≤ aux i)
    (P : Polynomial ℕ) (D : VertexPad.Tests) (hd : VertexPad.Admissible P D) (hc : Covered u D) :
    VertexPad.Near D := by
  obtain ⟨Q,hq⟩ := hc
  obtain ⟨δ,hn,hb⟩ := secure u hl P Q
  apply (VertexPad.equivalent (BlockLWE.larger hl hu) P D hd).mp
  refine negligible_of_eventuallyLE ?_ hn
  filter_upwards [hq] with i hi
  exact ENNReal.ofReal_le_ofReal ((compare i _).trans (hb i _ (hd i) hi))

theorem stored {u : ℕ → ℕ} (hl : OuterLWE.Secure index u) (hu : ∀ᶠ i in atTop, u i ≤ aux i)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hc : Covered u (fun i ↦ VertexPad.read i (IntervalTriangle.observer i (F i)))) :
    DigitSlice.Secure noise F := by
  apply (VertexPad.compiled (BlockLWE.larger hl hu) P F hf).mpr
  exact near hl hu (FirstMask.budget (NativeTriangle.budget P)) _
    (fun i ↦ VertexPad.build i _ (IntervalTriangle.efficient i P _ (hf i))) hc

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexGroups
