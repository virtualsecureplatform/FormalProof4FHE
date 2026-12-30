import FormalProof4FHE.LWE.GSWOneCircularParityStoredSecurity

/-! # A shared circuit with unbounded parity and a weighted approximation error -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityCircuit
open Finset OracleComp
open scoped FormalProof4FHE ENNReal
open MajorityBasis (Degree)
open PolynomialBatch (field)
open PolynomialStored (Exact lottery best inputs)
open BinaryProbe (norGate trial err)
open ParityFormula (read_field)
open ParityStored (mass pureTest)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Signals)
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open Extrapolate (score)

/-! ## Binary arithmetic on a shared list of gates with different degrees -/

section
variable {X : Type} {d e m n r : ℕ}
local notation "R" => ZMod 2
local notation "Fn" => X → ZMod 2
local notation "Bank" => ℕ → Set (X → ZMod 2)
local notation "Base" => Set (X → ZMod 2)

/-- A wire is available at its assigned degree. A sum can reuse that degree. -/
inductive Expr (S : Bank) : ℕ → (Fn) → Prop
  | wire {f : Fn} {d : ℕ} (h : f ∈ S d) : Expr S d f
  | const (d : ℕ) (c : R) : Expr S d (fun _ ↦ c)
  | add {f g : Fn} {d : ℕ} (hf : Expr S d f) (hg : Expr S d g) :
      Expr S d (fun x ↦ f x + g x)
  | mul {f g : Fn} {d e : ℕ} (hf : Expr S d f) (hg : Expr S e g) :
      Expr S (d+e) (fun x ↦ f x * g x)
  | mono {f : Fn} {d e : ℕ} (hf : Expr S d f) (h : d ≤ e) : Expr S e f

def start (V : Base) : Bank := fun d ↦ {f | d = 1 ∧ f ∈ V}

def append (S : Bank) (d : ℕ) (g : Fin m → (Fn)) : Bank :=
  fun e ↦ S e ∪ {f | e = d ∧ f ∈ Set.range g}

def Gate (S : Bank) (b : ℕ) (g : Fn) :=
  ∃ (a : ℕ) (f : Fin a → (Fn)), (∀ i, Expr S b (f i)) ∧
    g = fun x ↦ norGate (fun i ↦ f i x)

/-- r is the number of checks per NOR. Only the number of NOR gates counts towards n. -/
inductive Program (V : Base) (r : ℕ) : ℕ → (Bank) → Prop
  | init : Program V r 0 (start V)
  | next {n b m : ℕ} {S : Bank} (p : Program V r n S)
      {g : Fin m → (Fn)} (hg : ∀ i, Gate S b (g i)) :
      Program V r (n+m) (append S (r*b) g)

def Computes (V : Base) (r n d : ℕ) (f : Fn) :=
  ∃ (a : ℕ) (S : Bank), a ≤ n ∧ Program V r a S ∧ Expr S d f

def Reader (W : Signals X) (r n d : ℕ) (f : X → Bool) :=
  Computes (inputs W) r n d (field ∘ f)

variable {V : Set (X → ZMod 2)} {S : ℕ → Set (X → ZMod 2)} {G : Set X}

def Represents (V : Base) (G : Set X) (d : ℕ) (f : Fn) :=
  ∃ P, Degree V d P ∧ ∀ x ∈ G, P x = f x

def Models (V : Base) (G : Set X) (S : Bank) :=
  ∀ d f, f ∈ S d → Represents V G d f

theorem expr (hs : Models V G S) {f : Fn} (hf : Expr S d f) :
    Represents V G d f := by
  induction hf with
  | wire h => exact hs _ _ h
  | const b c => exact ⟨_,.const b c,fun _ _ ↦ rfl⟩
  | add _ _ ih ig =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,j⟩ := ig
    exact ⟨_,.plus hp hq,fun x hx ↦ congrArg₂ (· + ·) (h x hx) (j x hx)⟩
  | mul _ _ ih ig =>
    obtain ⟨p,hp,h⟩ := ih
    obtain ⟨q,hq,j⟩ := ig
    exact ⟨_,.times hp hq,fun x hx ↦ congrArg₂ (· * ·) (h x hx) (j x hx)⟩
  | mono _ he ih =>
    obtain ⟨p,hp,h⟩ := ih
    exact ⟨_,.mono hp he,h⟩

theorem initial (V : Base) : Models V Set.univ (start V) := by
  rintro _ f ⟨rfl,hf⟩
  exact ⟨_,.var hf,fun _ _ ↦ rfl⟩

theorem weaken {H : Set X} {f : Fn} (h : H ⊆ G) (hf : Represents V G d f) :
    Represents V H d f := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp,fun x hx ↦ he x (h hx)⟩

end

/-! ## A single exceptional set for all gates -/

section
variable {X : Type} {d e m n r : ℕ}
local notation "Fn" => X → ZMod 2
variable {V : Set (X → ZMod 2)} {S : ℕ → Set (X → ZMod 2)} {G : Set X}
variable [Fintype X] {w : X → ℝ}
local notation "totalW" => (∑ x, w x)

noncomputable def off (G : Set X) (x : X) : ℝ := if x ∈ G then 0 else 1

noncomputable def loss (w : X → ℝ) (G : Set X) := ∑ x, w x * off G x

noncomputable def fee (w : X → ℝ) (r n : ℕ) := (n:ℝ) * ((∑ x, w x) * (1/2:ℝ)^r)

omit [Fintype X] in
theorem off_nonneg (G : Set X) (x : X) : 0 ≤ off G x := by
  unfold off
  split <;> norm_num

theorem gate (hw : ∀ x, 0 ≤ w x) (r : ℕ) (hs : Models V G S)
    {g : Fn} (hg : Gate S d g) :
    ∃ H, Represents V (G ∩ H) (r*d) g ∧ loss w H ≤ totalW * (1/2:ℝ)^r := by
  obtain ⟨a,f,hf,rfl⟩ := hg
  choose p hp h using fun i ↦ expr hs (hf i)
  let F := fun x i ↦ f i x
  obtain ⟨U,hU⟩ := BinaryProbe.choose r hw F
  let H := {x | norGate (F x) = trial U (F x)}
  refine ⟨H,⟨_,BinaryProbe.trial_degree hp U,?_⟩,?_⟩
  · rintro x ⟨hx,he⟩
    change trial U (fun i ↦ p i x) = norGate (F x)
    rw [show (fun i ↦ p i x) = F x from funext fun i ↦ h i x hx]
    exact Eq.symm he
  simpa only [loss,off,H,Set.mem_ofPred,BinaryProbe.err,BinaryProbe.miss,
    Function.comp_apply] using hU

omit [Fintype X] in
theorem off_meet (G : Set X) (H : Fin m → Set X) (x : X) :
    off (G ∩ ⋂ i, H i) x ≤ off G x + ∑ i, off (H i) x := by
  have hz := sum_nonneg (s := univ) (fun i _ ↦ off_nonneg (H i) x)
  by_cases hx : x ∈ G
  · by_cases he : ∀ i, x ∈ H i
    · simp [off,hx,he]
    push Not at he
    obtain ⟨i,hi⟩ := he
    have hk := single_le_sum (f := fun j ↦ off (H j) x) (fun j _ ↦ off_nonneg (H j) x)
      (mem_univ i)
    rw [show off (H i) x = 1 from ite_eq_right hi] at hk
    refine le_add_of_nonneg_of_le (off_nonneg _ _) (le_trans ?_ hk)
    unfold off
    split <;> norm_num
  exact le_add_of_le_of_nonneg (by simp [off,hx]) hz

theorem meet (hw : ∀ x, 0 ≤ w x) (H : Fin m → Set X) :
    loss w (G ∩ ⋂ i, H i) ≤ loss w G + ∑ i, loss w (H i) := by
  unfold loss
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (off_meet _ _ _) (hw x)

theorem extend (hw : ∀ x, 0 ≤ w x) (hs : Models V G S)
    (he : loss w G ≤ fee w r n) {g : Fin m → (Fn)} (hg : ∀ i, Gate S d (g i)) :
    ∃ H, Models V H (append S (r*d) g) ∧ loss w H ≤ fee w r (n+m) := by
  choose H h he' using fun i ↦ gate hw r hs (hg i)
  refine ⟨G ∩ ⋂ i, H i,?_,(meet hw H).trans ?_⟩
  · rintro b f (hf|⟨rfl,i,rfl⟩)
    · exact weaken Set.inter_subset_left (hs b f hf)
    exact weaken (G := G ∩ H i) (H := G ∩ ⋂ i, H i)
      (fun x hx ↦ ⟨hx.1,Set.mem_iInter.mp hx.2 i⟩) (h i)
  refine (add_le_add he (sum_le_sum (fun i _ ↦ he' i))).trans ?_
  simp only [fee,Nat.cast_add,add_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

theorem common (hw : ∀ x, 0 ≤ w x) (h : Program V r n S) :
    ∃ H, Models V H S ∧ loss w H ≤ fee w r n := by
  induction h with
  | init => exact ⟨Set.univ,initial _,by simp [loss,off,fee]⟩
  | next _ hg ih =>
    obtain ⟨H,hs,he⟩ := ih
    exact extend hw hs he hg

end

/-! ## Weighted error and comparison for two experiments -/

section
variable {X : Type} {d e m n r : ℕ}
local notation "Fn" => X → ZMod 2
variable {V : Set (X → ZMod 2)} {S : ℕ → Set (X → ZMod 2)} {G : Set X}
variable [Fintype X] {w : X → ℝ}

noncomputable def charge (r n : ℕ) : ℝ := 2 * (n:ℝ) * (1/2:ℝ)^r

theorem polynomial (hw : ∀ x, 0 ≤ w x) {f : Fn} (hf : Computes V r n d f) :
    ∃ p, Degree V d p ∧ err w f p ≤ fee w r n := by
  obtain ⟨a,T,ha,hT,hf⟩ := hf
  obtain ⟨H,hs,he⟩ := common hw hT
  obtain ⟨p,hp,h⟩ := expr hs hf
  refine ⟨p,hp,le_trans ?_ (he.trans ?_)⟩
  · refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hw x)
    by_cases hx : x ∈ H
    · simp [off,hx,BinaryProbe.miss,h x hx]
    simpa only [off,ite_eq_right hx] using BinaryProbe.miss_le (f x) (p x)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha)
    (mul_nonneg (sum_nonneg fun x _ ↦ hw x) (by positivity))

variable {W : Signals X}

theorem boolean (hw : ∀ x, 0 ≤ w x) {f : X → Bool} (hf : Reader W r n d f) :
    ∃ g, Exact W d g ∧ err w (field ∘ f) (field ∘ g) ≤ fee w r n := by
  obtain ⟨p,hp,he⟩ := polynomial hw hf
  refine ⟨_,ParityFormula.exact_of_degree hp,?_⟩
  simpa only [Function.comp_def,read_field] using he

theorem approximate (P Q : ProbComp X) {f : X → Bool} (hf : Reader W r n d f) :
    ∃ g, Exact W d g ∧ |score P (pureTest f) - score Q (pureTest f)| ≤
      |score P (pureTest g) - score Q (pureTest g)| + charge r n := by
  let w := fun x ↦ mass P x + mass Q x
  have hw (x) : 0 ≤ w x := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  obtain ⟨g,hg,he⟩ := boolean hw hf
  have hs : fee w r n = charge r n := by
    simp only [fee,w,ParityStored.mass,sum_add_distrib,total,charge]
    ring
  rw [hs] at he
  have h : |score P (pureTest f) - score P (pureTest g)| +
      |score Q (pureTest f) - score Q (pureTest g)| ≤ charge r n := by
    refine (add_le_add (ParityStored.cost P f g) (ParityStored.cost Q f g)).trans ?_
    simpa only [BinaryProbe.err,w,add_mul,sum_add_distrib] using he
  refine ⟨g,hg,?_⟩
  linarith [abs_sub_le (score P (pureTest f)) (score P (pureTest g)) (score Q (pureTest f)),
    abs_sub_le (score P (pureTest g)) (score Q (pureTest g)) (score Q (pureTest f)),
    abs_sub_comm (score Q (pureTest f)) (score Q (pureTest g))]

theorem reduce (P Q : ProbComp X)
    {D : X → ProbComp Bool} (h : lottery (Reader W r n d) D) :
    ∃ F, lottery (Exact W d) F ∧
      |score P D - score Q D| ≤ |score P F - score Q F| + charge r n := by
  obtain ⟨f,hf,he⟩ := best h P Q
  obtain ⟨g,hg,hb⟩ := approximate P Q hf
  exact ⟨_,PolynomialStored.single hg,he.trans hb⟩

end

/-! ## Shared layers with unrestricted parity between NOR gates -/

section
variable {X : Type} {d e m n r : ℕ}
local notation "Fn" => X → ZMod 2
local notation "Base" => Set (X → ZMod 2)
variable {V : Set (X → ZMod 2)} {S : ℕ → Set (X → ZMod 2)} {G : Set X}
variable {W : Set (X → ZMod 2)}

def affine (V : Base) : Base := {f | Degree V 1 f}

def NOR (W : Base) (g : Fn) :=
  ∃ (a : ℕ) (f : Fin a → (Fn)), (∀ i, f i ∈ affine W) ∧
    g = fun x ↦ norGate (fun i ↦ f i x)

/-- d layers, n NOR gates in total. Raw inputs and all earlier gates remain available. -/
inductive Layers (V : Base) : ℕ → ℕ → (Base) → Prop
  | init : Layers V 0 0 V
  | next {d n a : ℕ} {W : Base} (p : Layers V d n W)
      {g : Fin a → (Fn)} (h : ∀ i, NOR W (g i)) :
      Layers V (d+1) (n+a) (W ∪ Set.range g)

/-- The output may be a degree e polynomial of all gates and inputs. -/
def Circuit (B : Signals X) (n d e : ℕ) (f : X → Bool) :=
  ∃ a W, a ≤ n ∧ Layers (inputs B) d a W ∧ Degree W e (field ∘ f)

theorem input_affine {f : Fn} (h : f ∈ W) : f ∈ affine W := Degree.var h

theorem flip {f : Fn} (h : f ∈ affine W) :
    (fun x ↦ 1 + f x) ∈ affine W := Degree.plus (.const _ _) h

theorem xor (f : Fin n → (Fn)) (h : ∀ i, f i ∈ affine W) :
    (fun x ↦ ∑ i, f i x) ∈ affine W := BinaryProbe.sum_degree h univ

theorem upgrade {f : Fn} (hf : Expr S d f) (g : Fin n → (Fn)) (e : ℕ) :
    Expr (append S e g) d f := by
  induction hf with
  | wire h => exact .wire (Or.inl h)
  | const b c => exact .const b c
  | add _ _ ih ig => exact .add ih ig
  | mul _ _ ih ig => exact .mul ih ig
  | mono _ he ih => exact .mono ih he

theorem substitute (h : ∀ f ∈ W, Expr S d f) {f : Fn} (hf : Degree W e f) :
    Expr S (e*d) f := by
  induction hf with
  | const u c => exact .const _ c
  | var hv => rw [one_mul]; exact h _ hv
  | plus _ _ ih ig => exact .add ih ig
  | times _ _ ih ig => rw [add_mul]; exact .mul ih ig
  | mono _ he ih => exact .mono ih (Nat.mul_le_mul_right _ he)

theorem linear (h : ∀ f ∈ W, Expr S d f) {f : Fn} (hf : f ∈ affine W) :
    Expr S d f := by
  have he := substitute h (e := 1) hf
  rwa [one_mul] at he

theorem compile (hr : 1 ≤ r) (h : Layers V d n W) :
    ∃ T, Program V r n T ∧ ∀ f ∈ W, Expr T (r^d) f := by
  induction h with
  | init =>
    rw [pow_zero]
    exact ⟨_,.init,fun _ hf ↦ .wire ⟨rfl,hf⟩⟩
  | @next d n a W _ g hg ih =>
    obtain ⟨T,hp,hs⟩ := ih
    have h₀ (i) : Gate T (r^d) (g i) := by
      obtain ⟨b,f,hf,he⟩ := hg i
      exact ⟨b,f,fun j ↦ linear hs (hf j),he⟩
    rw [pow_succ']
    refine ⟨_,.next hp h₀,?_⟩
    rintro f (hf|⟨i,rfl⟩)
    · exact .mono (upgrade (hs f hf) g _) (Nat.le_mul_of_pos_left _ hr)
    exact .wire (Or.inr ⟨rfl,i,rfl⟩)

theorem reader (hr : 1 ≤ r) {B : Signals X} {f : X → Bool} (h : Circuit B n d e f) :
    Reader B r n (e*r^d) f := by
  obtain ⟨a,W,ha,hW,hf⟩ := h
  obtain ⟨T,hp,hs⟩ := compile hr hW
  exact ⟨a,T,ha,hp,substitute hs hf⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityCircuit
