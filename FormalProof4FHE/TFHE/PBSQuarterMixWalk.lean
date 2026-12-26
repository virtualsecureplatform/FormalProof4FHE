module
public import FormalProof4FHE.TFHE.PBSLevelSevenOrder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.QuarterMix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet WordPair letter)

abbrev C4 := Fin 4
abbrev Pos4 := C4 × C4

def mark4 (a : C4) (i : Alphabet) : Pos4 :=
  match i.val with
  | 0 => (0, a)
  | 1 => (a, 0)
  | 2 => (0, 0)
  | _ => (-a, 0)

def paths4 : List C4 → Pos4 → ℕ
  | [], z => if z = 0 then 1 else 0
  | a :: L, z => ∑ i, paths4 L (z - mark4 a i)

def point4 (a : C4) : Z := ⟨16384 * a.val, by omega⟩

theorem coords4 (a b : C4) : point4 (a + b) = point4 a + point4 b :=
  (by decide +kernel : ∀ a b : C4, point4 (a + b) = point4 a + point4 b) a b

theorem inject4 : Function.Injective point4 := by
  intro a b h
  have hh : 16384 * a.val = 16384 * b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

def lift4 : Pos4 →+ WordPair where
  toFun v := (point4 v.1, point4 v.2)
  map_zero' := by simp [show point4 0 = 0 from rfl]
  map_add' _ _ := by ext <;> simp [coords4]

theorem lift4_injective : Function.Injective lift4 :=
  fun _ _ h => Prod.ext (inject4 (congrArg Prod.fst h)) (inject4 (congrArg Prod.snd h))

theorem turn4 (a : C4) (i : Alphabet) :
    letter (point4 a) i = lift4 (mark4 a i) :=
  (by decide +kernel : ∀ a : C4, ∀ i : Alphabet, letter (point4 a) i = lift4 (mark4 a i)) a i

theorem paths_lift4 (L : List C4) (w : Pos4) :
    OrderMix.paths (L.map point4) (lift4 w) = paths4 L w := by
  induction L generalizing w with
  | nil =>
    simp only [List.map_nil, OrderMix.paths, paths4]
    by_cases hw : w = 0
    · simp [hw]
    have hne : lift4 w ≠ 0 := fun h0 => hw (lift4_injective (h0.trans lift4.map_zero.symm))
    simp [hw, hne]
  | cons a L ih =>
    simp only [List.map_cons, OrderMix.paths, paths4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [turn4, ← map_sub, ih]

theorem paths_outside4 (L : List C4) (z : WordPair) (hz : ∀ w : Pos4, lift4 w ≠ z) :
    OrderMix.paths (L.map point4) z = 0 := by
  induction L generalizing z with
  | nil =>
    simp only [List.map_nil, OrderMix.paths]
    exact ite_eq_right fun h0 => hz 0 (lift4.map_zero.trans h0.symm)
  | cons a L ih =>
    simp only [List.map_cons, OrderMix.paths]
    refine Finset.sum_eq_zero fun i _ => ih _ fun w hw => hz (w + mark4 a i) ?_
    rw [map_add, hw, ← turn4, sub_add_cancel]

theorem paths_map_le (L : List C4) (M : ℕ) (h : ∀ w : Pos4, paths4 L w ≤ M) (z : WordPair) :
    OrderMix.paths (L.map point4) z ≤ M := by
  by_cases hex : ∃ w : Pos4, lift4 w = z
  · obtain ⟨w, rfl⟩ := hex
    rw [paths_lift4]
    exact h w
  rw [paths_outside4 L z (fun w hw => hex ⟨w, hw⟩)]
  exact Nat.zero_le M

theorem quarter_dichotomy (x : Z) (h : 2 * x = HalfWave.half) :
    x = point4 1 ∨ x = point4 3 := by
  have hv : ((2 : Z) * x).val = 32768 := congrArg Fin.val h
  have hm : ((2 : Z) * x).val = (2 * x.val) % 65536 := by simp [Fin.mul_def]
  rw [hm] at hv
  have hx := x.isLt
  rcases (by omega : x.val = 16384 ∨ x.val = 49152) with h1 | h3
  · exact .inl (Fin.ext h1)
  exact .inr (Fin.ext h3)

theorem layer_succ_quarter {j : ℕ} {b : Z} (h : OrderMix.layer (j + 1) b) :
    (2 : Z) ^ j * b = point4 1 ∨ (2 : Z) ^ j * b = point4 3 := by
  apply quarter_dichotomy
  rw [← mul_assoc, ← pow_succ', h]

def oddVec : ℕ → ℕ → List C4
  | 0, _ => []
  | k + 1, m => (if m % 2 = 0 then (1 : C4) else (3 : C4)) :: oddVec k (m / 2)

theorem exists_oddVec (L : List Z) (h : ∀ x ∈ L, x = point4 1 ∨ x = point4 3) :
    ∃ m < 2 ^ L.length, L = (oddVec L.length m).map point4 := by
  induction L with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons x xs ih =>
    obtain ⟨m, hlt, hm⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x List.mem_cons_self with hx | hx
    · refine ⟨2 * m, by rw [List.length_cons, pow_succ']; omega, ?_⟩
      have hev : (2 * m) % 2 = 0 := by omega
      have hdv : (2 * m) / 2 = m := by omega
      rw [List.length_cons, oddVec, ite_eq_left hev, hdv,
        List.map_cons, hx, ← hm]
    · refine ⟨2 * m + 1, by rw [List.length_cons, pow_succ']; omega, ?_⟩
      have hod : ¬ (2 * m + 1) % 2 = 0 := by omega
      have hdv : (2 * m + 1) / 2 = m := by omega
      rw [List.length_cons, oddVec, ite_eq_right hod, hdv,
        List.map_cons, hx, ← hm]

structure Row4 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ

structure Grid4 where
  r0 : Row4
  r1 : Row4
  r2 : Row4
  r3 : Row4

def Row4.get (r : Row4) (y : C4) : ℕ :=
  match y.val with
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | _ => r.c3

def Grid4.get (g : Grid4) (z : Pos4) : ℕ :=
  match z.1.val with
  | 0 => g.r0.get z.2
  | 1 => g.r1.get z.2
  | 2 => g.r2.get z.2
  | _ => g.r3.get z.2

def mkRow4 (f : C4 → ℕ) : Row4 := ⟨f 0, f 1, f 2, f 3⟩

def mkGrid4 (f : Pos4 → ℕ) : Grid4 :=
  ⟨mkRow4 (fun y => f (0, y)), mkRow4 (fun y => f (1, y)),
   mkRow4 (fun y => f (2, y)), mkRow4 (fun y => f (3, y))⟩

theorem mkGrid4_get (f : Pos4 → ℕ) (z : Pos4) : (mkGrid4 f).get z = f z := by
  rcases z with ⟨⟨x, _⟩, ⟨y, _⟩⟩
  interval_cases x <;> interval_cases y <;> rfl

def initGrid4 : Grid4 := mkGrid4 (fun z => if z = 0 then 1 else 0)

def stepGrid4 (a : C4) (g : Grid4) : Grid4 :=
  mkGrid4 (fun z =>
    g.get (z - mark4 a 0) + g.get (z - mark4 a 1) +
      g.get (z - mark4 a 2) + g.get (z - mark4 a 3))

def runGrid4 : List C4 → Grid4
  | [] => initGrid4
  | a :: L => stepGrid4 a (runGrid4 L)

theorem runGrid4_get (L : List C4) (z : Pos4) : (runGrid4 L).get z = paths4 L z := by
  induction L generalizing z with
  | nil => rw [runGrid4, initGrid4, mkGrid4_get, paths4]
  | cons a L ih =>
    rw [runGrid4, stepGrid4, mkGrid4_get, paths4, Fin.sum_univ_four]
    simp only [ih, add_assoc]

theorem worst10_grid : ∀ m : Fin 32, ∀ w : Pos4,
    (runGrid4 (oddVec 5 m.val ++ List.replicate 4 (2 : C4))).get w ≤ 18016 := by
  decide +kernel

theorem worst10 (m : Fin 32) (w : Pos4) :
    paths4 (oddVec 5 m.val ++ List.replicate 4 (2 : C4)) w ≤ 18016 := by
  rw [← runGrid4_get]
  exact worst10_grid m w

theorem worst19_grid : ∀ s : Bool, ∀ w : Pos4,
    (runGrid4 (List.replicate 5 (if s then (1 : C4) else (3 : C4)) ++
      List.replicate 3 (2 : C4))).get w ≤ 4416 := by
  decide +kernel

theorem worst19 (s : Bool) (w : Pos4) :
    paths4 (List.replicate 5 (if s then (1 : C4) else (3 : C4)) ++
      List.replicate 3 (2 : C4)) w ≤ 4416 := by
  rw [← runGrid4_get]
  exact worst19_grid s w

theorem map_half_replicate (U : List Z) (a : Z) {r : ℕ}
    (hu : ∀ b ∈ U, a * b = HalfWave.half) (hs : U.length = r) :
    U.map (a * ·) = (List.replicate r (2 : C4)).map point4 := by
  have h1 : U.map (a * ·) = List.replicate r HalfWave.half := by
    rw [← hs]
    exact List.eq_replicate_iff.mpr ⟨List.length_map _, fun b hb => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact hu _ hc⟩
  rw [h1, List.map_replicate]
  rfl

theorem step_pair10 (B U₁ U₀ : List Z) (z : WordPair) (j : ℕ) {M : ℕ}
    (hB : ∀ b ∈ B, (2 : Z) ^ j * b = 0) (hm : ∀ t, OrderMix.paths B t ≤ M)
    (h₁ : ∀ b ∈ U₁, OrderMix.layer (j + 1) b) (hl₁ : U₁.length = 5)
    (h₀ : ∀ b ∈ U₀, OrderMix.layer j b) (hl₀ : U₀.length = 4) :
    OrderMix.paths ((U₁ ++ U₀) ++ B) z ≤ 18016 * M := by
  have hq : ∀ x ∈ U₁.map ((2 : Z) ^ j * ·), x = point4 1 ∨ x = point4 3 := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact layer_succ_quarter (h₁ b hb)
  obtain ⟨m, hlt, hm1⟩ := exists_oddVec (U₁.map ((2 : Z) ^ j * ·)) hq
  rw [List.length_map, hl₁] at hlt hm1
  have hm0 := map_half_replicate U₀ ((2 : Z) ^ j) h₀ hl₀
  have hmap : (U₁ ++ U₀).map ((2 : Z) ^ j * ·) =
      (oddVec 5 m ++ List.replicate 4 (2 : C4)).map point4 := by
    rw [List.map_append, hm1, hm0, ← List.map_append]
  have hh := OrderMix.block B (U₁ ++ U₀) z ((2 : Z) ^ j) hB hm
  rw [hmap] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (paths_map_le _ 18016 (worst10 ⟨m, hlt⟩) _))

theorem step_pair19 (B U₁ U₀ : List Z) (z : WordPair) (j : ℕ) (s : Bool) {M : ℕ}
    (hB : ∀ b ∈ B, (2 : Z) ^ j * b = 0) (hm : ∀ t, OrderMix.paths B t ≤ M)
    (h₁ : ∀ b ∈ U₁, (2 : Z) ^ j * b = point4 (if s then 1 else 3)) (hl₁ : U₁.length = 5)
    (h₀ : ∀ b ∈ U₀, OrderMix.layer j b) (hl₀ : U₀.length = 3) :
    OrderMix.paths ((U₁ ++ U₀) ++ B) z ≤ 4416 * M := by
  have hm1 : U₁.map ((2 : Z) ^ j * ·) =
      (List.replicate 5 (if s then (1 : C4) else (3 : C4))).map point4 := by
    rw [List.map_replicate, ← hl₁]
    exact List.eq_replicate_iff.mpr ⟨List.length_map _, fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact h₁ b hb⟩
  have hm0 := map_half_replicate U₀ ((2 : Z) ^ j) h₀ hl₀
  have hmap : (U₁ ++ U₀).map ((2 : Z) ^ j * ·) =
      (List.replicate 5 (if s then (1 : C4) else (3 : C4)) ++
        List.replicate 3 (2 : C4)).map point4 := by
    rw [List.map_append, hm1, hm0, ← List.map_append]
  have hh := OrderMix.block B (U₁ ++ U₀) z ((2 : Z) ^ j) hB hm
  rw [hmap] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (paths_map_le _ 4416 (worst19 s) _))

end Circuit.QuarterMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
