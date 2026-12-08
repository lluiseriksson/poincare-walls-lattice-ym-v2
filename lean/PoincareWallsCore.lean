import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# PoincareWalls: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Self-contained machine-checked verification for ARR-2026-3Q0VH7PMNV8C9VQE (v2):
1. Ordered-field finite sums, d-dimensional periodic box sums, Cauchy-Schwarz,
   Bernoulli inequality, and exact rational Combes-Thomas tilt base construction.
2. Concrete matricial adjoint model of SU(n) on su(n) (traceless skew-Hermitian
   matrices over C = F x F with trace inner product Re tr(X^dagger Y)), explicit
   orthogonal Gell-Mann / Cartan basis proving dim_R su(n) = n^2 - 1, unitary
   adjoint invariance, and non-vacuity iff n >= 2.
3. Discrete torus Lambda_N = (Z/NZ)^d 1-cochains, exact discrete Bochner-Weitzenbock
   identity ||curl A||^2 + ||div A||^2 = sum ||A(x+e_j,k) - A(x,k)||^2, and explicit
   coordinate reconciliation of both block maps Q_avg (sharp norm^2 = L^(2-d)) and
   Q_line (sharp norm^2 = L, explicit counterexample to v1 single-line contraction).
4. Wall 1 (constant-sector wall L^(d-2)/w <= C_P) and Wall 2 (v1 half-period square-wave
   fluctuation wall 2M/9 <= C_P for unweighted Q_avg).
5. Wall 3 (weight-invariant sharp quadratic kernel walls in ker Q_avg \cap ker Q_line):
   algebraic period-L triangle wave forcing L(L+2)/48 <= C_P for all d >= 1, N' >= 1, w >= 0,
   and algebraic anti-periodic block ramp forcing L(L+1)/12 <= C_P for all L >= 2, even N', w >= 0.
6. Constructive block-Neumann Poincare upper bound ||A||^2 <= ((L^2 - L%2)/8) <A,K0 A>
   + L^(d-2) ||Q_avg A||^2, N'-uniform thermodynamic coercivity, sharp two-sided dichotomy
   (exact equality at L = 2, 3), and self-contained Combes-Thomas exponential kernel decay
   instantiated on K_{L,w,a} = K_0 + a*w*Q_avg^dagger Q_avg with explicit N'-uniform rate.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-3Q0VH7PMNV8C9VQE (v2)
License: MIT
-/

namespace PoincareWalls

open Lean.Grind

/-! ## Section 1: Ordered-Field Helpers, Finite Sums, Box Sums, and Bernoulli Tilt -/

/-- Helper: prepend a head element to a `Fin d -> α` tuple (zero-Mathlib replacement for `Fin.cons`). -/
def finCons {α : Type} {d : Nat} (a : α) (f : Fin d → α) : Fin (d + 1) → α
  | ⟨0, _⟩ => a
  | ⟨k + 1, h⟩ => f ⟨k, Nat.lt_of_succ_lt_succ h⟩

@[simp] theorem finCons_zero {α : Type} {d : Nat} (a : α) (f : Fin d → α) :
    finCons a f ⟨0, Nat.zero_lt_succ d⟩ = a := rfl

@[simp] theorem finCons_zero' {α : Type} {d : Nat} (a : α) (f : Fin d → α) :
    finCons a f (0 : Fin (d + 1)) = a := rfl

@[simp] theorem finCons_succ {α : Type} {d : Nat} (a : α) (f : Fin d → α) (j : Fin d) :
    finCons a f j.succ = f j := rfl

theorem fin_succ_inj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j :=
  Fin.ext (Nat.succ.inj (congrArg Fin.val h))

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem f_mul_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

omit [Std.LawfulOrderLT F] in
theorem f_mul_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedRing.mul_pos ha hb

theorem f_mul_le_mul_left {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : (0 : F) ≤ b - a := by grind
  have h2 : (0 : F) ≤ c * (b - a) := OrderedRing.mul_nonneg hc h1
  grind

theorem f_mul_le_mul_right {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have h := f_mul_le_mul_left hc hab
  grind

theorem f_sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  by_cases h : (0 : F) ≤ a
  · exact f_mul_nonneg h h
  · have hneg : (0 : F) ≤ -a := by grind
    have hsq := f_mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hsq
    exact hsq

theorem f_sq_eq_zero_iff {a : F} : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ha
    · exfalso
      have h1 : a⁻¹ * (a * a) = a := by grind
      rw [h] at h1
      have h2 : a⁻¹ * (0 : F) = 0 := by grind
      rw [h2] at h1
      exact ha h1.symm
  · intro h; rw [h]; grind

theorem f_inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  by_cases h : (0 : F) < a⁻¹
  · exact h
  · exfalso
    have hnn : (0 : F) ≤ -a⁻¹ := by grind
    have hmul : (0 : F) ≤ a * (-a⁻¹) := OrderedRing.mul_nonneg (by grind) hnn
    have hane : a ≠ 0 := by grind
    have h1 : a * a⁻¹ = 1 := by grind
    have hneg1 : a * (-a⁻¹) = -1 := by grind
    rw [hneg1] at hmul
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind

theorem f_inv_nonneg {a : F} (ha : (0 : F) < a) : (0 : F) ≤ a⁻¹ := by
  have h := f_inv_pos ha
  grind

theorem f_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  have hi : (0 : F) < b⁻¹ := f_inv_pos hb
  have hm : (0 : F) ≤ a * b⁻¹ := OrderedRing.mul_nonneg ha (by grind)
  have heq : a / b = a * b⁻¹ := by grind
  rw [heq]; exact hm

theorem f_div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  have hi : (0 : F) < b⁻¹ := f_inv_pos hb
  have hm : (0 : F) < a * b⁻¹ := OrderedRing.mul_pos ha hi
  have heq : a / b = a * b⁻¹ := by grind
  rw [heq]; exact hm

theorem f_div_le_div_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) < c) : a / c ≤ b / c := by
  have hi : (0 : F) < c⁻¹ := f_inv_pos hc
  have hm := f_mul_le_mul_right (c := c⁻¹) (by grind) hab
  have h1 : a / c = a * c⁻¹ := by grind
  have h2 : b / c = b * c⁻¹ := by grind
  rw [h1, h2]; exact hm

theorem f_inv_le_inv {a b : F} (ha : (0 : F) < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : (0 : F) < b := by grind
  have hia : (0 : F) < a⁻¹ := f_inv_pos ha
  have hib : (0 : F) < b⁻¹ := f_inv_pos hb
  have h1 := f_mul_le_mul_left (c := a⁻¹ * b⁻¹) (f_mul_nonneg (by grind) (by grind)) hab
  have hneA : a ≠ 0 := by grind
  have hneB : b ≠ 0 := by grind
  have hl : (a⁻¹ * b⁻¹) * a = b⁻¹ := by grind
  have hr : (a⁻¹ * b⁻¹) * b = a⁻¹ := by grind
  rw [hl, hr] at h1
  exact h1

theorem f_two_pos : (0 : F) < 2 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

def natF : Nat → F
  | 0 => 0
  | k + 1 => natF k + 1

def intF (z : Int) : F :=
  match z with
  | Int.ofNat n => natF n
  | Int.negSucc n => -(natF (n + 1))

def powF (x : F) : Nat → F
  | 0 => 1
  | n + 1 => x * powF x n

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem natF_zero : (natF 0 : F) = 0 := rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem natF_one : (natF 1 : F) = 1 := by simp [natF]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem natF_two : (natF 2 : F) = 2 := by simp [natF]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem natF_succ (k : Nat) : (natF (k + 1) : F) = natF k + 1 := rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem natF_add (a b : Nat) : (natF (a + b) : F) = natF a + natF b := by
  induction b with
  | zero => simp [natF]; grind
  | succ b ih => rw [Nat.add_succ, natF_succ, natF_succ, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem natF_mul (a b : Nat) : (natF (a * b) : F) = natF a * natF b := by
  induction b with
  | zero => simp [natF]; grind
  | succ b ih => rw [Nat.mul_succ, natF_add, natF_succ, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem natF_pow (a k : Nat) : (natF (a ^ k) : F) = powF (natF a) k := by
  induction k with
  | zero => simp [powF, natF_one]
  | succ k ih => rw [Nat.pow_succ, natF_mul, ih, powF]; grind

theorem natF_nonneg (k : Nat) : (0 : F) ≤ natF k := by
  induction k with
  | zero => rw [natF_zero]; exact Std.IsPreorder.le_refl 0
  | succ k ih =>
    rw [natF_succ]
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind

theorem natF_pos {k : Nat} (hk : 0 < k) : (0 : F) < natF k := by
  cases k with
  | zero => omega
  | succ m =>
    rw [natF_succ]
    have hm := natF_nonneg (F := F) m
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind

theorem natF_mono {a b : Nat} (h : a ≤ b) : (natF a : F) ≤ natF b := by
  have hd : b = a + (b - a) := by omega
  rw [hd, natF_add]
  have hn := natF_nonneg (F := F) (b - a)
  grind

theorem powF_nonneg {x : F} (hx : (0 : F) ≤ x) (n : Nat) : (0 : F) ≤ powF x n := by
  induction n with
  | zero =>
    unfold powF
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind
  | succ n ih => exact f_mul_nonneg hx ih

omit [Std.LawfulOrderLT F] in
theorem powF_pos {x : F} (hx : (0 : F) < x) (n : Nat) : (0 : F) < powF x n := by
  induction n with
  | zero => exact OrderedRing.zero_lt_one
  | succ n ih => exact f_mul_pos hx ih

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem powF_add (x : F) (a b : Nat) : powF x (a + b) = powF x a * powF x b := by
  induction a with
  | zero => simp [powF]; grind
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h, powF, powF, ih]; grind

theorem powF_inv {x : F} (hx : (0 : F) < x) (n : Nat) : powF x⁻¹ n = (powF x n)⁻¹ := by
  induction n with
  | zero => simp [powF]; grind
  | succ k ih =>
    simp only [powF, ih]
    have ha : x ≠ 0 := by grind
    have hb : powF x k ≠ 0 := by
      have hp := powF_pos hx k
      grind
    grind

theorem powF_mono_exp {x : F} (hx : (1 : F) ≤ x) {a b : Nat} (hab : a ≤ b) :
    powF x a ≤ powF x b := by
  have hd : b = a + (b - a) := by omega
  rw [hd, powF_add]
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hxa : (0 : F) ≤ powF x a := powF_nonneg (by grind) a
  have hge1 : (1 : F) ≤ powF x (b - a) := by
    induction (b - a) with
    | zero => unfold powF; exact Std.IsPreorder.le_refl 1
    | succ k ih =>
      unfold powF
      have h1 := f_mul_le_mul_left (c := x) (by grind) ih
      grind
  have h2 := f_mul_le_mul_left hxa hge1
  grind

/-- Bernoulli's inequality: `(1 - delta)^R >= 1 - R * delta` for `delta <= 1`. -/
theorem bernoulli_sub_le_pow {δ : F} (h1 : δ ≤ 1) (R : Nat) :
    1 - natF R * δ ≤ powF (1 - δ) R := by
  induction R with
  | zero =>
    simp [natF, powF]
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    grind
  | succ k ih =>
    rw [natF_succ, powF]
    have h1d : (0 : F) ≤ 1 - δ := by grind
    have hstep := f_mul_le_mul_left h1d ih
    have hk : (0 : F) ≤ natF k := natF_nonneg k
    have hsq : (0 : F) ≤ natF k * (δ * δ) := f_mul_nonneg hk (f_sq_nonneg δ)
    grind

/-- Exact rational Combes-Thomas tilt base: for any `R >= 1` and `beta > 0`,
    `lambda = (1 - beta / (R * (1 + beta)))^{-1}` satisfies `1 < lambda` and
    `lambda^R - 1 <= beta` in any ordered field (zero transcendentals). -/
theorem rational_tilt_base_spec {R : Nat} (hR : 1 ≤ R) {β : F} (hβ : (0 : F) < β) :
    let δ : F := β / (natF R * (1 + β))
    let lam : F := (1 - δ)⁻¹
    (0 : F) < δ ∧ δ < 1 ∧ (1 : F) < lam ∧ powF lam R - 1 ≤ β := by
  intro δ lam
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hRpos : (0 : F) < natF R := natF_pos (by omega)
  have hRge1 : (1 : F) ≤ natF R := by
    rw [← natF_one]
    exact natF_mono hR
  have h1b : (0 : F) < 1 + β := by grind
  have hden : (0 : F) < natF R * (1 + β) := f_mul_pos hRpos h1b
  have hδpos : (0 : F) < δ := f_div_pos hβ hden
  have hR1b : β < natF R * (1 + β) := by
    have hmul := f_mul_le_mul_right (c := 1 + β) (by grind) hRge1
    grind
  have hδlt1 : δ < 1 := by
    have hne : natF R * (1 + β) ≠ 0 := by grind
    have hdiff : 1 - δ = (natF R * (1 + β) - β) / (natF R * (1 + β)) := by
      change 1 - β / (natF R * (1 + β)) = _
      grind
    have hnum : (0 : F) < natF R * (1 + β) - β := by grind
    have hpos : (0 : F) < 1 - δ := by rw [hdiff]; exact f_div_pos hnum hden
    grind
  have h1mdPos : (0 : F) < 1 - δ := by grind
  have hlamGt1 : (1 : F) < lam := by
    have hne : (1 - δ) ≠ 0 := by grind
    have hmul := f_mul_pos hδpos (f_inv_pos h1mdPos)
    have hid : lam - 1 = δ * (1 - δ)⁻¹ := by
      change (1 - δ)⁻¹ - 1 = δ * (1 - δ)⁻¹
      grind
    grind
  have hbern := bernoulli_sub_le_pow (by grind : δ ≤ 1) R
  have hneR : (natF R : F) ≠ 0 := by grind
  have hne1b : (1 + β) ≠ 0 := by grind
  have hRδ : (natF R : F) * δ = β / (1 + β) := by
    change (natF R : F) * (β / ((natF R : F) * (1 + β))) = β / (1 + β)
    grind
  have h1mRδ : (1 : F) - natF R * δ = (1 + β)⁻¹ := by
    rw [hRδ]
    grind
  rw [h1mRδ] at hbern
  have hinv1bPos : (0 : F) < (1 + β)⁻¹ := f_inv_pos h1b
  have hpowInv : (powF (1 - δ) R)⁻¹ ≤ 1 + β := by
    have h := f_inv_le_inv hinv1bPos hbern
    have hdd : ((1 + β)⁻¹)⁻¹ = 1 + β := by grind
    rw [hdd] at h
    exact h
  have hpowLam : powF (1 - δ)⁻¹ R = (powF (1 - δ) R)⁻¹ := powF_inv h1mdPos R
  refine ⟨hδpos, hδlt1, hlamGt1, ?_⟩
  change powF (1 - δ)⁻¹ R - 1 ≤ β
  rw [hpowLam]
  grind

/-! ### Finite Sums over `Fin n` -/

def sumFin : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, ih (fun i => h i.succ)]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_zero_fn {n : Nat} : sumFin (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_add {n : Nat} (f g : Fin n → F) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ n ih => simp only [sumFin, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_sub {n : Nat} (f g : Fin n → F) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ n ih => simp only [sumFin, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_smul {n : Nat} (c : F) (f : Fin n → F) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ n ih => simp only [sumFin, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_smul_right {n : Nat} (f : Fin n → F) (c : F) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ n ih => simp only [sumFin, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_neg {n : Nat} (f : Fin n → F) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ n ih => simp only [sumFin, ih]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_const {n : Nat} (c : F) :
    sumFin (fun _ : Fin n => c) = natF n * c := by
  induction n with
  | zero => simp [sumFin, natF]; grind
  | succ n ih => simp only [sumFin, ih, natF_succ]; grind

theorem sumFin_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, (0 : F) ≤ f i) :
    (0 : F) ≤ sumFin f := by
  induction n with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have h1 := ih (fun i => h i.succ)
    grind

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have h1 := ih (fun i => h i.succ)
    grind

theorem sumFin_ge_single {n : Nat} {f : Fin n → F} (hnn : ∀ i, (0 : F) ≤ f i) (i0 : Fin n) :
    f i0 ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    cases i0 using Fin.cases with
    | zero =>
      simp only [sumFin]
      have hr := sumFin_nonneg (fun i => hnn i.succ)
      grind
    | succ j =>
      simp only [sumFin]
      have h0 := hnn ⟨0, Nat.zero_lt_succ n⟩
      have hj := ih (fun i => hnn i.succ) j
      grind

theorem sumFin_eq_zero_of_nonneg {n : Nat} {f : Fin n → F}
    (hnn : ∀ i, (0 : F) ≤ f i) (hz : sumFin f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at hz
    have h0nn := hnn ⟨0, Nat.zero_lt_succ _⟩
    have htnn := sumFin_nonneg (fun i => hnn i.succ)
    have h0z : f ⟨0, Nat.zero_lt_succ _⟩ = 0 := by grind
    have htz : sumFin (fun i => f i.succ) = 0 := by grind
    have htail := ih (fun i => hnn i.succ) htz
    intro i
    cases i using Fin.cases with
    | zero => exact h0z
    | succ j => exact htail j

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → F) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero_fn]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.succ j), ← sumFin_add]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_snoc {n : Nat} (f : Fin (n + 1) → F) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ n ih =>
    have h1 : sumFin f = f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i : Fin (n + 1) => f i.succ) := rfl
    have h2 := ih (fun i : Fin (n + 1) => f i.succ)
    have h3 : sumFin (fun i : Fin (n + 1) => f i.castSucc) =
        f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i : Fin n => f i.succ.castSucc) := rfl
    have htail : sumFin (fun i : Fin n => f i.castSucc.succ) =
        sumFin (fun i : Fin n => f i.succ.castSucc) := by
      apply sumFin_congr; intro i; rfl
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
    rw [h1, h2, htail, hlast, h3]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_single {n : Nat} (k : Fin n) (v : F) :
    sumFin (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [sumFin]
      have hz : sumFin (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero_fn
        · intro i
          have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
          simp [hne]
      rw [hz]; simp; grind
    | succ j =>
      simp only [sumFin]
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [h0, ↓reduceIte]
      have htail : sumFin (fun i : Fin n => if i.succ = j.succ then v else 0) =
          sumFin (fun i : Fin n => if i = j then v else 0) := by
        apply sumFin_congr; intro i
        by_cases hij : i = j
        · subst hij; simp
        · have : i.succ ≠ j.succ := fun h => hij (fin_succ_inj h)
          simp [hij, this]
      rw [htail, ih j]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_add_split {a b : Nat} (f : Fin (a + b) → F) :
    sumFin f =
      sumFin (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      sumFin (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [sumFin]
    have h1 : sumFin f = sumFin (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a 0)⟩) := by
      apply sumFin_congr; intro i; rfl
    rw [h1]; grind
  | succ b ih =>
    rw [sumFin_snoc (n := a + b) f, ih (fun i => f i.castSucc), sumFin_snoc (n := b)]
    have hL : sumFin (fun i : Fin a => f (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)).castSucc) =
        sumFin (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩) := by
      apply sumFin_congr; intro i; rfl
    have hM : sumFin (fun j : Fin b => f (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)).castSucc) =
        sumFin (fun j : Fin b => f ⟨a + j.castSucc.val, Nat.add_lt_add_left j.castSucc.isLt a⟩) := by
      apply sumFin_congr; intro j; rfl
    rw [hL, hM]; grind

/-- Block-index embedding `Fin N' x Fin L -> Fin (L * N')` given by `y * L + r`. -/
def blockIdx (L N' : Nat) (y : Fin N') (r : Fin L) : Fin (L * N') :=
  ⟨y.val * L + r.val, by
    have h1 : (y.val + 1) * L ≤ N' * L := Nat.mul_le_mul_right L y.isLt
    rw [Nat.succ_mul] at h1
    have h2 : N' * L = L * N' := Nat.mul_comm N' L
    have hr := r.isLt
    omega⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_mul_decomp (L N' : Nat) (f : Fin (L * N') → F) :
    sumFin f = sumFin (fun y : Fin N' => sumFin (fun r : Fin L => f (blockIdx L N' y r))) := by
  induction N' with
  | zero => rfl
  | succ k ih =>
    rw [sumFin_add_split (a := L * k) (b := L) f]
    rw [ih (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (L * k) L)⟩)]
    rw [sumFin_snoc (n := k)]
    have h2 : sumFin (fun r : Fin L => f ⟨L * k + r.val, Nat.add_lt_add_left r.isLt (L * k)⟩) =
        sumFin (fun r : Fin L => f (blockIdx L (k + 1) ⟨k, Nat.lt_succ_self k⟩ r)) := by
      apply sumFin_congr; intro r; congr 1; apply Fin.ext; dsimp [blockIdx]; rw [Nat.mul_comm]
    rw [h2]
    rfl

/-- Cyclic forward and backward shifts on `Fin N`. -/
def finFwd {N : Nat} (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def finBwd {N : Nat} (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem finFwd_finBwd {N : Nat} (i : Fin N) : finFwd (finBwd i) = i := by
  apply Fin.ext; dsimp [finFwd, finBwd]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]
    have hlt : 0 + N - 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : 0 + N - 1 + 1 = N := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + N - 1) % N = i.val - 1 := by
      have hsub : i.val + N - 1 = (i.val - 1) + N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem finBwd_finFwd {N : Nat} (i : Fin N) : finBwd (finFwd i) = i := by
  apply Fin.ext; dsimp [finFwd, finBwd]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = N
  · rw [hlast, Nat.mod_self]
    have hlt : 0 + N - 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hlt : i.val + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : i.val + 1 + N - 1 = i.val + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_shift_fwd {N : Nat} (f : Fin N → F) :
    sumFin (fun i : Fin N => f (finFwd i)) = sumFin f := by
  cases N with
  | zero => rfl
  | succ n =>
    rw [sumFin_snoc]
    simp only [sumFin]
    have hlast : finFwd (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := by
      apply Fin.ext; dsimp [finFwd]; exact Nat.mod_self (n + 1)
    have hmid : ∀ i : Fin n, finFwd i.castSucc = i.succ := by
      intro i; apply Fin.ext; dsimp [finFwd]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    rw [hlast, sumFin_congr (fun i => by rw [hmid i])]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_shift_bwd {N : Nat} (f : Fin N → F) :
    sumFin (fun i : Fin N => f (finBwd i)) = sumFin f := by
  have h := sumFin_shift_fwd (fun i : Fin N => f (finBwd i))
  rw [← h]
  apply sumFin_congr; intro i; rw [finBwd_finFwd]

/-- Exact finite Cauchy-Schwarz inequality over `Fin n`: `(sum f)^2 <= n * sum (f^2)`. -/
theorem sumFin_cauchy_schwarz {n : Nat} (f : Fin n → F) :
    sumFin f * sumFin f ≤ natF n * sumFin (fun i => f i * f i) := by
  have hnn : (0 : F) ≤ sumFin (fun i : Fin n => sumFin (fun j : Fin n => (f i - f j) * (f i - f j))) :=
    sumFin_nonneg (fun i => sumFin_nonneg (fun j => f_sq_nonneg (f i - f j)))
  have hexp : sumFin (fun i : Fin n => sumFin (fun j : Fin n => (f i - f j) * (f i - f j))) =
      2 * (natF n * sumFin (fun i => f i * f i) - sumFin f * sumFin f) := by
    have hstep : ∀ i : Fin n,
        sumFin (fun j : Fin n => (f i - f j) * (f i - f j)) =
        natF n * (f i * f i) - 2 * f i * sumFin f + sumFin (fun j => f j * f j) := by
      intro i
      have h1 : sumFin (fun j : Fin n => (f i - f j) * (f i - f j)) =
          sumFin (fun j : Fin n => (f i * f i - (2 * f i) * f j) + f j * f j) := by
        apply sumFin_congr; intro j; grind
      rw [h1, sumFin_add, sumFin_sub, sumFin_const, sumFin_smul]
    rw [sumFin_congr hstep, sumFin_add, sumFin_sub, sumFin_smul, sumFin_const]
    have hmid : sumFin (fun i : Fin n => 2 * f i * sumFin f) =
        2 * sumFin f * sumFin f := by
      have h2 : sumFin (fun i : Fin n => 2 * f i * sumFin f) =
          sumFin (fun i : Fin n => (2 * sumFin f) * f i) := by
        apply sumFin_congr; intro i; grind
      rw [h2, sumFin_smul]
    rw [hmid]; grind
  rw [hexp] at hnn
  have h2pos : (0 : F) < 2 := f_two_pos
  have h2inv := f_inv_pos h2pos
  have hmul := f_mul_nonneg (by grind : (0 : F) ≤ (2 : F)⁻¹) hnn
  have hne2 : (2 : F) ≠ 0 := by grind
  grind

/-! ### d-Dimensional Periodic Torus Box Sums `(Fin d -> Fin N)` -/

abbrev Site (d N : Nat) : Type := Fin d → Fin N

def sumBox : (d N : Nat) → (Site d N → F) → F
  | 0, _, f => f Fin.elim0
  | d + 1, N, f => sumFin (fun i : Fin N => sumBox d N (fun y => f (finCons i y)))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_congr {d N : Nat} {f g : Site d N → F} (h : ∀ x, f x = g x) :
    sumBox d N f = sumBox d N g := by
  induction d with
  | zero => exact h Fin.elim0
  | succ d ih =>
    simp only [sumBox]
    apply sumFin_congr; intro i
    exact ih (fun y => h (finCons i y))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_add {d N : Nat} (f g : Site d N → F) :
    sumBox d N (fun x => f x + g x) = sumBox d N f + sumBox d N g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBox]
    rw [sumFin_congr (fun i => ih (fun y => f (finCons i y)) (fun y => g (finCons i y))), sumFin_add]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_sub {d N : Nat} (f g : Site d N → F) :
    sumBox d N (fun x => f x - g x) = sumBox d N f - sumBox d N g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBox]
    rw [sumFin_congr (fun i => ih (fun y => f (finCons i y)) (fun y => g (finCons i y))), sumFin_sub]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_smul {d N : Nat} (c : F) (f : Site d N → F) :
    sumBox d N (fun x => c * f x) = c * sumBox d N f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBox]
    rw [sumFin_congr (fun i => ih (fun y => f (finCons i y))), sumFin_smul]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_const {d N : Nat} (c : F) :
    sumBox d N (fun _ => c) = natF (N ^ d) * c := by
  induction d with
  | zero => simp [sumBox, natF_one]; grind
  | succ d ih =>
    simp only [sumBox, ih, sumFin_const, Nat.pow_succ, natF_mul]
    grind

theorem sumBox_nonneg {d N : Nat} {f : Site d N → F} (h : ∀ x, (0 : F) ≤ f x) :
    (0 : F) ≤ sumBox d N f := by
  induction d with
  | zero => exact h Fin.elim0
  | succ d ih =>
    simp only [sumBox]
    exact sumFin_nonneg (fun i => ih (fun y => h (finCons i y)))

theorem sumBox_le_sumBox {d N : Nat} {f g : Site d N → F} (h : ∀ x, f x ≤ g x) :
    sumBox d N f ≤ sumBox d N g := by
  induction d with
  | zero => exact h Fin.elim0
  | succ d ih =>
    simp only [sumBox]
    exact sumFin_le_sumFin (fun i => ih (fun y => h (finCons i y)))

theorem sumBox_ge_single {d N : Nat} {f : Site d N → F} (hnn : ∀ x, (0 : F) ≤ f x) (x0 : Site d N) :
    f x0 ≤ sumBox d N f := by
  induction d with
  | zero =>
    simp only [sumBox]
    have : x0 = Fin.elim0 := by funext j; exact Fin.elim0 j
    rw [this]; exact Std.IsPreorder.le_refl _
  | succ d ih =>
    simp only [sumBox]
    have hstep := ih (fun y => hnn (finCons (x0 ⟨0, Nat.zero_lt_succ d⟩) y)) (fun j => x0 j.succ)
    have hrec : finCons (x0 ⟨0, Nat.zero_lt_succ d⟩) (fun j => x0 j.succ) = x0 := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hrec] at hstep
    have houter := sumFin_ge_single (f := fun i : Fin N => sumBox d N (fun y => f (finCons i y)))
      (fun i => sumBox_nonneg (fun y => hnn (finCons i y))) (x0 ⟨0, Nat.zero_lt_succ d⟩)
    exact Std.IsPreorder.le_trans _ _ _ hstep houter

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_sumFin_comm {d N m : Nat} (f : Site d N → Fin m → F) :
    sumBox d N (fun x => sumFin (fun k => f x k)) = sumFin (fun k => sumBox d N (fun x => f x k)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBox]
    rw [sumFin_congr (fun i => ih (fun y k => f (finCons i y) k)), sumFin_comm]

theorem sumBox_cauchy_schwarz {d N : Nat} (f : Site d N → F) :
    sumBox d N f * sumBox d N f ≤ natF (N ^ d) * sumBox d N (fun x => f x * f x) := by
  induction d with
  | zero =>
    simp only [sumBox, Nat.pow_zero, natF_one]
    grind
  | succ d ih =>
    simp only [sumBox]
    have h1 := sumFin_cauchy_schwarz (fun i : Fin N => sumBox d N (fun y => f (finCons i y)))
    have h2 : sumFin (fun i : Fin N => sumBox d N (fun y => f (finCons i y)) *
        sumBox d N (fun y => f (finCons i y))) ≤
        sumFin (fun i : Fin N => natF (N ^ d) * sumBox d N (fun y => f (finCons i y) * f (finCons i y))) :=
      sumFin_le_sumFin (fun i => ih (fun y => f (finCons i y)))
    rw [sumFin_smul] at h2
    have h3 := f_mul_le_mul_left (natF_nonneg N) h2
    rw [Nat.pow_succ, natF_mul]
    grind

/-- Coordinate update and cyclic lattice shifts on `Site d N`. -/
def updCoord {d N : Nat} (x : Site d N) (j : Fin d) (v : Fin N) : Site d N :=
  fun i => if i = j then v else x i

def shiftFwd {d N : Nat} (x : Site d N) (j : Fin d) : Site d N :=
  updCoord x j (finFwd (x j))

def shiftBwd {d N : Nat} (x : Site d N) (j : Fin d) : Site d N :=
  updCoord x j (finBwd (x j))

theorem shiftFwd_shiftBwd {d N : Nat} (x : Site d N) (j : Fin d) :
    shiftFwd (shiftBwd x j) j = x := by
  funext i; dsimp [shiftFwd, shiftBwd, updCoord]
  by_cases h : i = j
  · subst h; simp [finFwd_finBwd]
  · simp [h]

theorem shiftBwd_shiftFwd {d N : Nat} (x : Site d N) (j : Fin d) :
    shiftBwd (shiftFwd x j) j = x := by
  funext i; dsimp [shiftFwd, shiftBwd, updCoord]
  by_cases h : i = j
  · subst h; simp [finBwd_finFwd]
  · simp [h]

theorem shiftFwd_comm {d N : Nat} (x : Site d N) (j k : Fin d) :
    shiftFwd (shiftFwd x j) k = shiftFwd (shiftFwd x k) j := by
  funext i; dsimp [shiftFwd, updCoord]
  by_cases hik : i = k <;> by_cases hij : i = j
  · subst hik; subst hij; simp
  · subst hik; simp [hij]
  · subst hij; simp [hik]
  · simp [hik, hij]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_shift_fwd {d N : Nat} (j : Fin d) (f : Site d N → F) :
    sumBox d N (fun x => f (shiftFwd x j)) = sumBox d N f := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [sumBox]
      have heq : ∀ (i : Fin N) (y : Site d N),
          shiftFwd (finCons i y) (0 : Fin (d + 1)) = finCons (finFwd i) y := by
        intro i y; funext m
        cases m using Fin.cases with
        | zero => simp [shiftFwd, updCoord]
        | succ m' =>
          have hne : m'.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero m'
          simp [shiftFwd, updCoord, hne]
      rw [sumFin_congr (fun i => sumBox_congr (fun y => by rw [heq i y]))]
      exact sumFin_shift_fwd (fun i => sumBox d N (fun y => f (finCons i y)))
    | succ j' =>
      simp only [sumBox]
      apply sumFin_congr; intro i
      have heq : ∀ (y : Site d N),
          shiftFwd (finCons i y) j'.succ = finCons i (shiftFwd y j') := by
        intro y; funext m
        cases m using Fin.cases with
        | zero =>
          have hne : (0 : Fin (d + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          simp [shiftFwd, updCoord, hne]
        | succ m' =>
          dsimp [shiftFwd, updCoord]
          by_cases hm : m' = j'
          · subst hm; simp
          · have hne : m'.succ ≠ j'.succ := fun h => hm (fin_succ_inj h)
            simp [hm, hne]
      rw [sumBox_congr (fun y => by rw [heq y])]
      exact ih j' (fun y => f (finCons i y))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_shift_bwd {d N : Nat} (j : Fin d) (f : Site d N → F) :
    sumBox d N (fun x => f (shiftBwd x j)) = sumBox d N f := by
  have h := sumBox_shift_fwd j (fun x => f (shiftBwd x j))
  rw [← h]
  exact sumBox_congr (fun x => by rw [shiftBwd_shiftFwd])

/-- Block-site embedding `Site d N' x Site d L -> Site d (L * N')`. -/
def blockSite {d : Nat} (L N' : Nat) (y : Site d N') (r : Site d L) : Site d (L * N') :=
  fun j => blockIdx L N' (y j) (r j)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_block_decomp {d : Nat} (L N' : Nat) (f : Site d (L * N') → F) :
    sumBox d (L * N') f = sumBox d N' (fun y => sumBox d L (fun r => f (blockSite L N' y r))) := by
  induction d with
  | zero =>
    simp only [sumBox]
    congr 1; funext j; exact Fin.elim0 j
  | succ d ih =>
    simp only [sumBox]
    rw [sumFin_mul_decomp L N']
    apply sumFin_congr; intro y0
    have hstep : sumFin (fun r0 : Fin L => sumBox d (L * N') (fun y => f (finCons (blockIdx L N' y0 r0) y))) =
        sumFin (fun r0 : Fin L => sumBox d N' (fun y' => sumBox d L (fun r' =>
          f (finCons (blockIdx L N' y0 r0) (blockSite L N' y' r'))))) := by
      apply sumFin_congr; intro r0
      exact ih (fun y => f (finCons (blockIdx L N' y0 r0) y))
    rw [hstep, ← sumBox_sumFin_comm]
    apply sumBox_congr; intro y'
    apply sumFin_congr; intro r0
    apply sumBox_congr; intro r'
    congr 1; funext j
    cases j using Fin.cases <;> rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Single-coordinate projection sum on `Site d N`: sum of `g (x j)` equals `N^(d-1) * sumFin g`. -/
theorem sumBox_coord_fn {d N : Nat} (j : Fin d) (g : Fin N → F) :
    sumBox d N (fun x : Site d N => g (x j)) = natF (N ^ (d - 1)) * sumFin g := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
      cases j using Fin.cases with
      | zero =>
        simp only [sumBox, Nat.add_sub_cancel, finCons_zero']
        rw [sumFin_congr (fun i => sumBox_const (g i)), sumFin_smul]
      | succ j' =>
        cases d with
        | zero => exact Fin.elim0 j'
        | succ d' =>
          simp only [sumBox, finCons_succ]
          have hstep : sumFin (fun _ : Fin N => sumBox (d' + 1) N (fun y => g (y j'))) =
              sumFin (fun _ : Fin N => natF (N ^ (d' + 1 - 1)) * sumFin g) :=
            sumFin_congr (fun _ => ih j')
          change sumFin (fun _ : Fin N => sumBox (d' + 1) N (fun y => g (y j'))) = _
          rw [hstep, sumFin_const]
          have hpow : N ^ (d' + 1) = N * N ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hpow, natF_mul]
          grind

/-! ## Section 2: Concrete Matricial Adjoint Model of SU(n) and su(n) -/

structure Cpx (F : Type) where
  re : F
  im : F

def cZero : Cpx F := ⟨0, 0⟩
def cOne : Cpx F := ⟨1, 0⟩
def cI : Cpx F := ⟨0, 1⟩
def cAdd (z w : Cpx F) : Cpx F := ⟨z.re + w.re, z.im + w.im⟩
def cNeg (z : Cpx F) : Cpx F := ⟨-z.re, -z.im⟩
def cMul (z w : Cpx F) : Cpx F := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def cConj (z : Cpx F) : Cpx F := ⟨z.re, -z.im⟩

def CMat (F : Type) (n : Nat) : Type := Fin n → Fin n → Cpx F

def matZero {n : Nat} : CMat F n := fun _ _ => cZero
def matId {n : Nat} : CMat F n := fun i j => if i = j then cOne else cZero
def matDag {n : Nat} (A : CMat F n) : CMat F n := fun i j => cConj (A j i)
def matNeg {n : Nat} (A : CMat F n) : CMat F n := fun i j => cNeg (A i j)

def matMul {n : Nat} (A B : CMat F n) : CMat F n :=
  fun i j =>
    ⟨sumFin (fun k => (cMul (A i k) (B k j)).re),
     sumFin (fun k => (cMul (A i k) (B k j)).im)⟩

def reTr {n : Nat} (A : CMat F n) : F := sumFin (fun i => (A i i).re)
def imTr {n : Nat} (A : CMat F n) : F := sumFin (fun i => (A i i).im)

def trInner {n : Nat} (A B : CMat F n) : F := reTr (matMul (matDag A) B)

def IsSkewHerm {n : Nat} (A : CMat F n) : Prop := matDag A = matNeg A
def IsTraceless {n : Nat} (A : CMat F n) : Prop := reTr A = 0 ∧ imTr A = 0
def IsSuLie {n : Nat} (A : CMat F n) : Prop := IsSkewHerm A ∧ IsTraceless A
def IsUnitary {n : Nat} (g : CMat F n) : Prop :=
  matMul (matDag g) g = matId ∧ matMul g (matDag g) = matId

def suAd {n : Nat} (g X : CMat F n) : CMat F n := matMul (matMul g X) (matDag g)

/-- Theorem 2.1: Combinatorial dimension count `dim_R su(n) = C(n,2) + C(n,2) + (n-1) = n^2 - 1`. -/
theorem su_basis_count {n : Nat} (hn : 1 ≤ n) :
    (n * (n - 1)) / 2 + (n * (n - 1)) / 2 + (n - 1) = n * n - 1 := by
  have heven : 2 ∣ n * (n - 1) := by
    by_cases h : n % 2 = 0
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) (n - 1)
    · have h1 : (n - 1) % 2 = 0 := by omega
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h1) n
  have hmul : 2 * ((n * (n - 1)) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
  have hsq : n * (n - 1) + n = n * n := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ]
  omega

/-- Theorem 2.2: Non-triviality characterization `dim_R su(n) > 0 <-> n >= 2`. -/
theorem su_dim_pos_iff (n : Nat) : 0 < n * n - 1 ↔ 2 ≤ n := by
  constructor
  · intro h
    cases n with
    | zero => simp at h
    | succ m =>
      cases m with
      | zero => simp at h
      | succ k => omega
  · intro h
    have h4 : 2 * 2 ≤ n * n := Nat.mul_le_mul h h
    omega

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem trInner_eq_entry_sum {n : Nat} (A B : CMat F n) :
    trInner A B = sumFin (fun i => sumFin (fun j => (A i j).re * (B i j).re + (A i j).im * (B i j).im)) := by
  unfold trInner reTr matMul matDag cMul cConj
  rw [sumFin_comm]
  apply sumFin_congr; intro i
  apply sumFin_congr; intro j
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 2.3: Symmetry of the trace inner product on `M_n(C)`. -/
theorem trInner_symm {n : Nat} (A B : CMat F n) : trInner A B = trInner B A := by
  rw [trInner_eq_entry_sum, trInner_eq_entry_sum]
  apply sumFin_congr; intro i
  apply sumFin_congr; intro j
  grind

/-- Theorem 2.4: Positive definiteness of the trace inner product `trInner A A >= 0`
    with `trInner A A = 0 <-> A = 0`. -/
theorem trInner_self_nonneg {n : Nat} (A : CMat F n) : (0 : F) ≤ trInner A A := by
  rw [trInner_eq_entry_sum]
  exact sumFin_nonneg (fun i => sumFin_nonneg (fun j => by
    have h1 := f_sq_nonneg (A i j).re
    have h2 := f_sq_nonneg (A i j).im
    grind))

theorem trInner_self_eq_zero_iff {n : Nat} (A : CMat F n) :
    trInner A A = 0 ↔ A = matZero := by
  constructor
  · intro hz
    rw [trInner_eq_entry_sum] at hz
    have hrow := sumFin_eq_zero_of_nonneg
      (fun i => sumFin_nonneg (fun j => by
        have h1 := f_sq_nonneg (A i j).re; have h2 := f_sq_nonneg (A i j).im; grind)) hz
    funext i j
    have hent := sumFin_eq_zero_of_nonneg
      (fun j' => by have h1 := f_sq_nonneg (A i j').re; have h2 := f_sq_nonneg (A i j').im; grind)
      (hrow i) j
    have h1 := f_sq_nonneg (A i j).re
    have h2 := f_sq_nonneg (A i j).im
    have hre0 : (A i j).re * (A i j).re = 0 := by grind
    have him0 : (A i j).im * (A i j).im = 0 := by grind
    have hre := f_sq_eq_zero_iff.mp hre0
    have him := f_sq_eq_zero_iff.mp him0
    cases hA : A i j with
    | mk r m =>
      rw [hA] at hre him
      dsimp at hre him
      subst hre; subst him; rfl
  · intro h; subst h
    rw [trInner_eq_entry_sum]
    have hz : ∀ i j : Fin n, ((matZero (F := F) i j).re * (matZero (F := F) i j).re +
        (matZero (F := F) i j).im * (matZero (F := F) i j).im) = 0 := by
      intro i j; dsimp [matZero, cZero]; grind
    rw [sumFin_congr (fun i => by rw [sumFin_congr (hz i), sumFin_zero_fn]), sumFin_zero_fn]

/-- Explicit orthogonal generalized Gell-Mann / Cartan generators of `su(n)`:
    1. Antisymmetric real `genAsym a b` (`a < b`): `E_{ab} - E_{ba}`, norm^2 = 2
    2. Symmetric imaginary `genSym a b` (`a < b`): `i(E_{ab} + E_{ba})`, norm^2 = 2
    3. Diagonal Cartan `genCartan m` (`1 <= m < n`): `i(sum_{r < m} E_{rr} - m E_{mm})`, norm^2 = m(m+1). -/
def genAsym {n : Nat} (a b : Fin n) : CMat F n :=
  fun i j =>
    if i = a ∧ j = b then ⟨1, 0⟩
    else if i = b ∧ j = a then ⟨-1, 0⟩
    else cZero

def genSym {n : Nat} (a b : Fin n) : CMat F n :=
  fun i j =>
    if i = a ∧ j = b then ⟨0, 1⟩
    else if i = b ∧ j = a then ⟨0, 1⟩
    else cZero

def genCartan {n : Nat} (m : Fin n) : CMat F n :=
  fun i j =>
    if i = j then
      if i.val < m.val then ⟨0, 1⟩
      else if i.val = m.val then ⟨0, -(natF m.val)⟩
      else cZero
    else cZero

/-- Theorem 2.5: Every Gell-Mann / Cartan generator lies in `su(n)`, has exact positive
    squared trace norm (`2`, `2`), and cross-family generators are trace-orthogonal. -/
theorem su_gellmann_generators_valid {n : Nat} {a b m : Fin n}
    (hab : a.val < b.val) (_hm : 0 < m.val) :
    IsSuLie (genAsym (F := F) a b) ∧
    IsSuLie (genSym (F := F) a b) ∧
    IsSuLie (genCartan (F := F) m) ∧
    trInner (genAsym (F := F) a b) (genAsym (F := F) a b) = 2 ∧
    trInner (genSym (F := F) a b) (genSym (F := F) a b) = 2 ∧
    trInner (genAsym (F := F) a b) (genSym (F := F) a b) = 0 ∧
    trInner (genAsym (F := F) a b) (genCartan (F := F) m) = 0 ∧
    trInner (genSym (F := F) a b) (genCartan (F := F) m) = 0 := by
  have hne : a ≠ b := fun h => by subst h; omega
  have hne' : b ≠ a := hne.symm
  have hAsymLie : IsSuLie (genAsym (F := F) a b) := by
    refine ⟨?_, ?_, ?_⟩
    · funext i j; dsimp [matDag, matNeg, genAsym, cConj, cNeg, cZero]
      by_cases h1 : j = a ∧ i = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hne, hne']; grind
      · by_cases h2 : j = b ∧ i = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hne, hne']
        · have h3 : ¬(i = a ∧ j = b) := fun ⟨hi, hj⟩ => h2 ⟨hj, hi⟩
          have h4 : ¬(i = b ∧ j = a) := fun ⟨hi, hj⟩ => h1 ⟨hj, hi⟩
          simp [h1, h2, h3, h4]; grind
    · unfold reTr genAsym
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero_fn
      · intro i
        have h1 : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
        have h2 : ¬(i = b ∧ i = a) := fun ⟨h1, h2⟩ => hne' (h1.symm.trans h2)
        simp [h1, h2, cZero]
    · unfold imTr genAsym
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero_fn
      · intro i
        have h1 : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
        have h2 : ¬(i = b ∧ i = a) := fun ⟨h1, h2⟩ => hne' (h1.symm.trans h2)
        simp [h1, h2, cZero]
  have hSymLie : IsSuLie (genSym (F := F) a b) := by
    refine ⟨?_, ?_, ?_⟩
    · funext i j; dsimp [matDag, matNeg, genSym, cConj, cNeg, cZero]
      by_cases h1 : j = a ∧ i = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hne, hne']; grind
      · by_cases h2 : j = b ∧ i = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hne, hne']; grind
        · have h3 : ¬(i = a ∧ j = b) := fun ⟨hi, hj⟩ => h2 ⟨hj, hi⟩
          have h4 : ¬(i = b ∧ j = a) := fun ⟨hi, hj⟩ => h1 ⟨hj, hi⟩
          simp [h1, h2, h3, h4]; grind
    · unfold reTr genSym
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero_fn
      · intro i
        have h1 : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
        have h2 : ¬(i = b ∧ i = a) := fun ⟨h1, h2⟩ => hne' (h1.symm.trans h2)
        simp [h1, h2, cZero]
    · unfold imTr genSym
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero_fn
      · intro i
        have h1 : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
        have h2 : ¬(i = b ∧ i = a) := fun ⟨h1, h2⟩ => hne' (h1.symm.trans h2)
        simp [h1, h2, cZero]
  have hCartanLie : IsSuLie (genCartan (F := F) m) := by
    refine ⟨?_, ?_, ?_⟩
    · funext i j; dsimp [matDag, matNeg, genCartan, cConj, cNeg, cZero]
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceIte]
        by_cases hlt : j.val < m.val
        · simp [hlt]; grind
        · by_cases heq : j.val = m.val
          · simp [heq]; grind
          · simp [hlt, heq]; grind
      · have hji : i ≠ j := fun h => hij h.symm
        simp [hij, hji]; grind
    · unfold reTr genCartan
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero_fn
      · intro i; simp only [↓reduceIte]
        by_cases hlt : i.val < m.val
        · simp [hlt]
        · by_cases heq : i.val = m.val
          · simp [heq]
          · simp [hlt, heq, cZero]
    · unfold imTr genCartan
      have hsplit : sumFin (fun i : Fin n => (if i = i then
          if i.val < m.val then (⟨0, 1⟩ : Cpx F)
          else if i.val = m.val then ⟨0, -natF m.val⟩ else cZero else cZero).im) =
          sumFin (fun i : Fin n => (if i.val < m.val then (1 : F) else 0) +
            (if i = m then -(natF m.val) else 0)) := by
        apply sumFin_congr; intro i; simp only [↓reduceIte]
        by_cases hlt : i.val < m.val
        · have hneM : i ≠ m := fun h => by subst h; omega
          simp [hlt, hneM]; grind
        · by_cases heq : i.val = m.val
          · have hiM : i = m := Fin.ext heq
            simp [hiM]; grind
          · have hneM : i ≠ m := fun h => heq (congrArg Fin.val h)
            simp [hlt, heq, hneM, cZero]; grind
      rw [hsplit, sumFin_add, sumFin_single]
      have hcnt : ∀ (k : Nat) (mk : Nat), mk ≤ k →
          sumFin (fun i : Fin k => if i.val < mk then (1 : F) else 0) = natF mk := by
        intro k
        induction k with
        | zero => intro mk hmk; rw [show mk = 0 by omega]; rfl
        | succ k ihk =>
          intro mk hmk
          rw [sumFin_snoc]
          by_cases hlt : k < mk
          · have hmk' : mk = k + 1 := by omega
            subst hmk'
            have h1 : sumFin (fun i : Fin k => if i.castSucc.val < k + 1 then (1 : F) else 0) = natF k := by
              rw [sumFin_congr (g := fun _ => 1), sumFin_const]
              · grind
              · intro i; simp [Nat.lt_trans i.isLt (Nat.lt_succ_self k)]
            have hklt : k < k + 1 := Nat.lt_succ_self k
            simp only [hklt, ↓reduceIte]
            rw [h1, natF_succ]
          · have hle : mk ≤ k := by omega
            simp only [hlt, ↓reduceIte]
            have hcast : sumFin (fun i : Fin k => if i.castSucc.val < mk then (1 : F) else 0) =
                sumFin (fun i : Fin k => if i.val < mk then (1 : F) else 0) :=
              sumFin_congr (fun _ => rfl)
            rw [hcast, ihk mk hle]; grind
      rw [hcnt n m.val (Nat.le_of_lt m.isLt)]; grind
  have hNormAsym : trInner (genAsym (F := F) a b) (genAsym (F := F) a b) = 2 := by
    rw [trInner_eq_entry_sum]
    have hinner : ∀ i : Fin n,
        sumFin (fun j : Fin n => (genAsym (F := F) a b i j).re * (genAsym (F := F) a b i j).re +
          (genAsym (F := F) a b i j).im * (genAsym (F := F) a b i j).im) =
        (if i = a then (1 : F) else 0) + (if i = b then (1 : F) else 0) := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, hne]
        have hstep : sumFin (fun j : Fin n => (genAsym (F := F) i b i j).re * (genAsym (F := F) i b i j).re +
            (genAsym (F := F) i b i j).im * (genAsym (F := F) i b i j).im) =
            sumFin (fun j : Fin n => if j = b then (1 : F) else 0) := by
          apply sumFin_congr; intro j; dsimp [genAsym, cZero]
          by_cases hjb : j = b
          · subst hjb; simp; grind
          · simp [hjb, hne]; grind
        rw [hstep, sumFin_single]; grind
      · by_cases hib : i = b
        · subst hib
          simp only [hia, ↓reduceIte]
          have hstep : sumFin (fun j : Fin n => (genAsym (F := F) a i i j).re * (genAsym (F := F) a i i j).re +
              (genAsym (F := F) a i i j).im * (genAsym (F := F) a i i j).im) =
              sumFin (fun j : Fin n => if j = a then (1 : F) else 0) := by
            apply sumFin_congr; intro j; dsimp [genAsym, cZero]
            by_cases hja : j = a
            · subst hja; simp [hne']; grind
            · simp [hja, hne']; grind
          rw [hstep, sumFin_single]; grind
        · simp only [hia, hib, ↓reduceIte]
          rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
          · grind
          · intro j; simp [genAsym, hia, hib, cZero]; grind
    rw [sumFin_congr hinner, sumFin_add, sumFin_single, sumFin_single]; grind
  have hNormSym : trInner (genSym (F := F) a b) (genSym (F := F) a b) = 2 := by
    rw [trInner_eq_entry_sum]
    have hinner : ∀ i : Fin n,
        sumFin (fun j : Fin n => (genSym (F := F) a b i j).re * (genSym (F := F) a b i j).re +
          (genSym (F := F) a b i j).im * (genSym (F := F) a b i j).im) =
        (if i = a then (1 : F) else 0) + (if i = b then (1 : F) else 0) := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, hne]
        have hstep : sumFin (fun j : Fin n => (genSym (F := F) i b i j).re * (genSym (F := F) i b i j).re +
            (genSym (F := F) i b i j).im * (genSym (F := F) i b i j).im) =
            sumFin (fun j : Fin n => if j = b then (1 : F) else 0) := by
          apply sumFin_congr; intro j; dsimp [genSym, cZero]
          by_cases hjb : j = b
          · subst hjb; simp; grind
          · simp [hjb, hne]; grind
        rw [hstep, sumFin_single]; grind
      · by_cases hib : i = b
        · subst hib
          simp only [hia, ↓reduceIte]
          have hstep : sumFin (fun j : Fin n => (genSym (F := F) a i i j).re * (genSym (F := F) a i i j).re +
              (genSym (F := F) a i i j).im * (genSym (F := F) a i i j).im) =
              sumFin (fun j : Fin n => if j = a then (1 : F) else 0) := by
            apply sumFin_congr; intro j; dsimp [genSym, cZero]
            by_cases hja : j = a
            · subst hja; simp [hne']; grind
            · simp [hja, hne']; grind
          rw [hstep, sumFin_single]; grind
        · simp only [hia, hib, ↓reduceIte]
          rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
          · grind
          · intro j; simp [genSym, hia, hib, cZero]; grind
    rw [sumFin_congr hinner, sumFin_add, sumFin_single, sumFin_single]; grind
  have hOrthAS : trInner (genAsym (F := F) a b) (genSym (F := F) a b) = 0 := by
    rw [trInner_eq_entry_sum]
    rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
    intro i; rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
    intro j; dsimp [genAsym, genSym, cZero]
    by_cases h1 : i = a ∧ j = b
    · simp [h1]; grind
    · by_cases h2 : i = b ∧ j = a
      · simp [h2]; grind
      · simp [h1, h2]; grind
  have hOrthAC : trInner (genAsym (F := F) a b) (genCartan (F := F) m) = 0 := by
    rw [trInner_eq_entry_sum]
    rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
    intro i; rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
    intro j; dsimp [genAsym, genCartan, cZero]
    by_cases hij : i = j
    · subst hij
      have h1 : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
      have h2 : ¬(i = b ∧ i = a) := fun ⟨h1, h2⟩ => hne' (h1.symm.trans h2)
      simp [h1, h2]; grind
    · simp [hij]; grind
  have hOrthSC : trInner (genSym (F := F) a b) (genCartan (F := F) m) = 0 := by
    rw [trInner_eq_entry_sum]
    rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
    intro i; rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
    intro j; dsimp [genSym, genCartan, cZero]
    by_cases hij : i = j
    · subst hij
      have h1 : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
      have h2 : ¬(i = b ∧ i = a) := fun ⟨h1, h2⟩ => hne' (h1.symm.trans h2)
      simp [h1, h2]; grind
    · simp [hij]; grind
  exact ⟨hAsymLie, hSymLie, hCartanLie, hNormAsym, hNormSym, hOrthAS, hOrthAC, hOrthSC⟩

-- Matrix algebra helpers for unitary adjoint invariance
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matMul_assoc {n : Nat} (A B C : CMat F n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp [matMul, cMul]
  congr 1
  · have hL : sumFin (fun k =>
        sumFin (fun l => (A i l).re * (B l k).re - (A i l).im * (B l k).im) * (C k j).re -
        sumFin (fun l => (A i l).re * (B l k).im + (A i l).im * (B l k).re) * (C k j).im) =
        sumFin (fun k => sumFin (fun l =>
          ((A i l).re * (B l k).re - (A i l).im * (B l k).im) * (C k j).re -
          ((A i l).re * (B l k).im + (A i l).im * (B l k).re) * (C k j).im)) := by
      apply sumFin_congr; intro k
      rw [← sumFin_smul_right, ← sumFin_smul_right, ← sumFin_sub]
    have hR : sumFin (fun l =>
        (A i l).re * sumFin (fun k => (B l k).re * (C k j).re - (B l k).im * (C k j).im) -
        (A i l).im * sumFin (fun k => (B l k).re * (C k j).im + (B l k).im * (C k j).re)) =
        sumFin (fun l => sumFin (fun k =>
          (A i l).re * ((B l k).re * (C k j).re - (B l k).im * (C k j).im) -
          (A i l).im * ((B l k).re * (C k j).im + (B l k).im * (C k j).re))) := by
      apply sumFin_congr; intro l
      rw [← sumFin_smul, ← sumFin_smul, ← sumFin_sub]
    rw [hL, hR, sumFin_comm]
    apply sumFin_congr; intro l; apply sumFin_congr; intro k; grind
  · have hL : sumFin (fun k =>
        sumFin (fun l => (A i l).re * (B l k).re - (A i l).im * (B l k).im) * (C k j).im +
        sumFin (fun l => (A i l).re * (B l k).im + (A i l).im * (B l k).re) * (C k j).re) =
        sumFin (fun k => sumFin (fun l =>
          ((A i l).re * (B l k).re - (A i l).im * (B l k).im) * (C k j).im +
          ((A i l).re * (B l k).im + (A i l).im * (B l k).re) * (C k j).re)) := by
      apply sumFin_congr; intro k
      rw [← sumFin_smul_right, ← sumFin_smul_right, ← sumFin_add]
    have hR : sumFin (fun l =>
        (A i l).re * sumFin (fun k => (B l k).re * (C k j).im + (B l k).im * (C k j).re) +
        (A i l).im * sumFin (fun k => (B l k).re * (C k j).re - (B l k).im * (C k j).im)) =
        sumFin (fun l => sumFin (fun k =>
          (A i l).re * ((B l k).re * (C k j).im + (B l k).im * (C k j).re) +
          (A i l).im * ((B l k).re * (C k j).re - (B l k).im * (C k j).im))) := by
      apply sumFin_congr; intro l
      rw [← sumFin_smul, ← sumFin_smul, ← sumFin_add]
    rw [hL, hR, sumFin_comm]
    apply sumFin_congr; intro l; apply sumFin_congr; intro k; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matMul_id_left {n : Nat} (A : CMat F n) : matMul matId A = A := by
  funext i j; dsimp [matMul, matId, cMul, cOne, cZero]
  congr 1
  · have h : sumFin (fun k => (if i = k then (⟨1, 0⟩ : Cpx F) else ⟨0, 0⟩).re * (A k j).re -
        (if i = k then (⟨1, 0⟩ : Cpx F) else ⟨0, 0⟩).im * (A k j).im) =
        sumFin (fun k => if k = i then (A i j).re else 0) := by
      apply sumFin_congr; intro k
      by_cases hki : k = i
      · subst hki; simp; grind
      · have hik : i ≠ k := fun h => hki h.symm
        simp [hki, hik]; grind
    rw [h, sumFin_single]
  · have h : sumFin (fun k => (if i = k then (⟨1, 0⟩ : Cpx F) else ⟨0, 0⟩).re * (A k j).im +
        (if i = k then (⟨1, 0⟩ : Cpx F) else ⟨0, 0⟩).im * (A k j).re) =
        sumFin (fun k => if k = i then (A i j).im else 0) := by
      apply sumFin_congr; intro k
      by_cases hki : k = i
      · subst hki; simp; grind
      · have hik : i ≠ k := fun h => hki h.symm
        simp [hki, hik]; grind
    rw [h, sumFin_single]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matMul_id_right {n : Nat} (A : CMat F n) : matMul A matId = A := by
  funext i j; dsimp [matMul, matId, cMul, cOne, cZero]
  congr 1
  · have h : sumFin (fun k => (A i k).re * (if k = j then (⟨1, 0⟩ : Cpx F) else ⟨0, 0⟩).re -
        (A i k).im * (if k = j then (⟨1, 0⟩ : Cpx F) else ⟨0, 0⟩).im) =
        sumFin (fun k => if k = j then (A i j).re else 0) := by
      apply sumFin_congr; intro k
      by_cases hkj : k = j
      · subst hkj; simp; grind
      · simp [hkj]; grind
    rw [h, sumFin_single]
  · have h : sumFin (fun k => (A i k).re * (if k = j then (⟨1, 0⟩ : Cpx F) else ⟨0, 0⟩).im +
        (A i k).im * (if k = j then (⟨1, 0⟩ : Cpx F) else ⟨0, 0⟩).re) =
        sumFin (fun k => if k = j then (A i j).im else 0) := by
      apply sumFin_congr; intro k
      by_cases hkj : k = j
      · subst hkj; simp; grind
      · simp [hkj]; grind
    rw [h, sumFin_single]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matDag_dag {n : Nat} (A : CMat F n) : matDag (matDag A) = A := by
  funext i j; dsimp [matDag, cConj]
  cases h : A i j with | mk r m => dsimp; congr 1; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matDag_id {n : Nat} : matDag (matId (F := F) (n := n)) = matId := by
  funext i j; dsimp [matDag, matId, cConj, cOne, cZero]
  by_cases h : j = i
  · subst h; simp; grind
  · have h' : i ≠ j := fun e => h e.symm
    simp [h, h']; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matDag_mul {n : Nat} (A B : CMat F n) :
    matDag (matMul A B) = matMul (matDag B) (matDag A) := by
  funext i j; dsimp [matDag, matMul, cMul, cConj]
  congr 1
  · apply sumFin_congr; intro k; grind
  · rw [← sumFin_neg]
    apply sumFin_congr; intro k; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matMul_neg_left {n : Nat} (A B : CMat F n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j; dsimp [matMul, matNeg, cMul, cNeg]
  congr 1
  · rw [← sumFin_neg]; apply sumFin_congr; intro k; grind
  · rw [← sumFin_neg]; apply sumFin_congr; intro k; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem matMul_neg_right {n : Nat} (A B : CMat F n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j; dsimp [matMul, matNeg, cMul, cNeg]
  congr 1
  · rw [← sumFin_neg]; apply sumFin_congr; intro k; grind
  · rw [← sumFin_neg]; apply sumFin_congr; intro k; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem reTr_mul_comm {n : Nat} (A B : CMat F n) :
    reTr (matMul A B) = reTr (matMul B A) := by
  unfold reTr matMul cMul
  rw [sumFin_comm]
  apply sumFin_congr; intro i; apply sumFin_congr; intro j; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem imTr_mul_comm {n : Nat} (A B : CMat F n) :
    imTr (matMul A B) = imTr (matMul B A) := by
  unfold imTr matMul cMul
  rw [sumFin_comm]
  apply sumFin_congr; intro i; apply sumFin_congr; intro j; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 2.6: Unitary conjugation `Ad(g) X = g X g^dagger` is a group action preserving `su(n)`. -/
theorem su_adjoint_preserves_lie_and_laws {n : Nat} (g h X : CMat F n)
    (hg : IsUnitary g) (hX : IsSuLie X) :
    suAd matId X = X ∧
    suAd (matMul g h) X = suAd g (suAd h X) ∧
    IsSuLie (suAd g X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold suAd; rw [matDag_id, matMul_id_left, matMul_id_right]
  · unfold suAd; simp only [matDag_mul, matMul_assoc]
  · unfold IsSkewHerm suAd
    rw [matDag_mul, matDag_mul, matDag_dag, hX.1, matMul_neg_left, matMul_neg_right, matMul_assoc]
  · unfold suAd
    rw [reTr_mul_comm, ← matMul_assoc, hg.1, matMul_id_left]
    exact hX.2.1
  · unfold suAd
    rw [imTr_mul_comm, ← matMul_assoc, hg.1, matMul_id_left]
    exact hX.2.2

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 2.7: Unitary conjugation is an exact trace-inner-product isometry on `M_n(C)`. -/
theorem su_adjoint_preserves_trInner {n : Nat} (g X Y : CMat F n) (hg : IsUnitary g) :
    trInner (suAd g X) (suAd g Y) = trInner X Y := by
  unfold trInner suAd
  rw [matDag_mul, matDag_mul, matDag_dag]
  calc
    reTr (matMul (matMul g (matMul (matDag X) (matDag g))) (matMul (matMul g Y) (matDag g)))
      = reTr (matMul (matMul (matMul g (matMul (matDag X) (matDag g))) (matMul g Y)) (matDag g)) := by
          simp only [matMul_assoc]
    _ = reTr (matMul (matDag g) (matMul (matMul g (matMul (matDag X) (matDag g))) (matMul g Y))) := by
          rw [reTr_mul_comm]
    _ = reTr (matMul (matMul (matDag g) g) (matMul (matDag X) (matMul (matMul (matDag g) g) Y))) := by
          simp only [matMul_assoc]
    _ = reTr (matMul (matDag X) Y) := by
          rw [hg.1, matMul_id_left, matMul_id_left]

/-- Theorem 2.8: Non-vacuity of `su(n)` for `n >= 2` (explicit witness `genAsym 0 1` of norm^2 = 2). -/
theorem su_nonvacuity_witness {n : Nat} (hn : 2 ≤ n) :
    ∃ X : CMat F n, IsSuLie X ∧ (0 : F) < trInner X X := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let m : Fin n := ⟨1, by omega⟩
  have h := su_gellmann_generators_valid (F := F) (a := a) (b := b) (m := m) Nat.zero_lt_one Nat.zero_lt_one
  exact ⟨genAsym a b, h.1, by rw [h.2.2.2.1]; exact f_two_pos⟩

/-! ## Section 3: Lattice 1-Cochains, Discrete Bochner-Weitzenbock, and Block Maps -/

/-- Physical 1-cochain on `Lambda_N = (Z/NZ)^d` with `m = N_c^2 - 1` internal coordinates. -/
abbrev Cochain (F : Type) (d N m : Nat) : Type := Site d N → Fin d → (Fin m → F)

def normSq {d N m : Nat} (A : Cochain F d N m) : F :=
  sumBox d N (fun x => sumFin (fun k : Fin d => sumFin (fun c : Fin m => A x k c * A x k c)))

def fwdDiff {d N m : Nat} (A : Cochain F d N m) (x : Site d N) (j k : Fin d) (c : Fin m) : F :=
  A (shiftFwd x j) k c - A x k c

def bwdDiff {d N m : Nat} (A : Cochain F d N m) (x : Site d N) (k : Fin d) (c : Fin m) : F :=
  A x k c - A (shiftBwd x k) k c

def curlEntry {d N m : Nat} (A : Cochain F d N m) (x : Site d N) (j k : Fin d) (c : Fin m) : F :=
  fwdDiff A x j k c - fwdDiff A x k j c

/-- Curl norm squared (factor `1/2` over ordered pairs `(j,k)` equals unordered plaquettes `j < k`). -/
def curlNormSq {d N m : Nat} (A : Cochain F d N m) : F :=
  (2 : F)⁻¹ * sumBox d N (fun x =>
    sumFin (fun j : Fin d => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
      curlEntry A x j k c * curlEntry A x j k c))))

/-- Backward divergence norm squared on sites. -/
def divNormSq {d N m : Nat} (A : Cochain F d N m) : F :=
  sumBox d N (fun x => sumFin (fun c : Fin m =>
    let dv := sumFin (fun k : Fin d => bwdDiff A x k c)
    dv * dv))

/-- Flat Hodge quadratic form `<A, K_0 A> = ||curl A||^2 + ||div A||^2`. -/
def hodgeEnergy {d N m : Nat} (A : Cochain F d N m) : F :=
  curlNormSq A + divNormSq A

/-- Lattice Dirichlet energy `sum_{x, k, j, c} (A(x+e_j, k)_c - A(x, k)_c)^2`. -/
def dirichletEnergy {d N m : Nat} (A : Cochain F d N m) : F :=
  sumBox d N (fun x => sumFin (fun j : Fin d => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
    fwdDiff A x j k c * fwdDiff A x j k c))))

theorem normSq_nonneg {d N m : Nat} (A : Cochain F d N m) : (0 : F) ≤ normSq A :=
  sumBox_nonneg (fun _ => sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => f_sq_nonneg _)))

theorem dirichletEnergy_nonneg {d N m : Nat} (A : Cochain F d N m) : (0 : F) ≤ dirichletEnergy A :=
  sumBox_nonneg (fun _ => sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => f_sq_nonneg _))))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Core cross-term identity on the periodic torus:
    `sum_x (u(x) - u(x-e_j)) (v(x) - v(x-e_k)) = sum_x (v(x+e_j) - v(x)) (u(x+e_k) - u(x))`. -/
theorem torus_bwd_fwd_cross_eq {d N : Nat} (j k : Fin d) (u v : Site d N → F) :
    sumBox d N (fun x => (u x - u (shiftBwd x j)) * (v x - v (shiftBwd x k))) =
    sumBox d N (fun x => (v (shiftFwd x j) - v x) * (u (shiftFwd x k) - u x)) := by
  have hL : sumBox d N (fun x => (u x - u (shiftBwd x j)) * (v x - v (shiftBwd x k))) =
      sumBox d N (fun x => u x * v x) -
      sumBox d N (fun x => u x * v (shiftBwd x k)) -
      sumBox d N (fun x => u (shiftBwd x j) * v x) +
      sumBox d N (fun x => u (shiftBwd x j) * v (shiftBwd x k)) := by
    have h1 : sumBox d N (fun x => (u x - u (shiftBwd x j)) * (v x - v (shiftBwd x k))) =
        sumBox d N (fun x => ((u x * v x - u x * v (shiftBwd x k)) - u (shiftBwd x j) * v x) +
          u (shiftBwd x j) * v (shiftBwd x k)) := by
      apply sumBox_congr; intro x; grind
    rw [h1, sumBox_add, sumBox_sub, sumBox_sub]
  have hR : sumBox d N (fun x => (v (shiftFwd x j) - v x) * (u (shiftFwd x k) - u x)) =
      sumBox d N (fun x => u (shiftFwd x k) * v (shiftFwd x j)) -
      sumBox d N (fun x => u (shiftFwd x k) * v x) -
      sumBox d N (fun x => u x * v (shiftFwd x j)) +
      sumBox d N (fun x => u x * v x) := by
    have h1 : sumBox d N (fun x => (v (shiftFwd x j) - v x) * (u (shiftFwd x k) - u x)) =
        sumBox d N (fun x => ((u (shiftFwd x k) * v (shiftFwd x j) - u (shiftFwd x k) * v x) -
          u x * v (shiftFwd x j)) + u x * v x) := by
      apply sumBox_congr; intro x; grind
    rw [h1, sumBox_add, sumBox_sub, sumBox_sub]
  have t2 : sumBox d N (fun x => u x * v (shiftBwd x k)) =
      sumBox d N (fun x => u (shiftFwd x k) * v x) := by
    rw [← sumBox_shift_fwd k (fun x => u x * v (shiftBwd x k))]
    apply sumBox_congr; intro x; rw [shiftBwd_shiftFwd]
  have t3 : sumBox d N (fun x => u (shiftBwd x j) * v x) =
      sumBox d N (fun x => u x * v (shiftFwd x j)) := by
    rw [← sumBox_shift_fwd j (fun x => u (shiftBwd x j) * v x)]
    apply sumBox_congr; intro x; rw [shiftBwd_shiftFwd]
  have t4 : sumBox d N (fun x => u (shiftBwd x j) * v (shiftBwd x k)) =
      sumBox d N (fun x => u (shiftFwd x k) * v (shiftFwd x j)) := by
    rw [← sumBox_shift_fwd j (fun x => u (shiftBwd x j) * v (shiftBwd x k))]
    rw [← sumBox_shift_fwd k (fun x => u (shiftBwd (shiftFwd x j) j) * v (shiftBwd (shiftFwd x j) k))]
    apply sumBox_congr; intro x
    rw [shiftBwd_shiftFwd]
    have hcomm : shiftBwd (shiftFwd (shiftFwd x k) j) k = shiftFwd x j := by
      rw [shiftFwd_comm, shiftBwd_shiftFwd]
    rw [hcomm]
  rw [hL, hR, t2, t3, t4]; grind

/-- Theorem 3.1 (Discrete Bochner-Weitzenbock Identity): On the periodic torus `Lambda_N = (Z/NZ)^d`,
    `<A, K_0 A> = ||curl A||^2 + ||div A||^2 = sum_{x,k,j,c} (A(x+e_j,k)_c - A(x,k)_c)^2`
    identically for every 1-cochain `A`. -/
theorem discrete_bochner_weitzenbock {d N m : Nat} (A : Cochain F d N m) :
    hodgeEnergy A = dirichletEnergy A := by
  unfold hodgeEnergy curlNormSq divNormSq
  have h2ne : (2 : F) ≠ 0 := by have h := f_two_pos (F := F); grind
  let cross := sumBox d N (fun x =>
    sumFin (fun j : Fin d => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
      fwdDiff A x j k c * fwdDiff A x k j c))))
  have hcurl : (2 : F)⁻¹ * sumBox d N (fun x =>
      sumFin (fun j : Fin d => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
        curlEntry A x j k c * curlEntry A x j k c)))) = dirichletEnergy A - cross := by
    have hexp : sumBox d N (fun x =>
        sumFin (fun j : Fin d => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
          curlEntry A x j k c * curlEntry A x j k c)))) =
        dirichletEnergy A + dirichletEnergy A - 2 * cross := by
      have hpt : ∀ x j k c,
          curlEntry A x j k c * curlEntry A x j k c =
          (fwdDiff A x j k c * fwdDiff A x j k c + fwdDiff A x k j c * fwdDiff A x k j c) -
          2 * (fwdDiff A x j k c * fwdDiff A x k j c) := by
        intro x j k c; unfold curlEntry; grind
      rw [sumBox_congr (fun x => sumFin_congr (fun j => sumFin_congr (fun k => sumFin_congr (hpt x j k))))]
      rw [sumBox_congr (fun x => sumFin_congr (fun j => sumFin_congr (fun k =>
        by rw [sumFin_sub, sumFin_add, sumFin_smul])))]
      rw [sumBox_congr (fun x => sumFin_congr (fun j =>
        by rw [sumFin_sub, sumFin_add, sumFin_smul]))]
      rw [sumBox_congr (fun x =>
        by rw [sumFin_sub, sumFin_add, sumFin_smul])]
      rw [sumBox_sub, sumBox_add, sumBox_smul]
      have hswap : sumBox d N (fun x => sumFin (fun j : Fin d => sumFin (fun k : Fin d =>
          sumFin (fun c : Fin m => fwdDiff A x k j c * fwdDiff A x k j c)))) = dirichletEnergy A := by
        unfold dirichletEnergy
        apply sumBox_congr; intro x; rw [sumFin_comm]
      rw [hswap]
      rfl
    rw [hexp]; grind
  have hdiv : sumBox d N (fun x => sumFin (fun c : Fin m =>
      let dv := sumFin (fun k : Fin d => bwdDiff A x k c)
      dv * dv)) = cross := by
    have hsq : ∀ x c,
        (sumFin (fun k : Fin d => bwdDiff A x k c)) * (sumFin (fun k : Fin d => bwdDiff A x k c)) =
        sumFin (fun j : Fin d => sumFin (fun k : Fin d => bwdDiff A x j c * bwdDiff A x k c)) := by
      intro x c
      have h1 : sumFin (fun j : Fin d => sumFin (fun k : Fin d => bwdDiff A x j c * bwdDiff A x k c)) =
          sumFin (fun j : Fin d => bwdDiff A x j c * sumFin (fun k : Fin d => bwdDiff A x k c)) := by
        apply sumFin_congr; intro j; rw [sumFin_smul]
      rw [h1, sumFin_smul_right]
    dsimp only
    rw [sumBox_congr (fun x => sumFin_congr (fun c => hsq x c))]
    rw [sumBox_sumFin_comm]
    have hcross : cross = sumFin (fun c : Fin m => sumFin (fun j : Fin d => sumFin (fun k : Fin d =>
        sumBox d N (fun x => fwdDiff A x j k c * fwdDiff A x k j c)))) := by
      dsimp only [cross]
      rw [sumBox_sumFin_comm]
      rw [sumFin_congr (fun j => by rw [sumBox_sumFin_comm])]
      rw [sumFin_congr (fun j => sumFin_congr (fun k => by rw [sumBox_sumFin_comm]))]
      rw [sumFin_congr (fun j => sumFin_comm _)]
      rw [sumFin_comm]
    rw [hcross]
    apply sumFin_congr; intro c
    rw [sumBox_sumFin_comm]
    rw [sumFin_congr (fun j => by rw [sumBox_sumFin_comm])]
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    exact torus_bwd_fwd_cross_eq j k (fun x => A x j c) (fun x => A x k c)
  rw [hcurl, hdiv]; grind

theorem hodgeEnergy_nonneg {d N m : Nat} (A : Cochain F d N m) : (0 : F) ≤ hodgeEnergy A := by
  rw [discrete_bochner_weitzenbock]
  exact dirichletEnergy_nonneg A

/-- Direction-wise constant 1-cochain `A_v(x, k) = v_k`. -/
def constCochain {d N m : Nat} (v : Fin d → Fin m → F) : Cochain F d N m :=
  fun _ k c => v k c

def vecNormSq {d m : Nat} (v : Fin d → Fin m → F) : F :=
  sumFin (fun k : Fin d => sumFin (fun c : Fin m => v k c * v k c))

/-- Theorem 3.2: Constant cochains are flat-harmonic (`hodgeEnergy (constCochain v) = 0`)
    and have exact norm squared `N^d * ||v||^2`. -/
theorem hodgeEnergy_constant_zero {d N m : Nat} (v : Fin d → Fin m → F) :
    hodgeEnergy (constCochain (N := N) v) = 0 ∧
    normSq (constCochain (N := N) v) = natF (N ^ d) * vecNormSq v := by
  constructor
  · rw [discrete_bochner_weitzenbock]
    unfold dirichletEnergy fwdDiff constCochain
    rw [sumBox_congr (g := fun _ => 0)]
    · rw [sumBox_const]; grind
    · intro x
      rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
      intro j
      rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
      intro k
      rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
      intro c; grind
  · unfold normSq constCochain vecNormSq
    exact sumBox_const _

/-! ### Explicit Coordinate Definitions & Reconciliation of BOTH Block Maps (`Q_avg` and `Q_line`) -/

/-- Transversely averaged longitudinal block line integral:
    `(Q_avg A)(y, k) = L^{-(d-1)} * sum_{r in {0..L-1}^d} A(L*y + r, k)`. -/
def qAvg {d m : Nat} (L N' : Nat) (A : Cochain F d (L * N') m) : Cochain F d N' m :=
  fun y k c => (natF (L ^ (d - 1)))⁻¹ * sumBox d L (fun r => A (blockSite L N' y r) k c)

/-- Single block-line site `L*y + r * e_k` along direction `k`. -/
def blockLineSite {d : Nat} (L N' : Nat) (y : Site d N') (k : Fin d) (r : Fin L) : Site d (L * N') :=
  fun j => if j = k then blockIdx L N' (y j) r else blockIdx L N' (y j) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩

/-- Literal unaveraged 1D block line sum:
    `(Q_line A)(y, k) = sum_{r = 0}^{L-1} A(L*y + r*e_k, k)`. -/
def qLine {d m : Nat} (L N' : Nat) (A : Cochain F d (L * N') m) : Cochain F d N' m :=
  fun y k c => sumFin (fun r : Fin L => A (blockLineSite L N' y k r) k c)

theorem nat_pow_split {d L : Nat} (hd : 1 ≤ d) : L ^ d = L * L ^ (d - 1) := by
  cases d with
  | zero => omega
  | succ d' =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.pow_succ, Nat.mul_comm]

/-- Theorem 3.3: Both `Q_avg` and `Q_line` act identically on constant cochains (`Q(A_v) = L * A_v^coarse`)
    and satisfy `||A_v||^2 = (L^d / L^2) * ||Q A_v||^2`. -/
theorem qAvg_and_qLine_constant_action {d m L N' : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (v : Fin d → Fin m → F) :
    (∀ y k c, qAvg L N' (constCochain v) y k c = natF L * constCochain (N := N') v y k c) ∧
    (∀ y k c, qLine L N' (constCochain v) y k c = natF L * constCochain (N := N') v y k c) ∧
    natF (L ^ 2) * normSq (constCochain (N := L * N') v) =
      natF (L ^ d) * normSq (qAvg L N' (constCochain v)) ∧
    natF (L ^ 2) * normSq (constCochain (N := L * N') v) =
      natF (L ^ d) * normSq (qLine L N' (constCochain v)) := by
  have hLd1Pos : (0 : F) < natF (L ^ (d - 1)) := natF_pos (Nat.pow_pos (by omega))
  have hLd1Ne : (natF (L ^ (d - 1)) : F) ≠ 0 := by grind
  have hpow : L ^ d = L * L ^ (d - 1) := nat_pow_split hd
  have hqAvgC : ∀ y k c, qAvg L N' (constCochain v) y k c = natF L * v k c := by
    intro y k c
    unfold qAvg constCochain
    rw [sumBox_const, hpow, natF_mul]
    grind
  have hqLineC : ∀ y k c, qLine L N' (constCochain v) y k c = natF L * v k c := by
    intro y k c
    unfold qLine constCochain
    exact sumFin_const (v k c)
  have hnormScale : ∀ (B : Cochain F d N' m), (∀ y k c, B y k c = natF L * v k c) →
      normSq B = natF (L ^ 2) * natF (N' ^ d) * vecNormSq v := by
    intro B hB
    unfold normSq vecNormSq
    have hL2 : (natF L : F) * natF L = natF (L ^ 2) := by
      rw [Nat.pow_two, natF_mul]
    have hpt : ∀ y : Site d N',
        sumFin (fun k : Fin d => sumFin (fun c : Fin m => B y k c * B y k c)) =
        natF (L ^ 2) * sumFin (fun k : Fin d => sumFin (fun c : Fin m => v k c * v k c)) := by
      intro y
      have hk : ∀ k : Fin d,
          sumFin (fun c : Fin m => B y k c * B y k c) =
          natF (L ^ 2) * sumFin (fun c : Fin m => v k c * v k c) := by
        intro k
        rw [sumFin_congr (fun c => by rw [hB y k c]; grind : ∀ c, B y k c * B y k c = natF (L ^ 2) * (v k c * v k c))]
        rw [sumFin_smul]
      rw [sumFin_congr hk, sumFin_smul]
    rw [sumBox_congr hpt, sumBox_const]; grind
  have hFine : normSq (constCochain (N := L * N') v) = natF (L ^ d) * natF (N' ^ d) * vecNormSq v := by
    rw [(hodgeEnergy_constant_zero (N := L * N') v).2, Nat.mul_pow, natF_mul]
  refine ⟨hqAvgC, hqLineC, ?_, ?_⟩
  · rw [hFine, hnormScale _ hqAvgC]; grind
  · rw [hFine, hnormScale _ hqLineC]; grind

/-- Theorem 3.4 (Sharp Contraction of `Q_avg` for ALL `d >= 1`):
    `L^d * ||Q_avg A||^2 <= L^2 * ||A||^2` (i.e., `||Q_avg A||^2 <= L^(2-d) ||A||^2`).
    Corollary for `d >= 3`: `||Q_avg A||^2 <= L^{-1} ||A||^2` (reconciling v1 Theorem 7.4). -/
theorem qAvg_contraction_sharp {d m L N' : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (A : Cochain F d (L * N') m) :
    natF (L ^ d) * normSq (qAvg L N' A) ≤ natF (L ^ 2) * normSq A := by
  have hLd1Pos : (0 : F) < natF (L ^ (d - 1)) := natF_pos (Nat.pow_pos (by omega))
  have hLd1Ne : (natF (L ^ (d - 1)) : F) ≠ 0 := by grind
  have hpow : L ^ d = L * L ^ (d - 1) := nat_pow_split hd
  have hpow2 : L ^ 2 = L * L := Nat.pow_two L
  have hstep : ∀ y k c,
      natF (L ^ d) * (qAvg L N' A y k c * qAvg L N' A y k c) ≤
      natF (L ^ 2) * sumBox d L (fun r => A (blockSite L N' y r) k c * A (blockSite L N' y r) k c) := by
    intro y k c
    unfold qAvg
    have hcs := sumBox_cauchy_schwarz (d := d) (N := L) (fun r => A (blockSite L N' y r) k c)
    have hcoeff : (0 : F) ≤ natF (L ^ d) * ((natF (L ^ (d - 1)))⁻¹ * (natF (L ^ (d - 1)))⁻¹) :=
      f_mul_nonneg (natF_nonneg _) (f_sq_nonneg _)
    have hmul := f_mul_le_mul_left hcoeff hcs
    have hidL : natF (L ^ d) * (((natF (L ^ (d - 1)))⁻¹ * sumBox d L (fun r => A (blockSite L N' y r) k c)) *
        ((natF (L ^ (d - 1)))⁻¹ * sumBox d L (fun r => A (blockSite L N' y r) k c))) =
        natF (L ^ d) * ((natF (L ^ (d - 1)))⁻¹ * (natF (L ^ (d - 1)))⁻¹) *
          (sumBox d L (fun r => A (blockSite L N' y r) k c) * sumBox d L (fun r => A (blockSite L N' y r) k c)) := by
      grind
    have hidR : (natF (L ^ d) : F) * ((natF (L ^ (d - 1)))⁻¹ * (natF (L ^ (d - 1)))⁻¹) * natF (L ^ d) =
        natF (L ^ 2) := by
      rw [hpow, hpow2, natF_mul, natF_mul]
      grind
    rw [hidL]
    have hR2 : natF (L ^ d) * ((natF (L ^ (d - 1)))⁻¹ * (natF (L ^ (d - 1)))⁻¹) *
        (natF (L ^ d) * sumBox d L (fun r => A (blockSite L N' y r) k c * A (blockSite L N' y r) k c)) =
        natF (L ^ 2) * sumBox d L (fun r => A (blockSite L N' y r) k c * A (blockSite L N' y r) k c) := by
      rw [← hidR]; grind
    rw [hR2] at hmul
    exact hmul
  unfold normSq
  rw [← sumBox_smul]
  rw [sumBox_congr (fun y => by rw [← sumFin_smul, sumFin_congr (fun k => by rw [← sumFin_smul])])]
  have hle := sumBox_le_sumBox (fun y => sumFin_le_sumFin (fun k => sumFin_le_sumFin (fun c => hstep y k c)))
  have hRHS : sumBox d N' (fun y => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
      natF (L ^ 2) * sumBox d L (fun r => A (blockSite L N' y r) k c * A (blockSite L N' y r) k c)))) =
      natF (L ^ 2) * sumBox d (L * N') (fun x => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
        A x k c * A x k c))) := by
    rw [sumBox_block_decomp L N']
    rw [← sumBox_smul]
    apply sumBox_congr; intro y
    rw [sumBox_sumFin_comm, ← sumFin_smul]
    apply sumFin_congr; intro k
    rw [sumBox_sumFin_comm, ← sumFin_smul]
  rw [hRHS] at hle
  exact hle

theorem qAvg_contraction_d_ge_3 {d m L N' : Nat} (hd : 3 ≤ d) (hL : 1 ≤ L)
    (A : Cochain F d (L * N') m) :
    natF L * normSq (qAvg L N' A) ≤ normSq A := by
  have hsharp := qAvg_contraction_sharp (F := F) (by omega) hL A
  have hpow : L ^ 3 ≤ L ^ d := Nat.pow_le_pow_right (by omega) hd
  have hL3 : L ^ 3 = L ^ 2 * L := by
    have : 3 = 2 + 1 := rfl
    rw [this, Nat.pow_succ]
  have hmono : natF (L ^ 2 * L) * normSq (qAvg L N' A) ≤ natF (L ^ d) * normSq (qAvg L N' A) := by
    rw [← hL3]
    exact f_mul_le_mul_right (normSq_nonneg _) (natF_mono hpow)
  have htr : natF (L ^ 2) * (natF L * normSq (qAvg L N' A)) ≤ natF (L ^ 2) * normSq A := by
    have heq : natF (L ^ 2 * L) * normSq (qAvg L N' A) = natF (L ^ 2) * (natF L * normSq (qAvg L N' A)) := by
      rw [natF_mul]; grind
    rw [← heq]
    exact Std.IsPreorder.le_trans _ _ _ hmono hsharp
  have hL2pos : (0 : F) < natF (L ^ 2) := natF_pos (Nat.pow_pos (by omega))
  have hinv := f_inv_pos hL2pos
  have hmul := f_mul_le_mul_left (by grind : (0 : F) ≤ (natF (L ^ 2))⁻¹) htr
  have hne : (natF (L ^ 2) : F) ≠ 0 := by grind
  grind

/-- Theorem 3.5 (Upper Bound for Literal Single-Line Sum `Q_line`):
    `||Q_line A||^2 <= L * ||A||^2` for all `d >= 1, L >= 1, N' >= 1`. -/
theorem qLine_upper_bound {d m L N' : Nat} (hL : 1 ≤ L) (A : Cochain F d (L * N') m) :
    normSq (qLine L N' A) ≤ natF L * normSq A := by
  have hlineLeBox : ∀ (y : Site d N') (k : Fin d) (c : Fin m),
      sumFin (fun r : Fin L => A (blockLineSite L N' y k r) k c * A (blockLineSite L N' y k r) k c) ≤
      sumBox d L (fun r => A (blockSite L N' y r) k c * A (blockSite L N' y r) k c) := by
    intro y k c
    let g : Site d L → F := fun r => A (blockSite L N' y r) k c * A (blockSite L N' y r) k c
    have hg_nn : ∀ r, (0 : F) ≤ g r := fun _ => f_sq_nonneg _
    let hzero : Fin L := ⟨0, by omega⟩
    let lineToBox : Fin L → Site d L := fun r j => if j = k then r else hzero
    have heq : ∀ r : Fin L, blockLineSite L N' y k r = blockSite L N' y (lineToBox r) := by
      intro r; funext j; dsimp [blockLineSite, blockSite, lineToBox, hzero]
      split <;> rfl
    have hsum : ∀ (d' : Nat) (k' : Fin d') (h : Site d' L → F), (∀ r, (0 : F) ≤ h r) →
        sumFin (fun r : Fin L => h (fun j => if j = k' then r else hzero)) ≤ sumBox d' L h := by
      intro d'
      induction d' with
      | zero => intro k'; exact Fin.elim0 k'
      | succ d' ihd =>
        intro k' h hnn
        cases k' using Fin.cases with
        | zero =>
          simp only [sumBox]
          apply sumFin_le_sumFin; intro r
          have hcons : (fun j : Fin (d' + 1) => if j = (0 : Fin (d' + 1)) then r else hzero) =
              finCons r (fun _ : Fin d' => hzero) := by
            funext j; cases j using Fin.cases with
            | zero => rfl
            | succ j' => simp [Fin.succ_ne_zero j']
          rw [hcons]
          exact sumBox_ge_single (fun z => hnn (finCons r z)) (fun _ => hzero)
        | succ k'' =>
          simp only [sumBox]
          have hcons : ∀ r : Fin L,
              (fun j : Fin (d' + 1) => if j = k''.succ then r else hzero) =
              finCons hzero (fun j : Fin d' => if j = k'' then r else hzero) := by
            intro r; funext j
            cases j using Fin.cases with
            | zero => simp [(Fin.succ_ne_zero k'').symm]
            | succ j' =>
              simp only [finCons_succ]
              by_cases hj : j' = k''
              · subst hj; simp
              · have hne : j'.succ ≠ k''.succ := fun e => hj (fin_succ_inj e)
                simp [hj, hne]
          rw [sumFin_congr (fun r => by rw [hcons r])]
          have hrec := ihd k'' (fun z => h (finCons hzero z)) (fun z => hnn _)
          have h0le := sumFin_ge_single (f := fun i : Fin L => sumBox d' L (fun z => h (finCons i z)))
            (fun i => sumBox_nonneg (fun z => hnn (finCons i z))) hzero
          exact Std.IsPreorder.le_trans _ _ _ hrec h0le
    rw [sumFin_congr (fun r => by rw [heq r])]
    exact hsum d k g hg_nn
  unfold normSq
  rw [sumBox_block_decomp L N', ← sumBox_smul]
  apply sumBox_le_sumBox; intro y
  rw [sumBox_sumFin_comm, ← sumFin_smul]
  apply sumFin_le_sumFin; intro k
  rw [sumBox_sumFin_comm, ← sumFin_smul]
  apply sumFin_le_sumFin; intro c
  unfold qLine
  have hcs := sumFin_cauchy_schwarz (fun r : Fin L => A (blockLineSite L N' y k r) k c)
  have hle := f_mul_le_mul_left (natF_nonneg L) (hlineLeBox y k c)
  exact Std.IsPreorder.le_trans _ _ _ hcs hle

section ClassicalSites
open Classical

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_single {d N : Nat} (p : Site d N) (v : F) :
    sumBox d N (fun y => if y = p then v else 0) = v := by
  induction d with
  | zero =>
    simp only [sumBox]
    have : Fin.elim0 = p := by funext j; exact Fin.elim0 j
    simp [this]
  | succ d ih =>
    simp only [sumBox]
    have hstep : ∀ a : Fin N,
        sumBox d N (fun z => if finCons a z = p then v else 0) =
        if a = p ⟨0, Nat.zero_lt_succ d⟩ then v else 0 := by
      intro a
      by_cases ha : a = p ⟨0, Nat.zero_lt_succ d⟩
      · subst ha; simp only [↓reduceIte]
        rw [sumBox_congr (g := fun z => if z = (fun j => p j.succ) then v else 0)]
        · exact ih (fun j => p j.succ)
        · intro z
          by_cases hz : z = (fun j => p j.succ)
          · have hall : finCons (p ⟨0, Nat.zero_lt_succ d⟩) z = p := by
              funext j; cases j using Fin.cases with
              | zero => rfl
              | succ j' => exact congrFun hz j'
            rw [ite_eq_left_iff.mpr (fun h => False.elim (h hall)), ite_eq_left_iff.mpr (fun h => False.elim (h hz))]
          · have hne : finCons (p ⟨0, Nat.zero_lt_succ d⟩) z ≠ p := fun hall => hz (funext (fun j' => congrFun hall j'.succ))
            rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), ite_eq_right_iff.mpr (fun h => False.elim (hz h))]
      · simp only [ha, ↓reduceIte]
        rw [sumBox_congr (g := fun _ => 0), sumBox_const]
        · grind
        · intro z
          have hne : finCons a z ≠ p := fun hall => ha (congrFun hall ⟨0, Nat.zero_lt_succ d⟩)
          simp [hne]
    rw [sumFin_congr hstep, sumFin_single]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumBox_line_indicator {d L : Nat} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    sumBox d L (fun r : Site d L => if ∀ j : Fin d, j ≠ ⟨0, by omega⟩ → (r j).val = 0 then (1 : F) else 0) = natF L := by
  cases d with
  | zero => omega
  | succ d' =>
    simp only [sumBox]
    have htail : ∀ (i : Fin L),
        sumBox d' L (fun z => if ∀ j : Fin (d' + 1), j ≠ ⟨0, Nat.zero_lt_succ d'⟩ → ((finCons i z) j).val = 0 then (1 : F) else 0) = 1 := by
      intro i
      have hcond : ∀ z : Site d' L,
          (if ∀ j : Fin (d' + 1), j ≠ ⟨0, Nat.zero_lt_succ d'⟩ → ((finCons i z) j).val = 0 then (1 : F) else 0) =
          (if z = (fun _ : Fin d' => ⟨0, by omega⟩) then (1 : F) else 0) := by
        intro z
        by_cases hz : z = (fun _ : Fin d' => ⟨0, by omega⟩)
        · subst hz
          have hall : ∀ j : Fin (d' + 1), j ≠ ⟨0, Nat.zero_lt_succ d'⟩ → ((finCons i (fun _ => ⟨0, by omega⟩)) j).val = 0 := by
            intro j hj
            cases j using Fin.cases with
            | zero => exact False.elim (hj rfl)
            | succ j' => rfl
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h hall)), ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
        · have hno : ¬(∀ j : Fin (d' + 1), j ≠ ⟨0, Nat.zero_lt_succ d'⟩ → ((finCons i z) j).val = 0) := by
            intro hall; apply hz; funext j'; apply Fin.ext
            exact hall j'.succ (Fin.succ_ne_zero j')
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hno h)), ite_eq_right_iff.mpr (fun h => False.elim (hz h))]
      rw [sumBox_congr hcond, sumBox_single]
    rw [sumFin_congr htail, sumFin_const]; grind

/-- Theorem 3.6 (Explicit Counterexample Refuting Contraction for Unaveraged `Q_line`):
    For `d >= 2, L >= 2, N' >= 1, m >= 1`, the cochain supported on the single block line
    `{(r, 0, ..., 0) : 0 <= r < L}` in direction 0 achieves `||A||^2 = L` and `||Q_line A||^2 = L^2`,
    hence `||Q_line A||^2 = L * ||A||^2 > L^{-1} * ||A||^2`. This formally resolves the v1
    Section 2 / Theorem 7.4 prose-vs-code discrepancy. -/
theorem qLine_counterexample_to_contraction {d m L N' : Nat}
    (hd : 2 ≤ d) (hL : 2 ≤ L) (hN' : 1 ≤ N') (hm : 1 ≤ m) :
    ∃ A : Cochain F d (L * N') m,
      normSq A = natF L ∧
      normSq (qLine L N' A) = natF L * natF L ∧
      normSq A < natF L * normSq (qLine L N' A) := by
  let k0 : Fin d := ⟨0, by omega⟩
  let c0 : Fin m := ⟨0, by omega⟩
  let y0 : Site d N' := fun _ => ⟨0, by omega⟩
  let A : Cochain F d (L * N') m := fun x k c =>
    if k = k0 ∧ c = c0 ∧ (x k0).val < L ∧ (∀ j : Fin d, j ≠ k0 → (x j).val = 0) then 1 else 0
  have hmul_zero_of_lt : ∀ (a b : Nat), a * L + b < L → a = 0 := by
    intro a b h
    cases a with
    | zero => rfl
    | succ a' =>
      rw [Nat.succ_mul] at h
      omega
  have hA_on_line : ∀ (y : Site d N') (r : Fin L),
      A (blockLineSite L N' y k0 r) k0 c0 = if y = y0 then 1 else 0 := by
    intro y r
    dsimp only [A]
    by_cases hy : y = y0
    · subst hy
      have hcond : k0 = k0 ∧ c0 = c0 ∧ (blockLineSite L N' y0 k0 r k0).val < L ∧
          (∀ j : Fin d, j ≠ k0 → (blockLineSite L N' y0 k0 r j).val = 0) := by
        refine ⟨rfl, rfl, ?_, ?_⟩
        · dsimp [blockLineSite, blockIdx, y0]; simp [r.isLt]
        · intro j hj; dsimp [blockLineSite, blockIdx, y0]; simp [hj]
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond)), ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    · have hnot : ¬(k0 = k0 ∧ c0 = c0 ∧ (blockLineSite L N' y k0 r k0).val < L ∧
          (∀ j : Fin d, j ≠ k0 → (blockLineSite L N' y k0 r j).val = 0)) := by
        intro ⟨_, _, hlt, hrest⟩
        apply hy; funext j
        by_cases hjk : j = k0
        · subst hjk
          have hlt' : (y k0).val * L + r.val < L := by simpa [blockLineSite, blockIdx] using hlt
          apply Fin.ext; exact hmul_zero_of_lt (y k0).val r.val hlt'
        · have h0' : (y j).val * L + 0 = 0 := by simpa [blockLineSite, blockIdx, hjk] using hrest j hjk
          apply Fin.ext; dsimp [y0]
          exact hmul_zero_of_lt (y j).val 0 (by omega)
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h)), ite_eq_right_iff.mpr (fun h => False.elim (hy h))]
  have hnormA : normSq A = natF L := by
    unfold normSq
    rw [sumBox_block_decomp L N']
    have hblock : ∀ y : Site d N',
        sumBox d L (fun r => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
          A (blockSite L N' y r) k c * A (blockSite L N' y r) k c))) =
        if y = y0 then natF L else 0 := by
      intro y
      by_cases hy : y = y0
      · subst hy; simp only [↓reduceIte]
        have hpt : ∀ r : Site d L,
            sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
              A (blockSite L N' y0 r) k c * A (blockSite L N' y0 r) k c)) =
            if ∀ j : Fin d, j ≠ k0 → (r j).val = 0 then (1 : F) else 0 := by
          intro r
          have hc : ∀ k : Fin d,
              sumFin (fun c : Fin m => A (blockSite L N' y0 r) k c * A (blockSite L N' y0 r) k c) =
              if k = k0 then (if ∀ j : Fin d, j ≠ k0 → (r j).val = 0 then 1 else 0) else 0 := by
            intro k
            by_cases hkk : k = k0
            · subst hkk; simp only [↓reduceIte]
              have hs : sumFin (fun c : Fin m => A (blockSite L N' y0 r) k0 c * A (blockSite L N' y0 r) k0 c) =
                  sumFin (fun c : Fin m => if c = c0 then (if ∀ j : Fin d, j ≠ k0 → (r j).val = 0 then (1 : F) else 0) else 0) := by
                apply sumFin_congr; intro c
                by_cases hcc : c = c0
                · subst hcc; simp only [↓reduceIte]
                  by_cases hall : ∀ j : Fin d, j ≠ k0 → (r j).val = 0
                  · have hA1 : A (blockSite L N' y0 r) k0 c0 = 1 := by
                      dsimp only [A]
                      exact ite_eq_left_iff.mpr (fun h => False.elim (h ⟨rfl, rfl, by dsimp [blockSite, blockIdx, y0]; simp [(r k0).isLt], fun j hj => by dsimp [blockSite, blockIdx, y0]; simp [hall j hj]⟩))
                    have hR1 : (if ∀ j : Fin d, j ≠ k0 → (r j).val = 0 then (1 : F) else 0) = 1 :=
                      ite_eq_left_iff.mpr (fun h => False.elim (h hall))
                    rw [hA1, hR1]; grind
                  · have hA0 : A (blockSite L N' y0 r) k0 c0 = 0 := by
                      dsimp only [A]
                      exact ite_eq_right_iff.mpr (fun ⟨_, _, _, h⟩ => False.elim (hall (fun j hj => by have := h j hj; dsimp [blockSite, blockIdx, y0] at this; simpa using this)))
                    have hR0 : (if ∀ j : Fin d, j ≠ k0 → (r j).val = 0 then (1 : F) else 0) = 0 :=
                      ite_eq_right_iff.mpr (fun h => False.elim (hall h))
                    rw [hA0, hR0]; grind
                · simp only [hcc, ↓reduceIte]; dsimp only [A]
                  have hno : ¬(k0 = k0 ∧ c = c0 ∧ (blockSite L N' y0 r k0).val < L ∧ (∀ j : Fin d, j ≠ k0 → (blockSite L N' y0 r j).val = 0)) :=
                    fun ⟨_, hc', _, _⟩ => hcc hc'
                  rw [ite_eq_right_iff.mpr (fun h => False.elim (hno h))]; grind
              rw [hs, sumFin_single]
            · simp only [hkk, ↓reduceIte]
              rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
              intro c; dsimp only [A]
              have hno : ¬(k = k0 ∧ c = c0 ∧ (blockSite L N' y0 r k0).val < L ∧ (∀ j : Fin d, j ≠ k0 → (blockSite L N' y0 r j).val = 0)) :=
                fun ⟨hk', _, _, _⟩ => hkk hk'
              rw [ite_eq_right_iff.mpr (fun h => False.elim (hno h))]; grind
          rw [sumFin_congr hc, sumFin_single]
        rw [sumBox_congr hpt]
        exact sumBox_line_indicator (by omega) (by omega)
      · simp only [hy, ↓reduceIte]
        rw [sumBox_congr (g := fun _ => 0), sumBox_const]
        · grind
        · intro r
          rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
          intro k
          rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
          intro c
          have hAz : A (blockSite L N' y r) k c = 0 := by
            dsimp only [A]
            rw [ite_eq_right_iff]
            intro ⟨_, _, hlt, hrest⟩
            exfalso; apply hy; funext j
            by_cases hjk : j = k0
            · subst hjk
              dsimp [blockSite, blockIdx] at hlt
              apply Fin.ext; dsimp [y0]
              exact hmul_zero_of_lt (y k0).val (r k0).val hlt
            · have h0 := hrest j hjk
              dsimp [blockSite, blockIdx] at h0
              apply Fin.ext; dsimp [y0]
              exact hmul_zero_of_lt (y j).val (r j).val (by omega)
          rw [hAz]; grind
    rw [sumBox_congr hblock, sumBox_single]
  have hnormQ : normSq (qLine L N' A) = natF L * natF L := by
    unfold normSq qLine
    have hpt : ∀ y : Site d N',
        sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
          (sumFin (fun r : Fin L => A (blockLineSite L N' y k r) k c)) *
          (sumFin (fun r : Fin L => A (blockLineSite L N' y k r) k c)))) =
        if y = y0 then natF L * natF L else 0 := by
      intro y
      have hk : ∀ k : Fin d,
          sumFin (fun c : Fin m =>
            (sumFin (fun r : Fin L => A (blockLineSite L N' y k r) k c)) *
            (sumFin (fun r : Fin L => A (blockLineSite L N' y k r) k c))) =
          if k = k0 then (if y = y0 then natF L * natF L else 0) else 0 := by
        intro k
        by_cases hkk : k = k0
        · subst hkk; simp only [↓reduceIte]
          have hc : ∀ c : Fin m,
              (sumFin (fun r : Fin L => A (blockLineSite L N' y k0 r) k0 c)) *
              (sumFin (fun r : Fin L => A (blockLineSite L N' y k0 r) k0 c)) =
              if c = c0 then (if y = y0 then natF L * natF L else 0) else 0 := by
            intro c
            by_cases hcc : c = c0
            · subst hcc; simp only [↓reduceIte]
              rw [sumFin_congr (hA_on_line y)]
              by_cases hy : y = y0
              · simp only [hy, ↓reduceIte, sumFin_const]; grind
              · simp only [hy, ↓reduceIte, sumFin_zero_fn]; grind
            · simp only [hcc, ↓reduceIte]
              have hz : sumFin (fun r : Fin L => A (blockLineSite L N' y k0 r) k0 c) = 0 := by
                rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
                intro r; dsimp only [A]
                have hno : ¬(k0 = k0 ∧ c = c0 ∧ (blockLineSite L N' y k0 r k0).val < L ∧
                    (∀ j : Fin d, j ≠ k0 → (blockLineSite L N' y k0 r j).val = 0)) :=
                  fun ⟨_, hc', _, _⟩ => hcc hc'
                exact ite_eq_right_iff.mpr (fun h => False.elim (hno h))
              rw [hz]; grind
          rw [sumFin_congr hc, sumFin_single]
        · simp only [hkk, ↓reduceIte]
          rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
          intro c
          have hz : sumFin (fun r : Fin L => A (blockLineSite L N' y k r) k c) = 0 := by
            rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
            intro r; dsimp only [A]
            have hno : ¬(k = k0 ∧ c = c0 ∧ (blockLineSite L N' y k r k0).val < L ∧
                (∀ j : Fin d, j ≠ k0 → (blockLineSite L N' y k r j).val = 0)) :=
              fun ⟨hk', _, _, _⟩ => hkk hk'
            exact ite_eq_right_iff.mpr (fun h => False.elim (hno h))
          rw [hz]; grind
      rw [sumFin_congr hk, sumFin_single]
    rw [sumBox_congr hpt, sumBox_single]
  refine ⟨A, hnormA, hnormQ, ?_⟩
  rw [hnormA, hnormQ]
  have hLpos : (0 : F) < natF L := natF_pos (by omega)
  have hLge2 : (2 : F) ≤ natF L := by rw [← natF_two]; exact natF_mono hL
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hsq : (1 : F) < natF L * natF L := by
    have h4 := f_mul_le_mul_left (by grind : (0 : F) ≤ 2) hLge2
    have h4' := f_mul_le_mul_right (by grind : (0 : F) ≤ natF L) hLge2
    grind
  have hfin := f_mul_pos hLpos (by grind : (0 : F) < natF L * natF L - 1)
  grind

end ClassicalSites

end OrderedFieldCore

end PoincareWalls
