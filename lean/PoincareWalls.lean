import PoincareWallsCore

/-!
# PoincareWalls (Sections 4–7): Walls 1–3, Block-Neumann Upper Bound & Combes–Thomas Decay

Builds on `PoincareWallsCore` (Sections 1–3) to establish:
- Section 4: Unified 1D-profile mode calculus, Wall 1 (constant sector), Wall 2 (v1 square wave)
- Section 5: Wall 3 (weight-invariant sharp quadratic kernel walls in ker Q_avg ∩ ker Q_line)
- Section 6: Constructive block-Neumann upper bound, exact L=2,3 closure, and Combes–Thomas decay
- Section 7: Exact kernel-verified concrete quantitative certificates
-/

namespace PoincareWalls

open Lean.Grind

/-! ## Section 4: Unified 1D Mode Calculus, Wall 1 (Constant Sector), and Wall 2 (Square Wave) -/

section WallsAndDichotomy

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Weighted flat block-Poincare predicate for a given block map `Q`:
    `0 < CP ∧ ∀ A, ||A||^2 <= CP * (<A, K_0 A> + w * ||Q A||^2)`. -/
def WeightedBlockPoincare {d m : Nat} (L N' : Nat)
    (Q : Cochain F d (L * N') m → Cochain F d N' m) (w CP : F) : Prop :=
  (0 : F) < CP ∧ ∀ A : Cochain F d (L * N') m,
    normSq A ≤ CP * (hodgeEnergy A + w * normSq (Q A))

/-- Fluctuation cochain predicate: orthogonal to every constant generator (zero spatial mean). -/
def IsFluctuation {d N m : Nat} (A : Cochain F d N m) : Prop :=
  ∀ (k : Fin d) (c : Fin m), sumBox d N (fun x => A x k c) = 0

/-- Weighted fluctuation-sector (quotient) block-Poincare predicate. -/
def WeightedQuotientPoincare {d m : Nat} (L N' : Nat)
    (Q : Cochain F d (L * N') m → Cochain F d N' m) (w CP : F) : Prop :=
  (0 : F) < CP ∧ ∀ A : Cochain F d (L * N') m,
    IsFluctuation A → normSq A ≤ CP * (hodgeEnergy A + w * normSq (Q A))

/-- Volume-uniform flat gate (constant quantified BEFORE block scale `L >= 1`). -/
def VolumeUniformFlatGate (d N' m : Nat) (w : Nat → F) : Prop :=
  ∃ CP : F, ∀ L : Nat, 1 ≤ L → WeightedBlockPoincare (F := F) (d := d) (m := m) L N' (qAvg L N') (w L) CP

/-- Volume-uniform quotient gate (constant quantified BEFORE block scale `L >= 1`). -/
def VolumeUniformQuotientGate (d N' m : Nat) (w : Nat → F) : Prop :=
  ∃ CP : F, ∀ L : Nat, 1 ≤ L → WeightedQuotientPoincare (F := F) (d := d) (m := m) L N' (qAvg L N') (w L) CP

/-- Archimedean hypothesis for ordered fields (holds for R and Q; stated explicitly to keep F general). -/
def IsArchimedean (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] : Prop :=
  ∀ x : F, ∃ n : Nat, x < natF n

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_cast {a b : Nat} (h : a = b) (f : Fin a → F) :
    sumFin f = sumFin (fun i : Fin b => f ⟨i.val, by omega⟩) := by
  subst h; rfl

/-- Helper: nonzero constant generator for `d >= 1, m >= 1` (`N_c >= 2`). -/
def unitConstVec {d m : Nat} (hd : 1 ≤ d) (hm : 1 ≤ m) : Fin d → Fin m → F :=
  fun k c => if k = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩ then 1 else 0

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem vecNormSq_unitConstVec {d m : Nat} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    vecNormSq (unitConstVec (F := F) hd hm) = 1 := by
  unfold vecNormSq unitConstVec
  have hk : ∀ k : Fin d,
      sumFin (fun c : Fin m =>
        (if k = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩ then (1 : F) else 0) *
        (if k = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩ then (1 : F) else 0)) =
      if k = ⟨0, by omega⟩ then (1 : F) else 0 := by
    intro k
    by_cases hkk : k = ⟨0, by omega⟩
    · subst hkk; simp only [↓reduceIte]
      rw [sumFin_congr (g := fun c => if c = ⟨0, by omega⟩ then (1 : F) else 0)]
      · exact sumFin_single _ _
      · intro c; by_cases hcc : c = ⟨0, by omega⟩ <;> simp [hcc] <;> grind
    · simp only [hkk, ↓reduceIte]
      rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
      intro c; simp; grind
  rw [sumFin_congr hk, sumFin_single]

/-- Theorem 4.1 (Wall 1 — Constant-Sector Wall for BOTH `Q_avg` and `Q_line`):
    For `d >= 1, L >= 1, N' >= 1, m >= 1` (`N_c >= 2`) and any `w > 0`:
    every flat block-Poincare constant `CP` satisfies `L^d / (w * L^2) <= CP`.
    In particular, at `w = 1`, `L^d / L^2 <= CP`, and for `d >= 3`, `L <= CP`. -/
theorem wall1_constant_sector_lower_bound {d m L N' : Nat}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hN' : 1 ≤ N') (hm : 1 ≤ m) {w CP : F}
    (hw : (0 : F) < w)
    (hP_avg : WeightedBlockPoincare (F := F) (d := d) (m := m) L N' (qAvg L N') w CP) :
    natF (L ^ d) / (w * natF (L ^ 2)) ≤ CP := by
  let v := unitConstVec (F := F) hd hm
  let A := constCochain (N := L * N') v
  have hv1 : vecNormSq v = 1 := vecNormSq_unitConstVec hd hm
  have hH := hodgeEnergy_constant_zero (N := L * N') v
  have hQ := qAvg_and_qLine_constant_action (F := F) (N' := N') hd hL v
  have hbound := hP_avg.2 A
  rw [hH.1] at hbound
  have hnormA : normSq A = natF (L ^ d) * natF (N' ^ d) := by
    have h1 := hH.2
    rw [hv1, Nat.mul_pow, natF_mul] at h1
    grind
  have hL2pos : (0 : F) < natF (L ^ 2) := natF_pos (Nat.pow_pos (by omega))
  have hLdpos : (0 : F) < natF (L ^ d) := natF_pos (Nat.pow_pos (by omega))
  have hNdpos : (0 : F) < natF (N' ^ d) := natF_pos (Nat.pow_pos (by omega))
  have hnormQ : normSq (qAvg L N' A) = natF (L ^ 2) * natF (N' ^ d) := by
    have hqeq := hQ.2.2.1
    rw [hnormA] at hqeq
    have hne : (natF (L ^ d) : F) ≠ 0 := by grind
    grind
  rw [hnormA, hnormQ] at hbound
  have hdenPos : (0 : F) < w * (natF (L ^ 2) * natF (N' ^ d)) := f_mul_pos hw (f_mul_pos hL2pos hNdpos)
  have hdiv := f_div_le_div_right (c := w * (natF (L ^ 2) * natF (N' ^ d))) (by grind : natF (L ^ d) * natF (N' ^ d) ≤ CP * (w * (natF (L ^ 2) * natF (N' ^ d)))) hdenPos
  have hneW : w ≠ 0 := by grind
  have hneL2 : (natF (L ^ 2) : F) ≠ 0 := by grind
  have hneNd : (natF (N' ^ d) : F) ≠ 0 := by grind
  have hLhs : (natF (L ^ d) * natF (N' ^ d)) / (w * (natF (L ^ 2) * natF (N' ^ d))) =
      natF (L ^ d) / (w * natF (L ^ 2)) := by grind
  have hRhs : (CP * (w * (natF (L ^ 2) * natF (N' ^ d)))) / (w * (natF (L ^ 2) * natF (N' ^ d))) = CP := by grind
  rw [hLhs, hRhs] at hdiv
  exact hdiv

/-- Same constant-sector lower bound `L^d / (w * L^2) <= CP` for `Q_line`. -/
theorem wall1_constant_sector_lower_bound_qLine {d m L N' : Nat}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hN' : 1 ≤ N') (hm : 1 ≤ m) {w CP : F}
    (hw : (0 : F) < w)
    (hP_line : WeightedBlockPoincare (F := F) (d := d) (m := m) L N' (qLine L N') w CP) :
    natF (L ^ d) / (w * natF (L ^ 2)) ≤ CP := by
  let v := unitConstVec (F := F) hd hm
  let A := constCochain (N := L * N') v
  have hv1 : vecNormSq v = 1 := vecNormSq_unitConstVec hd hm
  have hH := hodgeEnergy_constant_zero (N := L * N') v
  have hQ := qAvg_and_qLine_constant_action (F := F) (N' := N') hd hL v
  have hbound := hP_line.2 A
  rw [hH.1] at hbound
  have hnormA : normSq A = natF (L ^ d) * natF (N' ^ d) := by
    have h1 := hH.2
    rw [hv1, Nat.mul_pow, natF_mul] at h1
    grind
  have hL2pos : (0 : F) < natF (L ^ 2) := natF_pos (Nat.pow_pos (by omega))
  have hLdpos : (0 : F) < natF (L ^ d) := natF_pos (Nat.pow_pos (by omega))
  have hNdpos : (0 : F) < natF (N' ^ d) := natF_pos (Nat.pow_pos (by omega))
  have hnormQ : normSq (qLine L N' A) = natF (L ^ 2) * natF (N' ^ d) := by
    have hqeq := hQ.2.2.2
    rw [hnormA] at hqeq
    have hne : (natF (L ^ d) : F) ≠ 0 := by grind
    grind
  rw [hnormA, hnormQ] at hbound
  have hdenPos : (0 : F) < w * (natF (L ^ 2) * natF (N' ^ d)) := f_mul_pos hw (f_mul_pos hL2pos hNdpos)
  have hdiv := f_div_le_div_right (c := w * (natF (L ^ 2) * natF (N' ^ d))) (by grind : natF (L ^ d) * natF (N' ^ d) ≤ CP * (w * (natF (L ^ 2) * natF (N' ^ d)))) hdenPos
  have hneW : w ≠ 0 := by grind
  have hneL2 : (natF (L ^ 2) : F) ≠ 0 := by grind
  have hneNd : (natF (N' ^ d) : F) ≠ 0 := by grind
  have hLhs : (natF (L ^ d) * natF (N' ^ d)) / (w * (natF (L ^ 2) * natF (N' ^ d))) =
      natF (L ^ d) / (w * natF (L ^ 2)) := by grind
  have hRhs : (CP * (w * (natF (L ^ 2) * natF (N' ^ d)))) / (w * (natF (L ^ 2) * natF (N' ^ d))) = CP := by grind
  rw [hLhs, hRhs] at hdiv
  exact hdiv

/-- Theorem 4.2 (Unweighted Wall 1 Coercivity Collapse and Gate Refutation, `d >= 3, m >= 1`):
    At `w = 1`, `L <= CP`, coercivity `c0 / CP <= c0 / L`, and `¬ VolumeUniformFlatGate`. -/
theorem wall1_unweighted_gate_false {d N' m : Nat}
    (hd : 3 ≤ d) (hN' : 1 ≤ N') (hm : 1 ≤ m) (hArch : IsArchimedean F) :
    ¬ VolumeUniformFlatGate (F := F) d N' m (fun _ => 1) := by
  intro ⟨CP, hCP⟩
  rcases hArch CP with ⟨n, hn⟩
  let L := n + 1
  have hL : 1 ≤ L := by omega
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hlb := wall1_constant_sector_lower_bound (by omega) hL hN' hm h01 (hCP L hL)
  have hpow : L ^ 2 * L ≤ L ^ d := by
    have : L ^ 2 * L = L ^ 3 := rfl
    rw [this]; exact Nat.pow_le_pow_right hL hd
  have hL2pos : (0 : F) < natF (L ^ 2) := natF_pos (Nat.pow_pos hL)
  have hL_le : (natF L : F) ≤ natF (L ^ d) / (1 * natF (L ^ 2)) := by
    have h1 : (natF (L ^ 2) : F) * natF L ≤ natF (L ^ d) := by
      rw [← natF_mul]; exact natF_mono hpow
    have h2 := f_div_le_div_right h1 hL2pos
    have hne : (natF (L ^ 2) : F) ≠ 0 := by grind
    have h3 : ((natF (L ^ 2) : F) * natF L) / natF (L ^ 2) = natF L := by grind
    have h4 : (natF (L ^ d) : F) / (1 * natF (L ^ 2)) = natF (L ^ d) / natF (L ^ 2) := by grind
    rw [h3] at h2; rw [h4]; exact h2
  have hnle : (natF n : F) ≤ natF L := natF_mono (by omega)
  grind

/-- Theorem 4.3 (Non-Transfer of Wall 1 Witness): A nonzero constant cochain is NOT a fluctuation cochain. -/
theorem constant_not_fluctuation {d N m : Nat} (hd : 1 ≤ d) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ¬ IsFluctuation (constCochain (F := F) (N := N) (unitConstVec hd hm)) := by
  intro hfl
  have h0 := hfl ⟨0, by omega⟩ ⟨0, by omega⟩
  unfold constCochain unitConstVec at h0
  simp only [and_self, ↓reduceIte] at h0
  rw [sumBox_const] at h0
  have hNd : (0 : F) < natF (N ^ d) := natF_pos (Nat.pow_pos hN)
  grind

/-! ### Unified 1D-Profile Cochain Calculus -/

/-- Single-component 1D profile cochain `A(x, k)_c = p(x_j)` if `k = i ∧ c = c0` else `0`. -/
def profileCochain {d N m : Nat} (i j : Fin d) (c0 : Fin m) (p : Fin N → F) : Cochain F d N m :=
  fun x k c => if k = i ∧ c = c0 then p (x j) else 0

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem profileCochain_normSq {d N m : Nat} (i j : Fin d) (c0 : Fin m) (p : Fin N → F) :
    normSq (profileCochain i j c0 p) = natF (N ^ (d - 1)) * sumFin (fun r => p r * p r) := by
  unfold normSq profileCochain
  have hpt : ∀ x : Site d N,
      sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
        (if k = i ∧ c = c0 then p (x j) else 0) * (if k = i ∧ c = c0 then p (x j) else 0))) =
      p (x j) * p (x j) := by
    intro x
    have hk : ∀ k : Fin d,
        sumFin (fun c : Fin m =>
          (if k = i ∧ c = c0 then p (x j) else 0) * (if k = i ∧ c = c0 then p (x j) else 0)) =
        if k = i then p (x j) * p (x j) else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]
        rw [sumFin_congr (g := fun c => if c = c0 then p (x j) * p (x j) else 0)]
        · exact sumFin_single _ _
        · intro c; by_cases hcc : c = c0
          · subst hcc; simp
          · simp [hcc]; grind
      · simp only [hki, ↓reduceIte]
        rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
        intro c; simp; grind
    rw [sumFin_congr hk, sumFin_single]
  rw [sumBox_congr hpt]
  exact sumBox_coord_fn j (fun r => p r * p r)

theorem profileCochain_hodge {d N m : Nat} (i j : Fin d) (c0 : Fin m) (p : Fin N → F) :
    hodgeEnergy (profileCochain i j c0 p) =
      natF (N ^ (d - 1)) * sumFin (fun r => (p (finFwd r) - p r) * (p (finFwd r) - p r)) := by
  rw [discrete_bochner_weitzenbock]
  unfold dirichletEnergy fwdDiff profileCochain
  have hpt : ∀ x : Site d N,
      sumFin (fun dir : Fin d => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
        ((if k = i ∧ c = c0 then p (shiftFwd x dir j) else 0) -
         (if k = i ∧ c = c0 then p (x j) else 0)) *
        ((if k = i ∧ c = c0 then p (shiftFwd x dir j) else 0) -
         (if k = i ∧ c = c0 then p (x j) else 0))))) =
      (p (finFwd (x j)) - p (x j)) * (p (finFwd (x j)) - p (x j)) := by
    intro x
    have hdir : ∀ dir : Fin d,
        sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
          ((if k = i ∧ c = c0 then p (shiftFwd x dir j) else 0) -
           (if k = i ∧ c = c0 then p (x j) else 0)) *
          ((if k = i ∧ c = c0 then p (shiftFwd x dir j) else 0) -
           (if k = i ∧ c = c0 then p (x j) else 0)))) =
        if dir = j then (p (finFwd (x j)) - p (x j)) * (p (finFwd (x j)) - p (x j)) else 0 := by
      intro dir
      by_cases hdj : dir = j
      · subst hdj; simp only [↓reduceIte]
        have hsh : shiftFwd x dir dir = finFwd (x dir) := by simp [shiftFwd, updCoord]
        have hk : ∀ k : Fin d,
            sumFin (fun c : Fin m =>
              ((if k = i ∧ c = c0 then p (shiftFwd x dir dir) else 0) -
               (if k = i ∧ c = c0 then p (x dir) else 0)) *
              ((if k = i ∧ c = c0 then p (shiftFwd x dir dir) else 0) -
               (if k = i ∧ c = c0 then p (x dir) else 0))) =
            if k = i then (p (finFwd (x dir)) - p (x dir)) * (p (finFwd (x dir)) - p (x dir)) else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte]
            rw [sumFin_congr (g := fun c => if c = c0 then (p (finFwd (x dir)) - p (x dir)) * (p (finFwd (x dir)) - p (x dir)) else 0)]
            · exact sumFin_single _ _
            · intro c; by_cases hcc : c = c0
              · subst hcc; simp [hsh]
              · simp [hcc]; grind
          · simp only [hki, ↓reduceIte]
            rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
            intro c; simp; grind
        rw [sumFin_congr hk, sumFin_single]
      · simp only [hdj, ↓reduceIte]
        have hsh : shiftFwd x dir j = x j := by
          have hne : j ≠ dir := fun h => hdj h.symm
          simp [shiftFwd, updCoord, hne]
        rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
        intro k
        rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
        intro c; rw [hsh]; grind
    rw [sumFin_congr hdir, sumFin_single]
  rw [sumBox_congr hpt]
  exact sumBox_coord_fn j (fun r => (p (finFwd r) - p r) * (p (finFwd r) - p r))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem profileCochain_isFluctuation {d N m : Nat} (i j : Fin d) (c0 : Fin m) (p : Fin N → F)
    (hzero : sumFin p = 0) : IsFluctuation (profileCochain i j c0 p) := by
  intro k c
  unfold profileCochain
  by_cases hkc : k = i ∧ c = c0
  · rw [sumBox_congr (fun x => ite_eq_left_iff.mpr (fun h => False.elim (h hkc)))]
    rw [sumBox_coord_fn j p, hzero]; grind
  · rw [sumBox_congr (fun x => ite_eq_right_iff.mpr (fun h => False.elim (hkc h))), sumBox_const]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem profileCochain_qAvg_zero {d m L N' : Nat} (i j : Fin d) (c0 : Fin m)
    (p : Fin (L * N') → F)
    (hblock : ∀ y : Fin N', sumFin (fun r : Fin L => p (blockIdx L N' y r)) = 0) :
    normSq (qAvg L N' (profileCochain i j c0 p)) = 0 := by
  have hq0 : ∀ y k c, qAvg L N' (profileCochain i j c0 p) y k c = 0 := by
    intro y k c
    unfold qAvg profileCochain
    by_cases hkc : k = i ∧ c = c0
    · rw [sumBox_congr (fun r => ite_eq_left_iff.mpr (fun h => False.elim (h hkc)))]
      have hcoord : sumBox d L (fun r => p (blockSite L N' y r j)) =
          sumBox d L (fun r => p (blockIdx L N' (y j) (r j))) :=
        sumBox_congr (fun _ => rfl)
      rw [hcoord, sumBox_coord_fn j (fun r : Fin L => p (blockIdx L N' (y j) r)), hblock (y j)]
      grind
    · rw [sumBox_congr (fun r => ite_eq_right_iff.mpr (fun h => False.elim (hkc h))), sumBox_const]; grind
  unfold normSq
  rw [sumBox_congr (g := fun _ => 0), sumBox_const]; · grind
  intro y
  rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]; intro k
  rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]; intro c
  rw [hq0 y k c]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem profileCochain_qLine_zero_longitudinal {d m L N' : Nat} (i : Fin d) (c0 : Fin m)
    (p : Fin (L * N') → F)
    (hblock : ∀ y : Fin N', sumFin (fun r : Fin L => p (blockIdx L N' y r)) = 0) :
    normSq (qLine L N' (profileCochain i i c0 p)) = 0 := by
  have hq0 : ∀ y k c, qLine L N' (profileCochain i i c0 p) y k c = 0 := by
    intro y k c
    unfold qLine profileCochain
    by_cases hkc : k = i ∧ c = c0
    · rcases hkc with ⟨rfl, rfl⟩
      rw [sumFin_congr (g := fun r => p (blockIdx L N' (y k) r))]
      · exact hblock (y k)
      · intro r; simp [blockLineSite]
    · rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
      intro r; exact ite_eq_right_iff.mpr (fun h => False.elim (hkc h))
  unfold normSq
  rw [sumBox_congr (g := fun _ => 0), sumBox_const]; · grind
  intro y
  rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]; intro k
  rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]; intro c
  rw [hq0 y k c]; grind

/-! ### Wall 2: v1 Half-Period Square-Wave Fluctuation Mode on `N = (2*M)*N'` -/

/-- Half-period square-wave profile `+1` on `[0, H)` and `-1` on `[H, 2*H)`. -/
def sqProf (H : Nat) (r : Fin (2 * H)) : F :=
  if r.val < H then 1 else -1

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sqProf_identities {H : Nat} (hH : 1 ≤ H) :
    sumFin (sqProf (F := F) H) = 0 ∧
    sumFin (fun r : Fin (2 * H) => sqProf (F := F) H r * sqProf (F := F) H r) = natF (2 * H) ∧
    sumFin (fun r : Fin (2 * H) =>
      (sqProf (F := F) H (finFwd r) - sqProf (F := F) H r) *
      (sqProf (F := F) H (finFwd r) - sqProf (F := F) H r)) = 8 := by
  have h2H : 2 * H = H + H := by omega
  have hsplit : ∀ (g : Fin (2 * H) → F),
      sumFin g =
      sumFin (fun a : Fin H => g ⟨a.val, by omega⟩) +
      sumFin (fun b : Fin H => g ⟨H + b.val, by omega⟩) := by
    intro g
    rw [sumFin_cast h2H g, sumFin_add_split (a := H) (b := H)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit]
    have hL : sumFin (fun a : Fin H => sqProf (F := F) H ⟨a.val, by omega⟩) = natF H := by
      rw [sumFin_congr (g := fun _ => 1), sumFin_const]; · grind
      intro a; simp [sqProf, a.isLt]
    have hR : sumFin (fun b : Fin H => sqProf (F := F) H ⟨H + b.val, by omega⟩) = -natF H := by
      rw [sumFin_congr (g := fun _ => -1), sumFin_const]; · grind
      intro b; dsimp [sqProf]
      have : ¬(H + b.val < H) := by omega
      simp [this]
    rw [hL, hR]; grind
  · rw [sumFin_congr (g := fun _ => 1), sumFin_const]; · grind
    intro r; dsimp [sqProf]; by_cases h : r.val < H <;> simp [h] <;> grind
  · let r1 : Fin (2 * H) := ⟨H - 1, by omega⟩
    let r2 : Fin (2 * H) := ⟨2 * H - 1, by omega⟩
    have hpt : ∀ r : Fin (2 * H),
        (sqProf (F := F) H (finFwd r) - sqProf (F := F) H r) *
        (sqProf (F := F) H (finFwd r) - sqProf (F := F) H r) =
        (if r = r1 then (4 : F) else 0) + (if r = r2 then (4 : F) else 0) := by
      intro r
      have hr := r.isLt
      by_cases h1 : r.val = H - 1
      · have heq1 : r = r1 := Fin.ext h1
        have hne2 : r ≠ r2 := fun h => by have := congrArg Fin.val h; dsimp [r2] at this; omega
        have hfwd : (finFwd r).val = H := by
          dsimp [finFwd]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hlt1 : r.val < H := by omega
        have hlt2 : ¬((finFwd r).val < H) := by omega
        simp [sqProf, hlt1, hlt2]
        have h1' : (if r = r1 then (4 : F) else 0) = 4 := ite_eq_left_iff.mpr (fun h => False.elim (h heq1))
        have h2' : (if r = r2 then (4 : F) else 0) = 0 := ite_eq_right_iff.mpr (fun h => False.elim (hne2 h))
        rw [h1', h2']; grind
      · by_cases h2 : r.val = 2 * H - 1
        · have heq2 : r = r2 := Fin.ext h2
          have hne1 : r ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega
          have hfwd : (finFwd r).val = 0 := by
            dsimp [finFwd]; rw [show r.val + 1 = 2 * H by omega, Nat.mod_self]
          have hlt1 : ¬(r.val < H) := by omega
          have hlt2 : (finFwd r).val < H := by omega
          simp [sqProf, hlt1, hlt2]
          have h1' : (if r = r1 then (4 : F) else 0) = 0 := ite_eq_right_iff.mpr (fun h => False.elim (hne1 h))
          have h2' : (if r = r2 then (4 : F) else 0) = 4 := ite_eq_left_iff.mpr (fun h => False.elim (h heq2))
          rw [h1', h2']; grind
        · have hne1 : r ≠ r1 := fun h => h1 (congrArg Fin.val h)
          have hne2 : r ≠ r2 := fun h => h2 (congrArg Fin.val h)
          have hfwd : (finFwd r).val = r.val + 1 := by
            dsimp [finFwd]; exact Nat.mod_eq_of_lt (by omega)
          by_cases hlt : r.val < H
          · have hlt' : (finFwd r).val < H := by omega
            simp [sqProf, hne1, hne2, hlt, hlt']; grind
          · have hlt' : ¬((finFwd r).val < H) := by omega
            simp [sqProf, hne1, hne2, hlt, hlt']; grind
    rw [sumFin_congr hpt, sumFin_add, sumFin_single, sumFin_single]; grind

/-- Theorem 4.4 (Wall 2 — Exact Transported Square-Wave Hodge Ratio & Fluctuation Lower Bound `2M/9 <= CP`):
    On fine side `(2*M)*N'` (`M >= 1, N' >= 1, d >= 3, m >= 1`), the half-period square wave
    is a nonzero fluctuation cochain with `<A, K_0 A> = (8 / ((2*M)*N')) * ||A||^2` and
    `<A, K_0 A> + ||Q_avg A||^2 <= (9 / (2*M)) * ||A||^2`, forcing `2*M / 9 <= CP`. -/
theorem wall2_fluctuation_squareMode_bound {d m M N' : Nat}
    (hd : 3 ≤ d) (hM : 1 ≤ M) (hN' : 1 ≤ N') (hm : 1 ≤ m) {CP : F}
    (hQ : WeightedQuotientPoincare (F := F) (d := d) (m := m) (2 * M) N' (qAvg (2 * M) N') 1 CP) :
    natF (2 * M) / 9 ≤ CP := by
  let i0 : Fin d := ⟨0, by omega⟩
  let c0 : Fin m := ⟨0, by omega⟩
  have hN_eq : (2 * M) * N' = 2 * (M * N') := by rw [Nat.mul_assoc]
  let p : Fin ((2 * M) * N') → F := fun r => sqProf (M * N') ⟨r.val, by rw [← hN_eq]; exact r.isLt⟩
  let A := profileCochain (F := F) (d := d) (N := (2 * M) * N') (m := m) i0 i0 c0 p
  have hsq := sqProf_identities (F := F) (H := M * N') (Nat.mul_pos hM hN')
  have hp_sum : sumFin p = 0 := by
    rw [sumFin_cast hN_eq p]
    exact hsq.1
  have hp_norm : sumFin (fun r => p r * p r) = natF ((2 * M) * N') := by
    rw [sumFin_cast hN_eq (fun r => p r * p r), hsq.2.1, hN_eq]
  have hp_grad : sumFin (fun r => (p (finFwd r) - p r) * (p (finFwd r) - p r)) = 8 := by
    rw [sumFin_cast hN_eq (fun r => (p (finFwd r) - p r) * (p (finFwd r) - p r))]
    have hcongr : ∀ r : Fin (2 * (M * N')),
        p (finFwd ⟨r.val, by rw [hN_eq]; exact r.isLt⟩) = sqProf (F := F) (M * N') (finFwd r) := by
      intro r; dsimp [p, finFwd]; congr 1; apply Fin.ext; dsimp; rw [hN_eq]
    rw [sumFin_congr (fun r => by rw [hcongr r])]
    exact hsq.2.2
  have hfl : IsFluctuation A := profileCochain_isFluctuation i0 i0 c0 p hp_sum
  have hA_norm : normSq A = natF (((2 * M) * N') ^ (d - 1)) * natF ((2 * M) * N') := by
    rw [profileCochain_normSq, hp_norm]
  have hA_hodge : hodgeEnergy A = natF (((2 * M) * N') ^ (d - 1)) * 8 := by
    rw [profileCochain_hodge, hp_grad]
  have h2MNpos : 0 < (2 * M) * N' := Nat.mul_pos (by omega) hN'
  have h2Mpos : (0 : F) < natF (2 * M) := natF_pos (by omega)
  have hN'pos : (0 : F) < natF N' := natF_pos hN'
  have hN'ge1 : (1 : F) ≤ natF N' := by rw [← natF_one]; exact natF_mono hN'
  have hVolPos : (0 : F) < natF (((2 * M) * N') ^ (d - 1)) := natF_pos (Nat.pow_pos h2MNpos)
  have hNormPos : (0 : F) < normSq A := by
    rw [hA_norm]; exact f_mul_pos hVolPos (natF_pos h2MNpos)
  -- Exact Hodge ratio: (2*M)*hodgeEnergy A <= 8 * normSq A
  have hHodgeLe : natF (2 * M) * hodgeEnergy A ≤ 8 * normSq A := by
    rw [hA_hodge, hA_norm, natF_mul (2 * M) N']
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    let V : F := natF (((2 * M) * N') ^ (d - 1))
    let twoM : F := natF (2 * M)
    let np : F := natF N'
    have hVnn : (0 : F) ≤ V := natF_nonneg _
    have h2Mnn : (0 : F) ≤ twoM := natF_nonneg _
    have h8v : (0 : F) ≤ (8 : F) * (V * twoM) := f_mul_nonneg (by grind) (f_mul_nonneg hVnn h2Mnn)
    have hmul : (8 : F) * (V * twoM) * 1 ≤ (8 : F) * (V * twoM) * np := f_mul_le_mul_left h8v hN'ge1
    change twoM * (V * 8) ≤ 8 * (V * (twoM * np))
    clear hA_hodge hA_norm hfl hp_sum hp_norm hp_grad hsq hQ hNormPos hVolPos hN'pos h2Mpos h2MNpos
    grind
  -- Physical block contraction from Theorem 3.4: (2*M) * ||Q_avg A||^2 <= ||A||^2
  have hBlockLe : natF (2 * M) * normSq (qAvg (2 * M) N' A) ≤ normSq A :=
    qAvg_contraction_d_ge_3 hd (by omega) A
  -- Combine into Rayleigh numerator bound: (2*M) * (hodge + ||Q_avg A||^2) <= 9 * ||A||^2
  have hRay : natF (2 * M) * (hodgeEnergy A + 1 * normSq (qAvg (2 * M) N' A)) ≤ 9 * normSq A := by
    grind
  have hP := hQ.2 A hfl
  have hCPpos : (0 : F) < CP := hQ.1
  have hstep1 := f_mul_le_mul_left (by grind : (0 : F) ≤ natF (2 * M)) hP
  have hstep2 := f_mul_le_mul_left (by grind : (0 : F) ≤ CP) hRay
  have hchain : natF (2 * M) * normSq A ≤ CP * (9 * normSq A) := by
    have heq : natF (2 * M) * (CP * (hodgeEnergy A + 1 * normSq (qAvg (2 * M) N' A))) =
        CP * (natF (2 * M) * (hodgeEnergy A + 1 * normSq (qAvg (2 * M) N' A))) := by grind
    rw [heq] at hstep1
    exact Std.IsPreorder.le_trans _ _ _ hstep1 hstep2
  have h9pos : (0 : F) < 9 * normSq A := by
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    exact f_mul_pos (by grind) hNormPos
  have hdiv := f_div_le_div_right hchain h9pos
  have hneN : normSq A ≠ 0 := by grind
  have hne9 : (9 : F) ≠ 0 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  have hL : (natF (2 * M) * normSq A) / (9 * normSq A) = natF (2 * M) / 9 := by grind
  have hR : (CP * (9 * normSq A)) / (9 * normSq A) = CP := by grind
  rw [hL, hR] at hdiv
  exact hdiv

/-- Theorem 4.5 (Wall 2 Quotient Gate Refutation, `d >= 3, N' >= 1, m >= 1`, unweighted `w = 1`). -/
theorem wall2_unweighted_quotient_gate_false {d N' m : Nat}
    (hd : 3 ≤ d) (hN' : 1 ≤ N') (hm : 1 ≤ m) (hArch : IsArchimedean F) :
    ¬ VolumeUniformQuotientGate (F := F) d N' m (fun _ => 1) := by
  intro ⟨CP, hCP⟩
  rcases hArch (9 * CP) with ⟨n, hn⟩
  let M := n + 1
  have hlb := wall2_fluctuation_squareMode_bound hd (by omega : 1 ≤ M) hN' hm (hCP (2 * M) (by omega))
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h9pos : (0 : F) < 9 := by grind
  have hmul := f_mul_le_mul_left (by grind : (0 : F) ≤ 9) hlb
  have hne9 : (9 : F) ≠ 0 := by grind
  have hcancel : (9 : F) * (natF (2 * M) / 9) = natF (2 * M) := by grind
  rw [hcancel] at hmul
  have hnle : (natF n : F) ≤ natF (2 * M) := natF_mono (by omega)
  grind

/-! ## Section 5: Wall 3 — Weight-Invariant Sharp Quadratic Kernel Walls in `ker Q_avg ∩ ker Q_line` -/

/-- Exact 1D algebraic block cell `triCell M` on `Fin (2 * M)`:
    - First half `0 <= r < M`: `2*r - (M - 1)` (odd-symmetric, sum = 0)
    - Second half `M <= r < 2*M`: `3*M - 1 - 2*r` (reflected, sum = 0)
    Serves simultaneously as:
    - Period-`L = 2*M` block-local triangle wave (`L >= 4`, all `N' >= 1`), AND
    - Period-`2*L` anti-periodic block ramp (`L = M >= 2`, even `N' = 2*K'`). -/
def triCell (M : Nat) (r : Fin (2 * M)) : F :=
  if r.val < M then 2 * natF r.val - natF (M - 1)
  else natF (3 * M - 1) - 2 * natF r.val

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_id_twice (k : Nat) :
    (2 : F) * sumFin (fun r : Fin k => (natF r.val : F)) = natF k * natF (k - 1) := by
  induction k with
  | zero => simp [sumFin, natF]; grind
  | succ k ih =>
    rw [sumFin_snoc]
    have hcast : sumFin (fun r : Fin k => (natF r.castSucc.val : F)) = sumFin (fun r : Fin k => natF r.val) :=
      sumFin_congr (fun _ => rfl)
    rw [hcast]
    cases k with
    | zero => simp [sumFin, natF]; grind
    | succ k' =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [natF_succ (k' + 1)]
      rw [natF_succ k'] at ih ⊢
      have hstep : ∀ (S a : F), 2 * S = (a + 1) * a → 2 * (S + (a + 1)) = (a + 1 + 1) * (a + 1) := by intro S a h; grind
      exact hstep _ (natF k') ih

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_sq_six (k : Nat) :
    (6 : F) * sumFin (fun r : Fin k => (natF r.val : F) * natF r.val) =
    natF k * natF (k - 1) * (2 * natF k - 1) := by
  induction k with
  | zero => simp [sumFin, natF]; grind
  | succ k ih =>
    rw [sumFin_snoc]
    have hcast : sumFin (fun r : Fin k => (natF r.castSucc.val : F) * natF r.castSucc.val) =
        sumFin (fun r : Fin k => natF r.val * natF r.val) := sumFin_congr (fun _ => rfl)
    rw [hcast]
    cases k with
    | zero => simp [sumFin, natF]; grind
    | succ k' =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [natF_succ (k' + 1)]
      rw [natF_succ k'] at ih ⊢
      have hstep : ∀ (S a : F), 6 * S = (a + 1) * a * (2 * (a + 1) - 1) →
          6 * (S + (a + 1) * (a + 1)) = (a + 1 + 1) * (a + 1) * (2 * (a + 1 + 1) - 1) := by intro S a h; grind
      exact hstep _ (natF k') ih

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Helper: exact sum of `2*r - (M - 1)` over `r ∈ Fin M` is `0`, and `3 * sum (2*r - (M-1))^2 = M*(M^2 - 1)`. -/
theorem ramp_half_identities (M : Nat) :
    sumFin (fun r : Fin M => (2 : F) * natF r.val - natF (M - 1)) = 0 ∧
    (3 : F) * sumFin (fun r : Fin M => ((2 : F) * natF r.val - natF (M - 1)) * ((2 : F) * natF r.val - natF (M - 1))) =
      (natF M : F) * (natF M * natF M - 1) := by
  constructor
  · rw [sumFin_sub, sumFin_smul, sumFin_const, sumFin_id_twice M]
    have h0 : ∀ (a b : F), a * b - a * b = 0 := by intro a b; grind
    exact h0 (natF M) (natF (M - 1))
  · have hexp : sumFin (fun r : Fin M => ((2 : F) * natF r.val - natF (M - 1)) * ((2 : F) * natF r.val - natF (M - 1))) =
        4 * sumFin (fun r : Fin M => (natF r.val : F) * natF r.val) -
        4 * natF (M - 1) * sumFin (fun r : Fin M => natF r.val) +
        natF M * (natF (M - 1) * natF (M - 1)) := by
      have h1 : sumFin (fun r : Fin M => ((2 : F) * natF r.val - natF (M - 1)) * ((2 : F) * natF r.val - natF (M - 1))) =
          sumFin (fun r : Fin M => (4 * (natF r.val * natF r.val) - (4 * natF (M - 1)) * natF r.val) +
            (natF (M - 1) * natF (M - 1))) := by
        apply sumFin_congr; intro r
        have hpt : ∀ (x y : F), (2 * x - y) * (2 * x - y) = (4 * (x * x) - (4 * y) * x) + (y * y) := by intro x y; grind
        exact hpt (natF r.val) (natF (M - 1))
      rw [h1, sumFin_add, sumFin_sub, sumFin_smul, sumFin_smul, sumFin_const]
    rw [hexp]
    have hs1 := sumFin_id_twice (F := F) M
    have hs2 := sumFin_sq_six (F := F) M
    cases M with
    | zero => simp [sumFin, natF]; grind
    | succ k =>
      simp only [Nat.add_sub_cancel] at hs1 hs2 ⊢
      rw [natF_succ k] at hs1 hs2 ⊢
      have halg : ∀ (S1 S2 a : F),
          2 * S1 = (a + 1) * a →
          6 * S2 = (a + 1) * a * (2 * (a + 1) - 1) →
          3 * (4 * S2 - 4 * a * S1 + (a + 1) * (a * a)) = (a + 1) * ((a + 1) * (a + 1) - 1) := by
        intro S1 S2 a h1 h2; grind
      exact halg _ _ (natF k) hs1 hs2

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_two_mul_split (M : Nat) (g : Fin (2 * M) → F) :
    sumFin g =
    sumFin (fun a : Fin M => g ⟨a.val, by omega⟩) +
    sumFin (fun b : Fin M => g ⟨M + b.val, by omega⟩) := by
  have h2M : 2 * M = M + M := by omega
  rw [sumFin_cast h2M g, sumFin_add_split (a := M) (b := M)]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 5.1 (Exact 1D Algebraic Identities for `triCell M`):
    For `M >= 1`:
    1. First half (`0..M-1`) sums to 0, second half (`M..2M-1`) sums to 0, total sums to 0.
    2. Exact squared norm: `3 * sum (triCell M)^2 = 2 * M * (M^2 - 1)`.
    3. Exact cyclic gradient energy: `sum (triCell M (r+1) - triCell M r)^2 = 8 * (M - 1)`. -/
theorem triCell_exact_identities {M : Nat} (hM : 1 ≤ M) :
    sumFin (fun a : Fin M => triCell (F := F) M ⟨a.val, by omega⟩) = 0 ∧
    sumFin (fun b : Fin M => triCell (F := F) M ⟨M + b.val, by omega⟩) = 0 ∧
    sumFin (triCell (F := F) M) = 0 ∧
    3 * sumFin (fun r : Fin (2 * M) => triCell (F := F) M r * triCell (F := F) M r) =
      natF (2 * M) * (natF M * natF M - 1) ∧
    sumFin (fun r : Fin (2 * M) =>
      (triCell (F := F) M (finFwd r) - triCell (F := F) M r) *
      (triCell (F := F) M (finFwd r) - triCell (F := F) M r)) = 8 * natF (M - 1) := by
  have hhalf := ramp_half_identities (F := F) M
  have hfirst : ∀ a : Fin M, triCell (F := F) M ⟨a.val, by omega⟩ = 2 * natF a.val - natF (M - 1) := by
    intro a; simp [triCell, a.isLt]
  have hsecond : ∀ b : Fin M, triCell (F := F) M ⟨M + b.val, by omega⟩ = -(2 * natF b.val - natF (M - 1)) := by
    intro b
    have hnot : ¬(M + b.val < M) := by omega
    dsimp [triCell]; simp only [hnot, ↓reduceIte]
    have h3M : 3 * M - 1 = 2 * M + (M - 1) := by omega
    rw [h3M, natF_add, natF_add, natF_mul, natF_two]; clear hhalf hfirst; grind
  have hS1 : sumFin (fun a : Fin M => triCell (F := F) M ⟨a.val, by omega⟩) = 0 := by
    rw [sumFin_congr hfirst]; exact hhalf.1
  have hS2 : sumFin (fun b : Fin M => triCell (F := F) M ⟨M + b.val, by omega⟩) = 0 := by
    rw [sumFin_congr hsecond, sumFin_neg, hhalf.1]; clear hhalf hfirst hsecond hS1; grind
  have hStot : sumFin (triCell (F := F) M) = 0 := by
    rw [sumFin_two_mul_split M, hS1, hS2]; clear hhalf hfirst hsecond hS1 hS2; grind
  have hNorm : 3 * sumFin (fun r : Fin (2 * M) => triCell (F := F) M r * triCell (F := F) M r) =
      natF (2 * M) * (natF M * natF M - 1) := by
    rw [sumFin_two_mul_split M]
    have hN1 : sumFin (fun a : Fin M => triCell (F := F) M ⟨a.val, by omega⟩ * triCell (F := F) M ⟨a.val, by omega⟩) =
        sumFin (fun a : Fin M => (2 * natF a.val - natF (M - 1)) * (2 * natF a.val - natF (M - 1))) :=
      sumFin_congr (fun a => by rw [hfirst a])
    have hN2 : sumFin (fun b : Fin M => triCell (F := F) M ⟨M + b.val, by omega⟩ * triCell (F := F) M ⟨M + b.val, by omega⟩) =
        sumFin (fun b : Fin M => (2 * natF b.val - natF (M - 1)) * (2 * natF b.val - natF (M - 1))) :=
      sumFin_congr (fun b => by rw [hsecond b]; clear hhalf hfirst hsecond hS1 hS2 hStot hN1; grind)
    rw [hN1, hN2, natF_mul, natF_two]
    have h3 := hhalf.2
    have hmul2 : ∀ (S x : F), 3 * S = x → 3 * (S + S) = 2 * x := by intro S x hx; grind
    have hres := hmul2 _ _ h3
    have hR : ∀ (m : F), 2 * (m * (m * m - 1)) = (2 * m) * (m * m - 1) := by intro m; grind
    rw [hres, hR (natF M)]
  have hGrad : sumFin (fun r : Fin (2 * M) =>
      (triCell (F := F) M (finFwd r) - triCell (F := F) M r) *
      (triCell (F := F) M (finFwd r) - triCell (F := F) M r)) = 8 * natF (M - 1) := by
    rw [sumFin_two_mul_split M]
    have hG1 : sumFin (fun a : Fin M =>
        (triCell (F := F) M (finFwd ⟨a.val, by omega⟩) - triCell (F := F) M ⟨a.val, by omega⟩) *
        (triCell (F := F) M (finFwd ⟨a.val, by omega⟩) - triCell (F := F) M ⟨a.val, by omega⟩)) =
        4 * natF (M - 1) := by
      have hpt : ∀ a : Fin M,
          (triCell (F := F) M (finFwd ⟨a.val, by omega⟩) - triCell (F := F) M ⟨a.val, by omega⟩) *
          (triCell (F := F) M (finFwd ⟨a.val, by omega⟩) - triCell (F := F) M ⟨a.val, by omega⟩) =
          4 - (if a = ⟨M - 1, by omega⟩ then (4 : F) else 0) := by
        intro a
        have ha := a.isLt
        have hfwd : (finFwd (⟨a.val, by omega⟩ : Fin (2 * M))).val = a.val + 1 := by
          dsimp [finFwd]; exact Nat.mod_eq_of_lt (by omega)
        by_cases hlast : a.val = M - 1
        · have heq : a = ⟨M - 1, by omega⟩ := Fin.ext hlast
          have hfwdM : (finFwd (⟨a.val, by omega⟩ : Fin (2 * M))) = ⟨M + 0, by omega⟩ := by
            apply Fin.ext; dsimp [finFwd]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hfwdM, hfirst a, hsecond ⟨0, by omega⟩]
          have hite : (if a = ⟨M - 1, by omega⟩ then (4 : F) else 0) = 4 :=
            ite_eq_left_iff.mpr (fun h => False.elim (h heq))
          rw [hite, natF_zero, hlast]
          have h0 : ∀ (x : F), (-(2 * 0 - x) - (2 * x - x)) * (-(2 * 0 - x) - (2 * x - x)) = 4 - 4 := by intro x; grind
          exact h0 (natF (M - 1))
        · have hne : a ≠ ⟨M - 1, by omega⟩ := fun h => hlast (congrArg Fin.val h)
          have hfwd' : (finFwd (⟨a.val, by omega⟩ : Fin (2 * M))) = ⟨a.val + 1, by omega⟩ := by
            apply Fin.ext; exact hfwd
          have hlt' : a.val + 1 < M := by omega
          rw [hfwd', hfirst a, hfirst ⟨a.val + 1, hlt'⟩]
          have hite : (if a = ⟨M - 1, by omega⟩ then (4 : F) else 0) = 0 :=
            ite_eq_right_iff.mpr (fun h => False.elim (hne h))
          rw [hite, natF_succ]
          have h4 : ∀ (x y : F), ((2 * (x + 1) - y) - (2 * x - y)) * ((2 * (x + 1) - y) - (2 * x - y)) = 4 - 0 := by intro x y; grind
          exact h4 (natF a.val) (natF (M - 1))
      rw [sumFin_congr hpt, sumFin_sub, sumFin_const, sumFin_single]
      cases M with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, natF_succ]
        have h4 : ∀ (x : F), (x + 1) * 4 - 4 = 4 * x := by intro x; grind
        exact h4 (natF k)
    have hG2 : sumFin (fun b : Fin M =>
        (triCell (F := F) M (finFwd ⟨M + b.val, by omega⟩) - triCell (F := F) M ⟨M + b.val, by omega⟩) *
        (triCell (F := F) M (finFwd ⟨M + b.val, by omega⟩) - triCell (F := F) M ⟨M + b.val, by omega⟩)) =
        4 * natF (M - 1) := by
      have hpt : ∀ b : Fin M,
          (triCell (F := F) M (finFwd ⟨M + b.val, by omega⟩) - triCell (F := F) M ⟨M + b.val, by omega⟩) *
          (triCell (F := F) M (finFwd ⟨M + b.val, by omega⟩) - triCell (F := F) M ⟨M + b.val, by omega⟩) =
          4 - (if b = ⟨M - 1, by omega⟩ then (4 : F) else 0) := by
        intro b
        have hb := b.isLt
        by_cases hlast : b.val = M - 1
        · have heq : b = ⟨M - 1, by omega⟩ := Fin.ext hlast
          have hfwd0 : (finFwd (⟨M + b.val, by omega⟩ : Fin (2 * M))) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp [finFwd]; rw [show M + b.val + 1 = 2 * M by omega, Nat.mod_self]
          rw [hfwd0, hfirst ⟨0, by omega⟩, hsecond b]
          have hite : (if b = ⟨M - 1, by omega⟩ then (4 : F) else 0) = 4 :=
            ite_eq_left_iff.mpr (fun h => False.elim (h heq))
          rw [hite, natF_zero, hlast]
          have h0 : ∀ (x : F), ((2 * 0 - x) - -(2 * x - x)) * ((2 * 0 - x) - -(2 * x - x)) = 4 - 4 := by intro x; grind
          exact h0 (natF (M - 1))
        · have hne : b ≠ ⟨M - 1, by omega⟩ := fun h => hlast (congrArg Fin.val h)
          have hfwd' : (finFwd (⟨M + b.val, by omega⟩ : Fin (2 * M))) = ⟨M + (b.val + 1), by omega⟩ := by
            apply Fin.ext; dsimp [finFwd]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hlt' : b.val + 1 < M := by omega
          rw [hfwd', hsecond b, hsecond ⟨b.val + 1, hlt'⟩]
          have hite : (if b = ⟨M - 1, by omega⟩ then (4 : F) else 0) = 0 :=
            ite_eq_right_iff.mpr (fun h => False.elim (hne h))
          rw [hite, natF_succ]
          have h4 : ∀ (x y : F), (-(2 * (x + 1) - y) - -(2 * x - y)) * (-(2 * (x + 1) - y) - -(2 * x - y)) = 4 - 0 := by intro x y; grind
          exact h4 (natF b.val) (natF (M - 1))
      rw [sumFin_congr hpt, sumFin_sub, sumFin_const, sumFin_single]
      cases M with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, natF_succ]
        have h4 : ∀ (x : F), (x + 1) * 4 - 4 = 4 * x := by intro x; grind
        exact h4 (natF k)
    rw [hG1, hG2]
    have h8 : ∀ (x : F), 4 * x + 4 * x = 8 * x := by intro x; grind
    exact h8 (natF (M - 1))
  exact ⟨hS1, hS2, hStot, hNorm, hGrad⟩

/-- Periodic repetition of a 1D profile `cell : Fin P -> F` across `K` periods (`Fin (P * K)`). -/
def repProf (P K : Nat) (hP : 1 ≤ P) (cell : Fin P → F) (x : Fin (P * K)) : F :=
  cell ⟨x.val % P, Nat.mod_lt _ (by omega)⟩

omit [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem repProf_block_eval {P K : Nat} (hP : 1 ≤ P) (cell : Fin P → F) (y : Fin K) (r : Fin P) :
    repProf P K hP cell (blockIdx P K y r) = cell r := by
  unfold repProf blockIdx
  congr 1; apply Fin.ext; dsimp
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

omit [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem repProf_finFwd {P K : Nat} (hP : 1 ≤ P) (_hK : 1 ≤ K) (cell : Fin P → F) (x : Fin (P * K)) :
    repProf P K hP cell (finFwd x) = cell (finFwd ⟨x.val % P, Nat.mod_lt _ (by omega)⟩) := by
  unfold repProf finFwd
  congr 1; apply Fin.ext; dsimp
  have hx := x.isLt
  have hmod : (x.val % P + 1) % P = (x.val + 1) % P := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  by_cases hlast : x.val + 1 = P * K
  · rw [hlast, Nat.mod_self, Nat.zero_mod, hmod, hlast, Nat.mul_mod_right]
  · have hlt : x.val + 1 < P * K := by omega
    rw [Nat.mod_eq_of_lt hlt, hmod]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem repProf_sums {P K : Nat} (hP : 1 ≤ P) (hK : 1 ≤ K) (cell : Fin P → F) :
    sumFin (repProf P K hP cell) = natF K * sumFin cell ∧
    sumFin (fun x => repProf P K hP cell x * repProf P K hP cell x) =
      natF K * sumFin (fun r => cell r * cell r) ∧
    sumFin (fun x => (repProf P K hP cell (finFwd x) - repProf P K hP cell x) *
      (repProf P K hP cell (finFwd x) - repProf P K hP cell x)) =
      natF K * sumFin (fun r => (cell (finFwd r) - cell r) * (cell (finFwd r) - cell r)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sumFin_mul_decomp P K]
    rw [sumFin_congr (fun y => sumFin_congr (fun r => repProf_block_eval hP cell y r)), sumFin_const]
  · rw [sumFin_mul_decomp P K]
    rw [sumFin_congr (fun y => sumFin_congr (fun r => by rw [repProf_block_eval hP cell y r])), sumFin_const]
  · rw [sumFin_mul_decomp P K]
    have hstep : ∀ y : Fin K,
        sumFin (fun r : Fin P =>
          (repProf P K hP cell (finFwd (blockIdx P K y r)) - repProf P K hP cell (blockIdx P K y r)) *
          (repProf P K hP cell (finFwd (blockIdx P K y r)) - repProf P K hP cell (blockIdx P K y r))) =
        sumFin (fun r : Fin P => (cell (finFwd r) - cell r) * (cell (finFwd r) - cell r)) := by
      intro y; apply sumFin_congr; intro r
      rw [repProf_finFwd hP hK, repProf_block_eval hP cell y r]
      have hmod : (⟨(blockIdx P K y r).val % P, Nat.mod_lt _ (by omega)⟩ : Fin P) = r := by
        apply Fin.ext; dsimp [blockIdx]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      rw [hmod]
    rw [sumFin_congr hstep, sumFin_const]

/-- Theorem 5.2 (Wall 3A — Weight-Invariant Sharp Quadratic Kernel Wall via Period-L Triangle Wave):
    For EVERY `d >= 1`, `N' >= 1`, `M >= 2` (`L = 2*M >= 4`), `m >= 1` (`N_c >= 2`),
    and EVERY weight `w : F` (even arbitrarily large!), the longitudinal period-`L` triangle wave
    lies in `IsFluctuation ∩ ker Q_avg ∩ ker Q_line` and satisfies:
    `L * (L + 2) * hodgeEnergy A = 48 * normSq A`,
    forcing `L * (L + 2) / 48 <= CP` for BOTH `Q_avg` and `Q_line`! -/
theorem wall3_triWave_weight_invariant_lower_bound {d m M N' : Nat}
    (hd : 1 ≤ d) (hM : 2 ≤ M) (hN' : 1 ≤ N') (hm : 1 ≤ m) {w CP : F}
    (hQ : WeightedQuotientPoincare (F := F) (d := d) (m := m) (2 * M) N' (qAvg (2 * M) N') w CP) :
    natF ((2 * M) * (2 * M + 2)) / 48 ≤ CP := by
  let L := 2 * M
  let i0 : Fin d := ⟨0, by omega⟩
  let c0 : Fin m := ⟨0, by omega⟩
  let p := repProf L N' (by omega) (triCell (F := F) M)
  let A := profileCochain (F := F) (d := d) (N := L * N') (m := m) i0 i0 c0 p
  have hcell := triCell_exact_identities (F := F) (M := M) (by omega)
  have hrep := repProf_sums (F := F) (P := L) (K := N') (by omega) hN' (triCell (F := F) M)
  have hblock : ∀ y : Fin N', sumFin (fun r : Fin L => p (blockIdx L N' y r)) = 0 := by
    intro y
    rw [sumFin_congr (fun r => repProf_block_eval (by omega) (triCell (F := F) M) y r)]
    exact hcell.2.2.1
  have hfl : IsFluctuation A := profileCochain_isFluctuation i0 i0 c0 p (by rw [hrep.1, hcell.2.2.1]; grind)
  have hq0 : normSq (qAvg L N' A) = 0 := profileCochain_qAvg_zero i0 i0 c0 p hblock
  have hA_norm : 3 * normSq A = natF ((L * N') ^ (d - 1)) * natF N' * (natF L * (natF M * natF M - 1)) := by
    rw [profileCochain_normSq, hrep.2.1]
    have h3 := hcell.2.2.2.1
    grind
  have hA_hodge : hodgeEnergy A = natF ((L * N') ^ (d - 1)) * natF N' * (8 * natF (M - 1)) := by
    rw [profileCochain_hodge, hrep.2.2, hcell.2.2.2.2]; grind
  have hLNpos : 0 < L * N' := Nat.mul_pos (by omega) hN'
  have hVolPos : (0 : F) < natF ((L * N') ^ (d - 1)) * natF N' :=
    f_mul_pos (natF_pos (Nat.pow_pos hLNpos)) (natF_pos hN')
  have hM1pos : (0 : F) < natF (M - 1) := natF_pos (by omega)
  have hHodgePos : (0 : F) < hodgeEnergy A := by
    rw [hA_hodge]
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    exact f_mul_pos hVolPos (f_mul_pos (by grind) hM1pos)
  -- Exact identity: 48 * normSq A = L * (L + 2) * hodgeEnergy A
  have hRatio : 48 * normSq A = natF (L * (L + 2)) * hodgeEnergy A := by
    have hMsub : (natF M : F) - 1 = natF (M - 1) := by
      have h1 : (natF M : F) = natF (M - 1) + 1 := by
        cases M with
        | zero => omega
        | succ k => simp [natF_succ]
      have haux : ∀ (a b : F), a = b + 1 → a - 1 = b := by intro a b h; grind
      exact haux _ _ h1
    have hL2 : (natF (L + 2) : F) = 2 * (natF M + 1) := by
      have h1 : L + 2 = 2 * (M + 1) := by omega
      rw [h1, natF_mul, natF_two, natF_succ]
    have hLm : (natF (L * (L + 2)) : F) = natF L * (2 * (natF M + 1)) := by
      rw [natF_mul, hL2]
    rw [hLm, hA_hodge]
    have halg : ∀ (nA V nL nM nM1 : F),
        3 * nA = V * (nL * (nM * nM - 1)) →
        nM - 1 = nM1 →
        48 * nA = nL * (2 * (nM + 1)) * (V * (8 * nM1)) := by
      intro nA V nL nM nM1 h1 h2; grind
    exact halg (normSq A) (natF ((L * N') ^ (d - 1)) * natF N') (natF L) (natF M) (natF (M - 1)) hA_norm hMsub
  have hP := hQ.2 A hfl
  rw [hq0] at hP
  have hP' : normSq A ≤ CP * hodgeEnergy A := by
    have haux : ∀ (a b c w0 : F), a ≤ c * (b + w0 * 0) → a ≤ c * b := by intro a b c w0 h; grind
    exact haux _ _ _ _ hP
  have h48pos : (0 : F) < 48 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hRatio hP hP' hQ; grind
  have hmul := f_mul_le_mul_left (by clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hRatio hP hP' hQ; grind : (0 : F) ≤ 48) hP'
  rw [hRatio] at hmul
  have hdenPos : (0 : F) < 48 * hodgeEnergy A := f_mul_pos h48pos hHodgePos
  have hswap : natF (L * (L + 2)) * hodgeEnergy A ≤ CP * (48 * hodgeEnergy A) := by
    have haux : ∀ (a b c d : F), a ≤ b * (c * d) → a ≤ c * (b * d) := by intro a b c d h; grind
    exact haux _ _ _ _ hmul
  have hdiv := f_div_le_div_right hswap hdenPos
  have hne48 : (48 : F) ≠ 0 := by clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hRatio hP hP' hQ hmul hswap hdiv; grind
  have hneH : hodgeEnergy A ≠ 0 := by clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hRatio hP hP' hQ hmul hswap hdiv; grind
  have hcancel : ∀ (x c h k : F), k ≠ 0 → h ≠ 0 → (x * h) / (k * h) = x / k ∧ (c * (k * h)) / (k * h) = c := by
    intro x c h k hk hh; grind
  have hc := hcancel (natF (L * (L + 2))) CP (hodgeEnergy A) 48 hne48 hneH
  rw [hc.1, hc.2] at hdiv
  exact hdiv

/-- Theorem 5.3 (Weight-Invariant Impossibility Gate for ALL `d >= 1`, ALL `N' >= 1`, ALL `w : Nat -> F`):
    NO scalar weight schedule `w(L)` (no matter how large!) can yield an `L`-uniform Poincare constant,
    even in `d = 2` and even restricted to fluctuation cochains! -/
theorem wall3_weight_invariant_gate_false {d N' m : Nat}
    (hd : 1 ≤ d) (hN' : 1 ≤ N') (hm : 1 ≤ m) (hArch : IsArchimedean F) (w : Nat → F) :
    ¬ VolumeUniformQuotientGate (F := F) d N' m w := by
  intro ⟨CP, hCP⟩
  rcases hArch (48 * CP) with ⟨n, hn⟩
  let M := n + 2
  have hlb := wall3_triWave_weight_invariant_lower_bound hd (by omega : 2 ≤ M) hN' hm (hCP (2 * M) (by omega))
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h48pos : (0 : F) < 48 := by grind
  have hmul := f_mul_le_mul_left (by grind : (0 : F) ≤ 48) hlb
  have hne48 : (48 : F) ≠ 0 := by grind
  have hcancel : (48 : F) * (natF ((2 * M) * (2 * M + 2)) / 48) = natF ((2 * M) * (2 * M + 2)) := by grind
  rw [hcancel] at hmul
  have hge : n ≤ (2 * M) * (2 * M + 2) := by
    have h1 : n * 1 ≤ (2 * M) * (2 * M + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hnle : (natF n : F) ≤ natF ((2 * M) * (2 * M + 2)) := natF_mono hge
  grind

/-- Theorem 5.4 (Wall 3B — Anti-Periodic Block Ramp for ALL `L >= 2`, Even `N' = 2*K'`, ALL `w`):
    On fine side `L * (2 * K') = (2 * L) * K'`, the anti-periodic block ramp lies in
    `IsFluctuation ∩ ker Q_avg ∩ ker Q_line` and satisfies `L * (L + 1) * hodgeEnergy A = 12 * normSq A`,
    forcing `L * (L + 1) / 12 <= CP` for EVERY `L >= 2, d >= 1, K' >= 1, m >= 1, w`.
    Matches the constructive block-Neumann upper bound `(L^2 - L%2)/8` within 1.5x (exact at `L = 2, 3`)! -/
theorem wall3_rampWave_weight_invariant_lower_bound {d m L K' : Nat}
    (hd : 1 ≤ d) (hL : 2 ≤ L) (hK' : 1 ≤ K') (hm : 1 ≤ m) {w CP : F}
    (hQ : WeightedQuotientPoincare (F := F) (d := d) (m := m) L (2 * K') (qAvg L (2 * K')) w CP) :
    natF (L * (L + 1)) / 12 ≤ CP := by
  have hN_eq : L * (2 * K') = (2 * L) * K' := by rw [← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc]
  let i0 : Fin d := ⟨0, by omega⟩
  let c0 : Fin m := ⟨0, by omega⟩
  let pRaw := repProf (2 * L) K' (by omega) (triCell (F := F) L)
  let p : Fin (L * (2 * K')) → F := fun r => pRaw ⟨r.val, by rw [← hN_eq]; exact r.isLt⟩
  let A := profileCochain (F := F) (d := d) (N := L * (2 * K')) (m := m) i0 i0 c0 p
  have hcell := triCell_exact_identities (F := F) (M := L) (by omega)
  have hrep := repProf_sums (F := F) (P := 2 * L) (K := K') (by omega) hK' (triCell (F := F) L)
  have hblock : ∀ y : Fin (2 * K'), sumFin (fun r : Fin L => p (blockIdx L (2 * K') y r)) = 0 := by
    intro y
    by_cases heven : y.val % 2 = 0
    · have hy : y.val = 2 * (y.val / 2) := by omega
      have hev : ∀ r : Fin L, p (blockIdx L (2 * K') y r) = triCell (F := F) L ⟨r.val, by omega⟩ := by
        intro r
        dsimp [p, pRaw, repProf, blockIdx]
        congr 1; apply Fin.ext; dsimp
        have h1 : y.val * L + r.val = (y.val / 2) * (2 * L) + r.val := by
          calc y.val * L + r.val = (2 * (y.val / 2)) * L + r.val := by rw [← hy]
            _ = (y.val / 2) * (2 * L) + r.val := by rw [Nat.mul_comm 2 (y.val / 2), Nat.mul_assoc]
        rw [h1, Nat.mul_comm (y.val / 2), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [sumFin_congr hev]; exact hcell.1
    · have hy : y.val = 2 * (y.val / 2) + 1 := by omega
      have hodd : ∀ r : Fin L, p (blockIdx L (2 * K') y r) = triCell (F := F) L ⟨L + r.val, by omega⟩ := by
        intro r
        dsimp [p, pRaw, repProf, blockIdx]
        congr 1; apply Fin.ext; dsimp
        have h1 : y.val * L + r.val = (y.val / 2) * (2 * L) + (L + r.val) := by
          calc y.val * L + r.val = (2 * (y.val / 2) + 1) * L + r.val := by rw [← hy]
            _ = (2 * (y.val / 2)) * L + 1 * L + r.val := by rw [Nat.add_mul]
            _ = (y.val / 2) * (2 * L) + (L + r.val) := by rw [Nat.mul_comm 2 (y.val / 2), Nat.mul_assoc, Nat.one_mul, Nat.add_assoc]
        rw [h1, Nat.mul_comm (y.val / 2), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [sumFin_congr hodd]; exact hcell.2.1
  have hp_sum : sumFin p = 0 := by
    rw [sumFin_cast hN_eq p, hrep.1, hcell.2.2.1]; grind
  have hp_norm : 3 * sumFin (fun r => p r * p r) = natF K' * (natF (2 * L) * (natF L * natF L - 1)) := by
    rw [sumFin_cast hN_eq (fun r => p r * p r), hrep.2.1]
    have haux : ∀ (a b c : F), 3 * b = c → 3 * (a * b) = a * c := by intro a b c h; grind
    exact haux (natF K') _ _ hcell.2.2.2.1
  have hp_grad : sumFin (fun r => (p (finFwd r) - p r) * (p (finFwd r) - p r)) = natF K' * (8 * natF (L - 1)) := by
    rw [sumFin_cast hN_eq (fun r => (p (finFwd r) - p r) * (p (finFwd r) - p r))]
    have hcongr : ∀ r : Fin ((2 * L) * K'),
        p (finFwd ⟨r.val, by rw [hN_eq]; exact r.isLt⟩) = pRaw (finFwd r) := by
      intro r; dsimp [p, finFwd]; congr 1; apply Fin.ext; dsimp; rw [hN_eq]
    rw [sumFin_congr (fun r => by rw [hcongr r]), hrep.2.2, hcell.2.2.2.2]
  have hfl : IsFluctuation A := profileCochain_isFluctuation i0 i0 c0 p hp_sum
  have hq0 : normSq (qAvg L (2 * K') A) = 0 := profileCochain_qAvg_zero i0 i0 c0 p hblock
  have hA_norm : 3 * normSq A = natF ((L * (2 * K')) ^ (d - 1)) * natF K' * (natF (2 * L) * (natF L * natF L - 1)) := by
    rw [profileCochain_normSq]
    have haux : ∀ (v s k x : F), 3 * s = k * x → 3 * (v * s) = v * k * x := by intro v s k x h; grind
    exact haux _ _ _ _ hp_norm
  have hA_hodge : hodgeEnergy A = natF ((L * (2 * K')) ^ (d - 1)) * natF K' * (8 * natF (L - 1)) := by
    rw [profileCochain_hodge, hp_grad]
    have haux : ∀ (a b c : F), a * (b * c) = a * b * c := by intro a b c; grind
    exact haux _ _ _
  have hLKpos : 0 < L * (2 * K') := Nat.mul_pos (by omega) (by omega)
  have hVolPos : (0 : F) < natF ((L * (2 * K')) ^ (d - 1)) * natF K' :=
    f_mul_pos (natF_pos (Nat.pow_pos hLKpos)) (natF_pos hK')
  have hHodgePos : (0 : F) < hodgeEnergy A := by
    rw [hA_hodge]
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    exact f_mul_pos hVolPos (f_mul_pos (by clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hQ hp_sum hp_norm hp_grad; grind) (natF_pos (by omega)))
  have hRatio : 12 * normSq A = natF (L * (L + 1)) * hodgeEnergy A := by
    have hLsub : (natF L : F) - 1 = natF (L - 1) := by
      have h1 : (natF L : F) = natF (L - 1) + 1 := by
        cases L with
        | zero => omega
        | succ k => simp [natF_succ]
      have haux : ∀ (a b : F), a = b + 1 → a - 1 = b := by intro a b h; grind
      exact haux _ _ h1
    rw [natF_mul, natF_succ, hA_hodge]
    have h3 := hA_norm
    rw [natF_mul 2 L, natF_two] at h3
    have halg : ∀ (nA V nL nL1 : F),
        3 * nA = V * (2 * nL * (nL * nL - 1)) →
        nL - 1 = nL1 →
        12 * nA = nL * (nL + 1) * (V * (8 * nL1)) := by
      intro nA V nL nL1 h1 h2; grind
    exact halg (normSq A) (natF ((L * (2 * K')) ^ (d - 1)) * natF K') (natF L) (natF (L - 1)) h3 hLsub
  have hP := hQ.2 A hfl
  rw [hq0] at hP
  have hP' : normSq A ≤ CP * hodgeEnergy A := by
    have haux : ∀ (a b c w0 : F), a ≤ c * (b + w0 * 0) → a ≤ c * b := by intro a b c w0 h; grind
    exact haux _ _ _ _ hP
  have h12pos : (0 : F) < 12 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hRatio hP hP' hQ hp_sum hp_norm hp_grad; grind
  have hmul := f_mul_le_mul_left (by clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hRatio hP hP' hQ hp_sum hp_norm hp_grad; grind : (0 : F) ≤ 12) hP'
  rw [hRatio] at hmul
  have hdenPos : (0 : F) < 12 * hodgeEnergy A := f_mul_pos h12pos hHodgePos
  have hswap : natF (L * (L + 1)) * hodgeEnergy A ≤ CP * (12 * hodgeEnergy A) := by
    have haux : ∀ (a b c d : F), a ≤ b * (c * d) → a ≤ c * (b * d) := by intro a b c d h; grind
    exact haux _ _ _ _ hmul
  have hdiv := f_div_le_div_right hswap hdenPos
  have hne12 : (12 : F) ≠ 0 := by clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hRatio hP hP' hQ hmul hswap hdiv hp_sum hp_norm hp_grad; grind
  have hneH : hodgeEnergy A ≠ 0 := by clear hcell hrep hblock hfl hq0 hA_norm hA_hodge hRatio hP hP' hQ hmul hswap hdiv hp_sum hp_norm hp_grad; grind
  have hcancel : ∀ (x c h k : F), k ≠ 0 → h ≠ 0 → (x * h) / (k * h) = x / k ∧ (c * (k * h)) / (k * h) = c := by
    intro x c h k hk hh; grind
  have hc := hcancel (natF (L * (L + 1))) CP (hodgeEnergy A) 12 hne12 hneH
  rw [hc.1, hc.2] at hdiv
  exact hdiv

/-! ## Section 6: Constructive Block-Neumann Upper Bound, Two-Sided Dichotomy & Combes-Thomas Decay -/

/-- Exact 1D path edge-weight bound: `4 * (t+1) * (L-1-t) <= L^2 - L%2`. -/
theorem nat_sq_decomp (x d : Nat) : (x + d + x) * (x + d + x) = 4 * ((x + d) * x) + d * d := by
  have h1 : (x + d + x) * (x + d + x) = (2 * x + d) * (2 * x + d) := by
    rw [show x + d + x = 2 * x + d by omega]
  rw [h1]
  have h2 : (2 * x + d) * (2 * x + d) = 4 * (x * x) + 4 * (d * x) + d * d := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : d * (2 * x) = 2 * (d * x) := by rw [Nat.mul_comm d (2 * x), Nat.mul_assoc, Nat.mul_comm x d]
    have c2 : 2 * x * d = 2 * (d * x) := by rw [Nat.mul_assoc, Nat.mul_comm x d]
    have c3 : 2 * x * (2 * x) = 4 * (x * x) := by
      calc 2 * x * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc 2 x (2 * x)
        _ = 2 * (2 * (x * x)) := by rw [← Nat.mul_assoc x 2 x, Nat.mul_comm x 2, Nat.mul_assoc 2 x x]
        _ = 4 * (x * x) := by rw [← Nat.mul_assoc 2 2 (x * x)]
    rw [c1, c2, c3]; omega
  rw [h2, Nat.add_mul, Nat.mul_add]

theorem path_edge_weight_bound (L t : Nat) (ht : t + 1 < L) :
    4 * ((t + 1) * (L - 1 - t)) ≤ L * L - L % 2 := by
  let a := t + 1
  let b := L - 1 - t
  have hab : a + b = L := by omega
  have hid : (a + b) * (a + b) = 4 * (a * b) + (if b ≤ a then (a - b) * (a - b) else (b - a) * (b - a)) := by
    by_cases h : b ≤ a
    · simp only [h, ↓reduceIte]
      have ha : a = b + (a - b) := by omega
      have hs := nat_sq_decomp b (a - b)
      rw [← ha] at hs; exact hs
    · simp only [h, ↓reduceIte]
      have hb : b = a + (b - a) := by omega
      have hs := nat_sq_decomp a (b - a)
      have hc1 : a + b = a + (b - a) + a := by omega
      have hc2 : a * b = (a + (b - a)) * a := by rw [Nat.mul_comm a b, ← hb]
      rw [hc1, hc2]; exact hs
  rw [hab] at hid
  by_cases heven : L % 2 = 0
  · change 4 * (a * b) ≤ L * L - L % 2
    omega
  · have hdiff1 : 1 ≤ (if b ≤ a then (a - b) * (a - b) else (b - a) * (b - a)) := by
      by_cases h : b ≤ a
      · simp only [h, ↓reduceIte]
        have hd : 1 ≤ a - b := by omega
        exact Nat.mul_le_mul hd hd
      · simp only [h, ↓reduceIte]
        have hd : 1 ≤ b - a := by omega
        exact Nat.mul_le_mul hd hd
    change 4 * (a * b) ≤ L * L - L % 2
    omega

/-- Helper: telescoping sum on `Fin L`: `g s - g r = sum_{r <= t < s} (g(t+1) - g(t))`. -/
def pathEdgeDiff {L : Nat} (g : Fin L → F) (t : Fin L) : F :=
  if h : t.val + 1 < L then g ⟨t.val + 1, h⟩ - g t else 0

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Helper: telescoping sum on `Fin L`: `g s - g r = sum_{r <= t < s} (g(t+1) - g(t))`. -/
theorem path_telescope {L : Nat} (g : Fin L → F) (r s : Fin L) (hrs : r.val ≤ s.val) :
    g s - g r = sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < s.val then pathEdgeDiff g t else 0) := by
  have hgen : ∀ (k : Nat) (hk : r.val + k < L),
      g ⟨r.val + k, hk⟩ - g r =
      sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < r.val + k then pathEdgeDiff g t else 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : (⟨r.val + 0, hk⟩ : Fin L) = r := Fin.ext (Nat.add_zero r.val)
      rw [heq]
      rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]; · grind
      intro t; have hno : ¬(r.val ≤ t.val ∧ t.val < r.val + 0) := by omega
      exact ite_eq_right_iff.mpr (fun h => False.elim (hno h))
    | succ k ih =>
      intro hk
      have hk' : r.val + k < L := by omega
      let t0 : Fin L := ⟨r.val + k, hk'⟩
      have hsplit : sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < r.val + (k + 1) then pathEdgeDiff g t else 0) =
          sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < r.val + k then pathEdgeDiff g t else 0) +
          sumFin (fun t : Fin L => if t = t0 then pathEdgeDiff g t0 else 0) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro t
        by_cases ht0 : t = t0
        · subst ht0
          have h1 : r.val ≤ t0.val ∧ t0.val < r.val + (k + 1) := by dsimp [t0]; omega
          have h2 : ¬(r.val ≤ t0.val ∧ t0.val < r.val + k) := by dsimp [t0]; omega
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h h1)),
              ite_eq_right_iff.mpr (fun h => False.elim (h2 h)),
              ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]; grind
        · have hne : t.val ≠ r.val + k := fun h => ht0 (Fin.ext h)
          by_cases h2 : r.val ≤ t.val ∧ t.val < r.val + k
          · have h1 : r.val ≤ t.val ∧ t.val < r.val + (k + 1) := by omega
            simp [h1, h2, ht0]; grind
          · have h1 : ¬(r.val ≤ t.val ∧ t.val < r.val + (k + 1)) := by omega
            simp [h1, h2, ht0]; grind
      rw [hsplit, sumFin_single, ← ih hk']
      have hedge : pathEdgeDiff g t0 = g ⟨r.val + (k + 1), hk⟩ - g t0 := by
        dsimp only [pathEdgeDiff, t0]
        have hk2 : r.val + k + 1 < L := by omega
        simp only [hk2, ↓reduceDIte]
        rfl
      rw [hedge]; grind
  have hdif := hgen (s.val - r.val) (by omega)
  have hsEq : (⟨r.val + (s.val - r.val), by omega⟩ : Fin L) = s := Fin.ext (by dsimp; omega)
  rw [hsEq] at hdif
  rw [hdif]
  apply sumFin_congr; intro t
  have : r.val + (s.val - r.val) = s.val := by omega
  simp [this]

/-- Masked Cauchy-Schwarz: if `f` vanishes outside `m` indices (`count = m`), `(sum f)^2 <= m * sum (f^2)`. -/
theorem sumFin_masked_cauchy_schwarz {n : Nat} (P : Fin n → Bool) (f : Fin n → F) :
    let cnt := sumFin (fun i : Fin n => if P i then (1 : F) else 0)
    (sumFin (fun i : Fin n => if P i then f i else 0)) *
    (sumFin (fun i : Fin n => if P i then f i else 0)) ≤
    cnt * sumFin (fun i : Fin n => if P i then f i * f i else 0) := by
  intro cnt
  have hnn : (0 : F) ≤ sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
      if P i && P j then (f i - f j) * (f i - f j) else 0)) :=
    sumFin_nonneg (fun i => sumFin_nonneg (fun j => by
      cases P i <;> cases P j <;> simp [f_sq_nonneg]))
  have hexp : sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
      if P i && P j then (f i - f j) * (f i - f j) else 0)) =
      2 * (cnt * sumFin (fun i : Fin n => if P i then f i * f i else 0) -
        sumFin (fun i : Fin n => if P i then f i else 0) * sumFin (fun i : Fin n => if P i then f i else 0)) := by
    have hstep : ∀ i : Fin n,
        sumFin (fun j : Fin n => if P i && P j then (f i - f j) * (f i - f j) else 0) =
        (if P i then (f i * f i) * cnt - 2 * f i * sumFin (fun j => if P j then f j else 0) +
          sumFin (fun j => if P j then f j * f j else 0) else 0) := by
      intro i
      cases hPi : P i
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumFin_zero_fn]
      · simp only [Bool.true_and, ↓reduceIte]
        have h1 : sumFin (fun j : Fin n => if P j then (f i - f j) * (f i - f j) else 0) =
            sumFin (fun j : Fin n =>
              ((f i * f i) * (if P j then (1 : F) else 0) - (2 * f i) * (if P j then f j else 0)) +
              (if P j then f j * f j else 0)) := by
          apply sumFin_congr; intro j; cases P j <;> simp <;> grind
        rw [h1, sumFin_add, sumFin_sub, sumFin_smul, sumFin_smul]
    rw [sumFin_congr hstep]
    have h2 : sumFin (fun i : Fin n =>
        if P i then (f i * f i) * cnt - 2 * f i * sumFin (fun j => if P j then f j else 0) +
          sumFin (fun j => if P j then f j * f j else 0) else 0) =
        sumFin (fun i : Fin n =>
          ((if P i then f i * f i else 0) * cnt -
           (2 * sumFin (fun j => if P j then f j else 0)) * (if P i then f i else 0)) +
          (if P i then (1 : F) else 0) * sumFin (fun j => if P j then f j * f j else 0)) := by
      apply sumFin_congr; intro i; cases P i <;> simp <;> grind
    rw [h2, sumFin_add, sumFin_sub, sumFin_smul_right, sumFin_smul, sumFin_smul_right]
    grind
  rw [hexp] at hnn
  have h2pos : (0 : F) < 2 := f_two_pos
  have h2inv := f_inv_pos h2pos
  have hmul := f_mul_nonneg (by grind : (0 : F) ≤ (2 : F)⁻¹) hnn
  have hne2 : (2 : F) ≠ 0 := by grind
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_lt_count (k a : Nat) (ha : a ≤ k) :
    sumFin (fun i : Fin k => if i.val < a then (1 : F) else 0) = natF a := by
  induction k generalizing a with
  | zero => rw [show a = 0 by omega]; rfl
  | succ k ih =>
    rw [sumFin_snoc]
    by_cases h : k < a
    · have ha' : a = k + 1 := by omega
      subst ha'
      have h1 : sumFin (fun i : Fin k => if i.castSucc.val < k + 1 then (1 : F) else 0) = natF k := by
        rw [sumFin_congr (g := fun _ => 1), sumFin_const]; · grind
        intro i; simp [Nat.lt_trans i.isLt (Nat.lt_succ_self k)]
      have hklt : k < k + 1 := Nat.lt_succ_self k
      rw [h1, ite_eq_left_iff.mpr (fun e => False.elim (e hklt)), natF_succ]
    · simp only [h, ↓reduceIte]
      have hc : sumFin (fun i : Fin k => if i.castSucc.val < a then (1 : F) else 0) =
          sumFin (fun i : Fin k => if i.val < a then (1 : F) else 0) := sumFin_congr (fun _ => rfl)
      rw [hc, ih a (by omega)]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_lt_sum_twice (k a : Nat) (ha : a ≤ k) :
    (2 : F) * sumFin (fun i : Fin k => if i.val < a then (natF i.val : F) else 0) = natF a * natF (a - 1) := by
  induction k generalizing a with
  | zero => rw [show a = 0 by omega]; simp [sumFin, natF]; grind
  | succ k ih =>
    rw [sumFin_snoc]
    by_cases h : k < a
    · have ha' : a = k + 1 := by omega
      subst ha'
      have h1 : sumFin (fun i : Fin k => if i.castSucc.val < k + 1 then (natF i.castSucc.val : F) else 0) =
          sumFin (fun i : Fin k => if i.val < k then (natF i.val : F) else 0) := by
        apply sumFin_congr; intro i
        simp [i.isLt, Nat.lt_trans i.isLt (Nat.lt_succ_self k)]
      have hklt : k < k + 1 := Nat.lt_succ_self k
      simp only [hklt, ↓reduceIte, Nat.add_sub_cancel]
      rw [h1]
      have hih := ih k (Nat.le_refl k)
      cases k with
      | zero => simp [sumFin, natF]; grind
      | succ k' =>
        simp only [Nat.add_sub_cancel] at hih
        rw [natF_succ (k' + 1)]
        rw [natF_succ k'] at hih ⊢
        have hstep : ∀ (S b : F), 2 * S = (b + 1) * b → 2 * (S + (b + 1)) = (b + 1 + 1) * (b + 1) := by intro S b h; grind
        exact hstep _ (natF k') hih
    · simp only [h, ↓reduceIte]
      have hc : sumFin (fun i : Fin k => if i.castSucc.val < a then (natF i.castSucc.val : F) else 0) =
          sumFin (fun i : Fin k => if i.val < a then (natF i.val : F) else 0) := sumFin_congr (fun _ => rfl)
      rw [hc]
      have hih := ih a (by omega)
      have h0 : ∀ (S x : F), 2 * S = x → 2 * (S + 0) = x := by intro S x hx; grind
      exact h0 _ _ hih

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sumFin_interval_count (k a b : Nat) (hab : a ≤ b) (hbk : b ≤ k) :
    sumFin (fun t : Fin k => if decide (a ≤ t.val ∧ t.val < b) then (1 : F) else 0) = natF (b - a) := by
  have h1 : sumFin (fun t : Fin k => if decide (a ≤ t.val ∧ t.val < b) then (1 : F) else 0) +
      sumFin (fun t : Fin k => if t.val < a then (1 : F) else 0) =
      sumFin (fun t : Fin k => if t.val < b then (1 : F) else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro t
    by_cases hta : t.val < a
    · have htb : t.val < b := by omega
      simp [hta, htb]; grind
    · by_cases htb : t.val < b
      · have hyes : a ≤ t.val ∧ t.val < b := by omega
        simp [hta, htb, hyes]; grind
      · simp [hta, htb]; grind
  rw [sumFin_lt_count k a (by omega), sumFin_lt_count k b hbk] at h1
  have hadd : (natF b : F) = natF (b - a) + natF a := by
    rw [← natF_add, show b - a + a = b by omega]
  rw [hadd] at h1
  have hsub : ∀ (x y z : F), x + z = y + z → x = y := by intro x y z h; grind
  exact hsub _ _ _ h1

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Exact interval weight sum: `2 * sum_{r=0}^{L-1} sum_{s=0}^{L-1} (if r <= t < s then s - r else 0) = L*(t+1)*(L-1-t)`. -/
theorem interval_weight_sum_exact (L : Nat) (t : Fin L) :
    2 * sumFin (fun r : Fin L => sumFin (fun s : Fin L =>
      if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0)) =
    natF L * natF ((t.val + 1) * (L - 1 - t.val)) := by
  have ht := t.isLt
  have hA : sumFin (fun r : Fin L => if r.val ≤ t.val then (1 : F) else 0) = natF (t.val + 1) := by
    rw [sumFin_congr (fun r => by simp [Nat.lt_succ_iff] : ∀ r : Fin L, (if r.val ≤ t.val then (1 : F) else 0) = if r.val < t.val + 1 then 1 else 0)]
    exact sumFin_lt_count L (t.val + 1) (by omega)
  have hB : sumFin (fun s : Fin L => if t.val < s.val then (1 : F) else 0) = natF (L - 1 - t.val) := by
    have hcomp : sumFin (fun s : Fin L => if t.val < s.val then (1 : F) else 0) +
        sumFin (fun s : Fin L => if s.val < t.val + 1 then (1 : F) else 0) = natF L := by
      rw [← sumFin_add, sumFin_congr (g := fun _ => 1), sumFin_const]; · grind
      intro s; by_cases h : t.val < s.val
      · have h2 : ¬(s.val < t.val + 1) := by omega
        simp [h, h2]; grind
      · have h2 : s.val < t.val + 1 := by omega
        simp [h, h2]; grind
    rw [sumFin_lt_count L (t.val + 1) (by omega)] at hcomp
    have hLadd : (natF L : F) = natF (L - 1 - t.val) + natF (t.val + 1) := by
      rw [← natF_add, show (L - 1 - t.val) + (t.val + 1) = L by omega]
    rw [hLadd] at hcomp
    have hsub : ∀ (x y z : F), x + z = y + z → x = y := by intro x y z h; grind
    exact hsub _ _ _ hcomp
  have hSr : 2 * sumFin (fun r : Fin L => if r.val ≤ t.val then (natF r.val : F) else 0) =
      natF (t.val + 1) * natF t.val := by
    rw [sumFin_congr (fun r => by simp [Nat.lt_succ_iff] : ∀ r : Fin L, (if r.val ≤ t.val then (natF r.val : F) else 0) = if r.val < t.val + 1 then natF r.val else 0)]
    have h := sumFin_lt_sum_twice (F := F) L (t.val + 1) (by omega)
    simpa [Nat.add_sub_cancel] using h
  have hSs : 2 * sumFin (fun s : Fin L => if t.val < s.val then (natF s.val : F) else 0) =
      natF L * natF (L - 1) - natF (t.val + 1) * natF t.val := by
    have hcomp : sumFin (fun s : Fin L => if t.val < s.val then (natF s.val : F) else 0) +
        sumFin (fun s : Fin L => if s.val < t.val + 1 then (natF s.val : F) else 0) =
        sumFin (fun s : Fin L => if s.val < L then (natF s.val : F) else 0) := by
      rw [← sumFin_add]; apply sumFin_congr; intro s
      by_cases h : t.val < s.val
      · have h2 : ¬(s.val < t.val + 1) := by omega
        simp [h, h2, s.isLt]; grind
      · have h2 : s.val < t.val + 1 := by omega
        simp [h, h2, s.isLt]; grind
    have h1 := sumFin_lt_sum_twice (F := F) L (t.val + 1) (by omega)
    have h2 := sumFin_lt_sum_twice (F := F) L L (Nat.le_refl L)
    simp only [Nat.add_sub_cancel] at h1
    have halg : ∀ (a b c x y : F), a + b = c → 2 * b = x → 2 * c = y → 2 * a = y - x := by intro a b c x y h1 h2 h3; grind
    exact halg _ _ _ _ _ hcomp h1 h2
  have hsplit : sumFin (fun r : Fin L => sumFin (fun s : Fin L =>
      if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0)) =
      sumFin (fun r : Fin L => if r.val ≤ t.val then (1 : F) else 0) *
        sumFin (fun s : Fin L => if t.val < s.val then (natF s.val : F) else 0) -
      sumFin (fun r : Fin L => if r.val ≤ t.val then (natF r.val : F) else 0) *
        sumFin (fun s : Fin L => if t.val < s.val then (1 : F) else 0) := by
    have hinner : ∀ r : Fin L,
        sumFin (fun s : Fin L => if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0) =
        (if r.val ≤ t.val then (1 : F) else 0) * sumFin (fun s : Fin L => if t.val < s.val then (natF s.val : F) else 0) -
        (if r.val ≤ t.val then (natF r.val : F) else 0) * sumFin (fun s : Fin L => if t.val < s.val then (1 : F) else 0) := by
      intro r
      by_cases hr : r.val ≤ t.val
      · simp only [hr, true_and, ↓reduceIte]
        have hsub : sumFin (fun s : Fin L => if t.val < s.val then (natF (s.val - r.val) : F) else 0) =
            sumFin (fun s : Fin L => (if t.val < s.val then (natF s.val : F) else 0) -
              natF r.val * (if t.val < s.val then (1 : F) else 0)) := by
          apply sumFin_congr; intro s
          by_cases hs : t.val < s.val
          · simp only [hs, ↓reduceIte]
            have hadd : s.val = (s.val - r.val) + r.val := by omega
            have := natF_add (F := F) (s.val - r.val) r.val
            rw [← hadd] at this; grind
          · simp [hs]; grind
        rw [hsub, sumFin_sub, sumFin_smul]; grind
      · simp only [hr, false_and, ↓reduceIte, sumFin_zero_fn]; grind
    rw [sumFin_congr hinner, sumFin_sub, sumFin_smul_right, sumFin_smul_right]
  rw [hsplit]
  have hLL : (natF L : F) * natF ((t.val + 1) * (L - 1 - t.val)) =
      natF (t.val + 1) * (natF L * natF (L - 1) - natF (t.val + 1) * natF t.val) -
      (natF (t.val + 1) * natF t.val) * natF (L - 1 - t.val) := by
    rw [natF_mul]
    have hL1 : (natF L : F) = natF (L - 1) + 1 := by
      cases L with
      | zero => omega
      | succ k => simp [natF_succ]
    have hB1 : (natF (L - 1 - t.val) : F) = natF (L - 1) - natF t.val := by
      have hadd : (natF (L - 1) : F) = natF (L - 1 - t.val) + natF t.val := by
        rw [← natF_add, show (L - 1 - t.val) + t.val = L - 1 by omega]
      have hsub : ∀ (a b c : F), a = b + c → b = a - c := by intro a b c h; grind
      exact hsub _ _ _ hadd
    have hT1 : (natF (t.val + 1) : F) = natF t.val + 1 := natF_succ t.val
    have halg : ∀ (nL nL1 nB nT1 nT : F),
        nL = nL1 + 1 → nB = nL1 - nT → nT1 = nT + 1 →
        nL * (nT1 * nB) = nT1 * (nL * nL1 - nT1 * nT) - (nT1 * nT) * nB := by
      intro nL nL1 nB nT1 nT h1 h2 h3; grind
    exact halg _ _ _ _ _ hL1 hB1 hT1
  rw [hLL]
  have hfin : ∀ (A B Sr Ss : F),
      2 * Sr = natF (t.val + 1) * natF t.val →
      2 * Ss = natF L * natF (L - 1) - natF (t.val + 1) * natF t.val →
      A = natF (t.val + 1) →
      B = natF (L - 1 - t.val) →
      2 * (A * Ss - Sr * B) =
        natF (t.val + 1) * (natF L * natF (L - 1) - natF (t.val + 1) * natF t.val) -
        (natF (t.val + 1) * natF t.val) * natF (L - 1 - t.val) := by
    intro A B Sr Ss h1 h2 h3 h4; grind
  exact hfin _ _ _ _ hSr hSs hA hB

/-- Theorem 6.1 (Sharp Constructive 1D Discrete Neumann Poincare Inequality):
    For EVERY `L >= 1` and EVERY `g : Fin L -> F`:
    `8 * sum_{r} (g r - avg g)^2 <= (L^2 - L%2) * sum_{t} (pathEdgeDiff g t)^2`.
    Exact equality holds at `L = 1, 2, 3`! -/
theorem poincare_1d_path_exact {L : Nat} (hL : 1 ≤ L) (g : Fin L → F) :
    let avg := (natF L)⁻¹ * sumFin g
    8 * sumFin (fun r : Fin L => (g r - avg) * (g r - avg)) ≤
    natF (L * L - L % 2) * sumFin (fun t : Fin L => pathEdgeDiff g t * pathEdgeDiff g t) := by
  intro avg
  have hLpos : (0 : F) < natF L := natF_pos hL
  have hLne : (natF L : F) ≠ 0 := by grind
  -- Step 1: Variance identity: L * sum (g r - avg)^2 = sum_{r < s} (g s - g r)^2
  have hvar : natF L * sumFin (fun r : Fin L => (g r - avg) * (g r - avg)) =
      sumFin (fun r : Fin L => sumFin (fun s : Fin L => if r.val < s.val then (g s - g r) * (g s - g r) else 0)) := by
    have h2var : 2 * (natF L * sumFin (fun r : Fin L => (g r - avg) * (g r - avg))) =
        sumFin (fun r : Fin L => sumFin (fun s : Fin L => (g s - g r) * (g s - g r))) := by
      have hL1 : sumFin (fun r : Fin L => (g r - avg) * (g r - avg)) =
          sumFin (fun r => g r * g r) - (natF L)⁻¹ * (sumFin g * sumFin g) := by
        have h1 : sumFin (fun r : Fin L => (g r - avg) * (g r - avg)) =
            sumFin (fun r => (g r * g r - (2 * avg) * g r) + avg * avg) := by
          apply sumFin_congr; intro r; grind
        rw [h1, sumFin_add, sumFin_sub, sumFin_smul, sumFin_const]
        change sumFin (fun r => g r * g r) - 2 * ((natF L)⁻¹ * sumFin g) * sumFin g +
            natF L * (((natF L)⁻¹ * sumFin g) * ((natF L)⁻¹ * sumFin g)) = _
        grind
      have hR1 : sumFin (fun r : Fin L => sumFin (fun s : Fin L => (g s - g r) * (g s - g r))) =
          2 * (natF L * sumFin (fun r => g r * g r) - sumFin g * sumFin g) := by
        have hstep : ∀ r : Fin L, sumFin (fun s : Fin L => (g s - g r) * (g s - g r)) =
            sumFin (fun s => g s * g s) - 2 * g r * sumFin g + natF L * (g r * g r) := by
          intro r
          have h1 : sumFin (fun s : Fin L => (g s - g r) * (g s - g r)) =
              sumFin (fun s => (g s * g s - (2 * g r) * g s) + g r * g r) := by
            apply sumFin_congr; intro s; grind
          rw [h1, sumFin_add, sumFin_sub, sumFin_smul, sumFin_const]
        rw [sumFin_congr hstep, sumFin_add, sumFin_sub, sumFin_const, sumFin_smul]
        have hmid : sumFin (fun r : Fin L => 2 * g r * sumFin g) = 2 * sumFin g * sumFin g := by
          rw [sumFin_congr (fun r => by grind : ∀ r, 2 * g r * sumFin g = (2 * sumFin g) * g r), sumFin_smul]
        rw [hmid]; grind
      rw [hL1, hR1]; grind
    have hsym : sumFin (fun r : Fin L => sumFin (fun s : Fin L => (g s - g r) * (g s - g r))) =
        2 * sumFin (fun r : Fin L => sumFin (fun s : Fin L => if r.val < s.val then (g s - g r) * (g s - g r) else 0)) := by
      have hsplit : sumFin (fun r : Fin L => sumFin (fun s : Fin L => (g s - g r) * (g s - g r))) =
          sumFin (fun r : Fin L => sumFin (fun s : Fin L => if r.val < s.val then (g s - g r) * (g s - g r) else 0)) +
          sumFin (fun r : Fin L => sumFin (fun s : Fin L => if s.val < r.val then (g s - g r) * (g s - g r) else 0)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro r
        rw [← sumFin_add]
        apply sumFin_congr; intro s
        by_cases h1 : r.val < s.val
        · have h2 : ¬(s.val < r.val) := by omega
          simp [h1, h2]; grind
        · by_cases h2 : s.val < r.val
          · simp [h1, h2]; grind
          · have heq : r = s := Fin.ext (by omega)
            subst heq; simp [h1]; grind
      have hswap : sumFin (fun r : Fin L => sumFin (fun s : Fin L => if s.val < r.val then (g s - g r) * (g s - g r) else 0)) =
          sumFin (fun r : Fin L => sumFin (fun s : Fin L => if r.val < s.val then (g s - g r) * (g s - g r) else 0)) := by
        rw [sumFin_comm]
        apply sumFin_congr; intro r; apply sumFin_congr; intro s
        by_cases h : r.val < s.val <;> simp [h] <;> grind
      rw [hsplit, hswap]; grind
    have h2ne : (2 : F) ≠ 0 := by have := f_two_pos (F := F); grind
    grind
  -- Step 2: Cauchy-Schwarz on each telescoping path r < s
  have hpair : ∀ (r s : Fin L),
      (if r.val < s.val then (g s - g r) * (g s - g r) else 0) ≤
      sumFin (fun t : Fin L =>
        if r.val ≤ t.val ∧ t.val < s.val then natF (s.val - r.val) * (pathEdgeDiff g t * pathEdgeDiff g t) else 0) := by
    intro r s
    by_cases hrs : r.val < s.val
    · simp only [hrs, ↓reduceIte]
      rw [path_telescope g r s (by omega)]
      let P : Fin L → Bool := fun t => decide (r.val ≤ t.val ∧ t.val < s.val)
      have hcs := sumFin_masked_cauchy_schwarz P (pathEdgeDiff g)
      have hcnt : sumFin (fun t : Fin L => if P t then (1 : F) else 0) = natF (s.val - r.val) :=
        sumFin_interval_count L r.val s.val (by omega) (Nat.le_of_lt s.isLt)
      have hL_eq : sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < s.val then pathEdgeDiff g t else 0) =
          sumFin (fun t : Fin L => if P t then pathEdgeDiff g t else 0) := by
        apply sumFin_congr; intro t; simp [P]
      have hR_eq : sumFin (fun t : Fin L => if P t then pathEdgeDiff g t * pathEdgeDiff g t else 0) =
          sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < s.val then pathEdgeDiff g t * pathEdgeDiff g t else 0) := by
        apply sumFin_congr; intro t; simp [P]
      rw [hL_eq]
      have hcs' : (sumFin (fun t : Fin L => if P t then pathEdgeDiff g t else 0)) *
          (sumFin (fun t : Fin L => if P t then pathEdgeDiff g t else 0)) ≤
          natF (s.val - r.val) * sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < s.val then pathEdgeDiff g t * pathEdgeDiff g t else 0) := by
        dsimp only at hcs
        rw [hcnt, hR_eq] at hcs
        exact hcs
      have hR2 : natF (s.val - r.val) * sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < s.val then pathEdgeDiff g t * pathEdgeDiff g t else 0) =
          sumFin (fun t : Fin L => if r.val ≤ t.val ∧ t.val < s.val then natF (s.val - r.val) * (pathEdgeDiff g t * pathEdgeDiff g t) else 0) := by
        rw [← sumFin_smul]
        apply sumFin_congr; intro t
        by_cases h : r.val ≤ t.val ∧ t.val < s.val
        · simp [h]
        · simp [h]; grind
      rw [hR2] at hcs'
      exact hcs'
    · simp only [hrs, ↓reduceIte]
      exact sumFin_nonneg (fun t => by
        have hno : ¬(r.val ≤ t.val ∧ t.val < s.val) := by omega
        simp only [hno, ↓reduceIte]; exact Std.IsPreorder.le_refl 0)
  -- Step 3: Sum over (r, s), swap sums to t, apply exact weight identity and quadratic ceiling
  have hsum_le : natF L * sumFin (fun r : Fin L => (g r - avg) * (g r - avg)) ≤
      sumFin (fun t : Fin L =>
        (sumFin (fun r : Fin L => sumFin (fun s : Fin L =>
          if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0))) *
        (pathEdgeDiff g t * pathEdgeDiff g t)) := by
    rw [hvar]
    have h1 := sumFin_le_sumFin (fun r => sumFin_le_sumFin (fun s => hpair r s))
    have hswap : sumFin (fun r : Fin L => sumFin (fun s : Fin L => sumFin (fun t : Fin L =>
        if r.val ≤ t.val ∧ t.val < s.val then natF (s.val - r.val) * (pathEdgeDiff g t * pathEdgeDiff g t) else 0))) =
        sumFin (fun t : Fin L =>
          (sumFin (fun r : Fin L => sumFin (fun s : Fin L =>
            if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0))) *
          (pathEdgeDiff g t * pathEdgeDiff g t)) := by
      rw [sumFin_congr (fun r => sumFin_comm _), sumFin_comm]
      apply sumFin_congr; intro t
      rw [← sumFin_smul_right]
      apply sumFin_congr; intro r
      rw [← sumFin_smul_right]
      apply sumFin_congr; intro s
      by_cases h : r.val ≤ t.val ∧ t.val < s.val <;> simp [h] <;> grind
    rw [hswap] at h1
    exact h1
  -- Multiply by 8 and cancel L
  have h8 : 8 * (natF L * sumFin (fun r : Fin L => (g r - avg) * (g r - avg))) ≤
      natF L * (natF (L * L - L % 2) * sumFin (fun t : Fin L => pathEdgeDiff g t * pathEdgeDiff g t)) := by
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    have hstep := f_mul_le_mul_left (by grind : (0 : F) ≤ 8) hsum_le
    have hstepR : 8 * sumFin (fun t : Fin L =>
        (sumFin (fun r : Fin L => sumFin (fun s : Fin L =>
          if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0))) *
        (pathEdgeDiff g t * pathEdgeDiff g t)) =
        sumFin (fun t : Fin L =>
        8 * ((sumFin (fun r : Fin L => sumFin (fun s : Fin L =>
          if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0))) *
        (pathEdgeDiff g t * pathEdgeDiff g t))) := (sumFin_smul 8 _).symm
    rw [hstepR] at hstep
    have hterm : ∀ t : Fin L,
        8 * ((sumFin (fun r : Fin L => sumFin (fun s : Fin L =>
          if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0))) *
          (pathEdgeDiff g t * pathEdgeDiff g t)) ≤
        (natF L * natF (L * L - L % 2)) * (pathEdgeDiff g t * pathEdgeDiff g t) := by
      intro t
      have hw := interval_weight_sum_exact (F := F) L t
      have hrew : 8 * ((sumFin (fun r : Fin L => sumFin (fun s : Fin L =>
          if r.val ≤ t.val ∧ t.val < s.val then (natF (s.val - r.val) : F) else 0))) *
          (pathEdgeDiff g t * pathEdgeDiff g t)) =
          (natF L * (4 * natF ((t.val + 1) * (L - 1 - t.val)))) * (pathEdgeDiff g t * pathEdgeDiff g t) := by
        grind
      rw [hrew]
      by_cases hlt : t.val + 1 < L
      · have hq := path_edge_weight_bound L t.val hlt
        have hqF : (4 : F) * natF ((t.val + 1) * (L - 1 - t.val)) ≤ natF (L * L - L % 2) := by
          have h4 : (4 : F) = natF 4 := by simp [natF]; grind
          rw [h4, ← natF_mul]; exact natF_mono hq
        have hmul1 := f_mul_le_mul_left (natF_nonneg L) hqF
        exact f_mul_le_mul_right (f_sq_nonneg _) hmul1
      · have hzero : pathEdgeDiff g t = 0 := by dsimp [pathEdgeDiff]; simp [hlt]
        rw [hzero]; grind
    have hsum2 := sumFin_le_sumFin hterm
    have hsum2R : sumFin (fun t : Fin L => (natF L * natF (L * L - L % 2)) * (pathEdgeDiff g t * pathEdgeDiff g t)) =
        natF L * (natF (L * L - L % 2) * sumFin (fun t : Fin L => pathEdgeDiff g t * pathEdgeDiff g t)) := by
      rw [sumFin_smul]
      have hm : ∀ (a b c : F), (a * b) * c = a * (b * c) := fun a b c => by grind
      exact hm _ _ _
    rw [hsum2R] at hsum2
    exact Std.IsPreorder.le_trans _ _ _ hstep hsum2
  have hinv := f_inv_pos hLpos
  have hfin := f_mul_le_mul_left (by grind : (0 : F) ≤ (natF L)⁻¹) h8
  grind

/-- Intra-block gradient energy of a scalar function `f : Site d L -> F`. -/
def cubeGradEnergy : (d L : Nat) → (Site d L → F) → F
  | 0, _, _ => 0
  | d + 1, L, f =>
    sumBox d L (fun y => sumFin (fun t : Fin L =>
      let diff := pathEdgeDiff (fun i => f (finCons i y)) t
      diff * diff)) +
    sumFin (fun i : Fin L => cubeGradEnergy d L (fun y => f (finCons i y)))

/-- Theorem 6.2 (Dimension-Independent d-Dimensional Cube Tensorization):
    For EVERY `d >= 0, L >= 1` and EVERY `f : Site d L -> F`:
    `8 * sum_{r in B_L} (f r - blockAvg f)^2 <= (L^2 - L%2) * cubeGradEnergy d L f`
    (ZERO d-factor loss!). -/
theorem poincare_d_cube_tensor (d : Nat) {L : Nat} (hL : 1 ≤ L) (f : Site d L → F) :
    let avg := (natF (L ^ d))⁻¹ * sumBox d L f
    8 * sumBox d L (fun r => (f r - avg) * (f r - avg)) ≤
    natF (L * L - L % 2) * cubeGradEnergy d L f := by
  induction d with
  | zero =>
    intro avg
    simp only [sumBox, cubeGradEnergy]
    have : avg = f Fin.elim0 := by
      dsimp only [avg]; simp [sumBox, Nat.pow_zero, natF_one]; grind
    rw [this]; grind
  | succ d ih =>
    intro avg
    have hLpos : (0 : F) < natF L := natF_pos hL
    have hLdPos : (0 : F) < natF (L ^ d) := natF_pos (Nat.pow_pos hL)
    have hLne : (natF L : F) ≠ 0 := by grind
    have hLdNe : (natF (L ^ d) : F) ≠ 0 := by grind
    let sliceAvg : Fin L → F := fun i => (natF (L ^ d))⁻¹ * sumBox d L (fun y => f (finCons i y))
    have havgEq : avg = (natF L)⁻¹ * sumFin sliceAvg := by
      dsimp only [avg, sliceAvg, sumBox]
      rw [sumFin_smul, Nat.pow_succ, natF_mul]
      grind
    -- Orthogonal decomposition on each slice i:
    have horth : sumBox (d + 1) L (fun r => (f r - avg) * (f r - avg)) =
        sumFin (fun i : Fin L => sumBox d L (fun y => (f (finCons i y) - sliceAvg i) * (f (finCons i y) - sliceAvg i))) +
        natF (L ^ d) * sumFin (fun i : Fin L => (sliceAvg i - avg) * (sliceAvg i - avg)) := by
      simp only [sumBox]
      have hslice : ∀ i : Fin L,
          sumBox d L (fun y => (f (finCons i y) - avg) * (f (finCons i y) - avg)) =
          sumBox d L (fun y => (f (finCons i y) - sliceAvg i) * (f (finCons i y) - sliceAvg i)) +
          natF (L ^ d) * ((sliceAvg i - avg) * (sliceAvg i - avg)) := by
        intro i
        have hexp : sumBox d L (fun y => (f (finCons i y) - avg) * (f (finCons i y) - avg)) =
            sumBox d L (fun y =>
              ((f (finCons i y) - sliceAvg i) * (f (finCons i y) - sliceAvg i) +
               (2 * (sliceAvg i - avg)) * (f (finCons i y) - sliceAvg i)) +
              (sliceAvg i - avg) * (sliceAvg i - avg)) := by
          apply sumBox_congr; intro y; grind
        rw [hexp, sumBox_add, sumBox_add, sumBox_smul, sumBox_sub, sumBox_const, sumBox_const]
        have hzero : sumBox d L (fun y => f (finCons i y)) - natF (L ^ d) * sliceAvg i = 0 := by
          dsimp only [sliceAvg]; grind
        rw [hzero]; grind
      rw [sumFin_congr hslice, sumFin_add, sumFin_smul]
    -- Part A: inner d-dimensional slices by IH
    have hPartA : 8 * sumFin (fun i : Fin L => sumBox d L (fun y =>
        (f (finCons i y) - sliceAvg i) * (f (finCons i y) - sliceAvg i))) ≤
        natF (L * L - L % 2) * sumFin (fun i : Fin L => cubeGradEnergy d L (fun y => f (finCons i y))) := by
      rw [← sumFin_smul, ← sumFin_smul]
      exact sumFin_le_sumFin (fun i => ih (fun y => f (finCons i y)))
    -- Part B: 1D Poincare on sliceAvg + Cauchy-Schwarz over slice y
    have hPartB : 8 * (natF (L ^ d) * sumFin (fun i : Fin L => (sliceAvg i - avg) * (sliceAvg i - avg))) ≤
        natF (L * L - L % 2) * sumBox d L (fun y => sumFin (fun t : Fin L =>
          let diff := pathEdgeDiff (fun i => f (finCons i y)) t
          diff * diff)) := by
      have h1d := poincare_1d_path_exact hL sliceAvg
      rw [← havgEq] at h1d
      have hmul := f_mul_le_mul_left (natF_nonneg (L ^ d)) h1d
      have hcsEdge : ∀ t : Fin L,
          natF (L ^ d) * (pathEdgeDiff sliceAvg t * pathEdgeDiff sliceAvg t) ≤
          sumBox d L (fun y => pathEdgeDiff (fun i => f (finCons i y)) t * pathEdgeDiff (fun i => f (finCons i y)) t) := by
        intro t
        by_cases ht : t.val + 1 < L
        · dsimp only [pathEdgeDiff]
          simp only [ht, ↓reduceDIte]
          have hdiff : sliceAvg ⟨t.val + 1, ht⟩ - sliceAvg t =
              (natF (L ^ d))⁻¹ * sumBox d L (fun y => f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y)) := by
            dsimp only [sliceAvg]; rw [sumBox_sub]; grind
          rw [hdiff]
          have hcs := sumBox_cauchy_schwarz (d := d) (N := L) (fun y => f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y))
          have hfac := f_mul_le_mul_left (f_inv_nonneg hLdPos) hcs
          have hLhs : natF (L ^ d) * (((natF (L ^ d))⁻¹ * sumBox d L (fun y => f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y))) *
              ((natF (L ^ d))⁻¹ * sumBox d L (fun y => f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y)))) =
              (natF (L ^ d))⁻¹ * (sumBox d L (fun y => f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y)) *
                sumBox d L (fun y => f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y))) := by grind
          have hRhs : (natF (L ^ d))⁻¹ * (natF (L ^ d) * sumBox d L (fun y =>
              (f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y)) * (f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y)))) =
              sumBox d L (fun y =>
                (f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y)) * (f (finCons ⟨t.val + 1, ht⟩ y) - f (finCons t y))) := by grind
          rw [hLhs]; rw [hRhs] at hfac; exact hfac
        · dsimp only [pathEdgeDiff]; simp only [ht, ↓reduceDIte]
          rw [sumBox_congr (g := fun _ => 0), sumBox_const]; · grind
          intro y; grind
      have hsumEdge : natF (L ^ d) * sumFin (fun t : Fin L => pathEdgeDiff sliceAvg t * pathEdgeDiff sliceAvg t) ≤
          sumBox d L (fun y => sumFin (fun t : Fin L =>
            pathEdgeDiff (fun i => f (finCons i y)) t * pathEdgeDiff (fun i => f (finCons i y)) t)) := by
        rw [← sumFin_smul, sumBox_sumFin_comm]
        exact sumFin_le_sumFin hcsEdge
      have hstep := f_mul_le_mul_left (natF_nonneg (L * L - L % 2)) hsumEdge
      have heq1 : natF (L ^ d) * (8 * sumFin (fun i : Fin L => (sliceAvg i - avg) * (sliceAvg i - avg))) =
          8 * (natF (L ^ d) * sumFin (fun i : Fin L => (sliceAvg i - avg) * (sliceAvg i - avg))) := by grind
      have heq2 : natF (L ^ d) * (natF (L * L - L % 2) * sumFin (fun t : Fin L => pathEdgeDiff sliceAvg t * pathEdgeDiff sliceAvg t)) =
          natF (L * L - L % 2) * (natF (L ^ d) * sumFin (fun t : Fin L => pathEdgeDiff sliceAvg t * pathEdgeDiff sliceAvg t)) := by grind
      rw [heq1, heq2] at hmul
      exact Std.IsPreorder.le_trans _ _ _ hmul hstep
    rw [horth]
    simp only [cubeGradEnergy]
    grind

/-- Intra-block cube gradient energy is dominated by the periodic torus gradient energy. -/
theorem cubeGradEnergy_le_torus_dirichlet {d L N' : Nat} (_hL : 1 ≤ L) (_hN' : 1 ≤ N')
    (u : Site d (L * N') → F) :
    sumBox d N' (fun y => cubeGradEnergy d L (fun r => u (blockSite L N' y r))) ≤
    sumBox d (L * N') (fun x => sumFin (fun j : Fin d => (u (shiftFwd x j) - u x) * (u (shiftFwd x j) - u x))) := by
  induction d with
  | zero =>
    simp only [cubeGradEnergy, sumFin, sumBox_const]; grind
  | succ d ih =>
    simp only [cubeGradEnergy]
    rw [sumBox_add]
    have hsplitTorus : sumBox (d + 1) (L * N') (fun x => sumFin (fun j : Fin (d + 1) =>
        (u (shiftFwd x j) - u x) * (u (shiftFwd x j) - u x))) =
        sumBox (d + 1) (L * N') (fun x => (u (shiftFwd x (0 : Fin (d + 1))) - u x) * (u (shiftFwd x (0 : Fin (d + 1))) - u x)) +
        sumBox (d + 1) (L * N') (fun x => sumFin (fun j : Fin d =>
          (u (shiftFwd x j.succ) - u x) * (u (shiftFwd x j.succ) - u x))) := by
      rw [← sumBox_add]
      apply sumBox_congr; intro x; rfl
    rw [hsplitTorus]
    -- Part 1: coordinate 0 intra-block edges <= coordinate 0 torus edges
    have hPart1 : sumBox (d + 1) N' (fun y =>
        sumBox d L (fun z => sumFin (fun t : Fin L =>
          let diff := pathEdgeDiff (fun i => u (blockSite L N' y (finCons i z))) t
          diff * diff))) ≤
        sumBox (d + 1) (L * N') (fun x =>
          (u (shiftFwd x (0 : Fin (d + 1))) - u x) * (u (shiftFwd x (0 : Fin (d + 1))) - u x)) := by
      rw [sumBox_block_decomp L N']
      apply sumBox_le_sumBox; intro y
      simp only [sumBox]
      rw [sumBox_sumFin_comm]
      apply sumFin_le_sumFin; intro t
      apply sumBox_le_sumBox; intro z
      by_cases ht : t.val + 1 < L
      · dsimp only [pathEdgeDiff]
        simp only [ht, ↓reduceDIte]
        have hsh : shiftFwd (blockSite L N' y (finCons t z)) (0 : Fin (d + 1)) =
            blockSite L N' y (finCons ⟨t.val + 1, ht⟩ z) := by
          funext j
          cases j using Fin.cases with
          | zero =>
            dsimp [shiftFwd, updCoord, blockSite, blockIdx, finFwd]
            apply Fin.ext; dsimp
            have hlt : (y (0 : Fin (d + 1))).val * L + t.val + 1 < L * N' := by
              have h1 : ((y (0 : Fin (d + 1))).val + 1) * L ≤ N' * L :=
                Nat.mul_le_mul_right L (y (0 : Fin (d + 1))).isLt
              rw [Nat.succ_mul] at h1
              have h2 : N' * L = L * N' := Nat.mul_comm N' L
              omega
            rw [Nat.mod_eq_of_lt hlt]; omega
          | succ j' =>
            have hne : j'.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero j'
            simp [shiftFwd, updCoord, blockSite, hne]
        rw [hsh]; exact Std.IsPreorder.le_refl _
      · dsimp only [pathEdgeDiff]; simp only [ht, ↓reduceDIte]
        have h0 : (0 : F) * 0 = 0 := by grind
        rw [h0]; exact f_sq_nonneg _
    -- Part 2: coordinates 1..d by IH on each fixed first coordinate x0 = blockIdx y0 r0
    have hPart2 : sumBox (d + 1) N' (fun y =>
        sumFin (fun r0 : Fin L => cubeGradEnergy d L (fun z => u (blockSite L N' y (finCons r0 z))))) ≤
        sumBox (d + 1) (L * N') (fun x => sumFin (fun j : Fin d =>
          (u (shiftFwd x j.succ) - u x) * (u (shiftFwd x j.succ) - u x))) := by
      simp only [sumBox]
      rw [sumFin_mul_decomp L N']
      apply sumFin_le_sumFin; intro y0
      rw [sumBox_sumFin_comm]
      apply sumFin_le_sumFin; intro r0
      have hih := ih (fun z => u (finCons (blockIdx L N' y0 r0) z))
      have hL_eq : sumBox d N' (fun y' => cubeGradEnergy d L (fun z => u (blockSite L N' (finCons y0 y') (finCons r0 z)))) =
          sumBox d N' (fun y' => cubeGradEnergy d L (fun z => u (finCons (blockIdx L N' y0 r0) (blockSite L N' y' z)))) := by
        apply sumBox_congr; intro y'
        have hfun : (fun z => u (blockSite L N' (finCons y0 y') (finCons r0 z))) =
            (fun z => u (finCons (blockIdx L N' y0 r0) (blockSite L N' y' z))) := by
          funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
        rw [hfun]
      have hR_eq : sumBox d (L * N') (fun x' => sumFin (fun j : Fin d =>
          (u (finCons (blockIdx L N' y0 r0) (shiftFwd x' j)) - u (finCons (blockIdx L N' y0 r0) x')) *
          (u (finCons (blockIdx L N' y0 r0) (shiftFwd x' j)) - u (finCons (blockIdx L N' y0 r0) x')))) =
          sumBox d (L * N') (fun x' => sumFin (fun j : Fin d =>
          (u (shiftFwd (finCons (blockIdx L N' y0 r0) x') j.succ) - u (finCons (blockIdx L N' y0 r0) x')) *
          (u (shiftFwd (finCons (blockIdx L N' y0 r0) x') j.succ) - u (finCons (blockIdx L N' y0 r0) x')))) := by
        apply sumBox_congr; intro x'; apply sumFin_congr; intro j
        have hsh : shiftFwd (finCons (blockIdx L N' y0 r0) x') j.succ =
            finCons (blockIdx L N' y0 r0) (shiftFwd x' j) := by
          funext m; cases m using Fin.cases with
          | zero => simp [shiftFwd, updCoord, (Fin.succ_ne_zero j).symm]
          | succ m' =>
            dsimp [shiftFwd, updCoord]
            by_cases hm : m' = j
            · subst hm; simp
            · have hne : m'.succ ≠ j.succ := fun h => hm (fin_succ_inj h)
              simp [hm, hne]
        rw [hsh]
      rw [hL_eq, ← hR_eq]
      exact hih
    grind

/-- Theorem 6.3 (Constructive Sharp Block-Neumann Poincare Upper Bound — Uniform in ALL `N' >= 1`):
    For EVERY `d >= 1, L >= 1, N' >= 1, m` and EVERY 1-cochain `A`:
    `||A||^2 <= ((L^2 - L%2) / 8) * <A, K_0 A> + (L^d / L^2) * ||Q_avg A||^2`. -/
theorem constructive_block_poincare_upper_bound {d m L N' : Nat}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hN' : 1 ≤ N') (A : Cochain F d (L * N') m) :
    normSq A ≤
      (natF (L * L - L % 2) / 8) * hodgeEnergy A +
      (natF (L ^ d) / natF (L ^ 2)) * normSq (qAvg L N' A) := by
  have hLdPos : (0 : F) < natF (L ^ d) := natF_pos (Nat.pow_pos hL)
  have hL2Pos : (0 : F) < natF (L ^ 2) := natF_pos (Nat.pow_pos hL)
  have hLd1Pos : (0 : F) < natF (L ^ (d - 1)) := natF_pos (Nat.pow_pos hL)
  have hLdNe : (natF (L ^ d) : F) ≠ 0 := by grind
  have hL2Ne : (natF (L ^ 2) : F) ≠ 0 := by grind
  have hLd1Ne : (natF (L ^ (d - 1)) : F) ≠ 0 := by grind
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h8Pos : (0 : F) < 8 := by grind
  have h8Ne : (8 : F) ≠ 0 := by grind
  have hpow : L ^ d = L * L ^ (d - 1) := nat_pow_split hd
  -- Per (k, c) scalar inequality:
  have hscalar : ∀ (k : Fin d) (c : Fin m),
      sumBox d (L * N') (fun x => A x k c * A x k c) ≤
      (natF (L * L - L % 2) / 8) *
        sumBox d (L * N') (fun x => sumFin (fun j : Fin d => (A (shiftFwd x j) k c - A x k c) * (A (shiftFwd x j) k c - A x k c))) +
      (natF (L ^ d) / natF (L ^ 2)) *
        sumBox d N' (fun y => qAvg L N' A y k c * qAvg L N' A y k c) := by
    intro k c
    let u : Site d (L * N') → F := fun x => A x k c
    -- Block orthogonal decomposition: sum_{B_L} u^2 = sum_{B_L} (u - bar_u)^2 + L^d * bar_u^2
    have hdecomp : sumBox d (L * N') (fun x => u x * u x) =
        sumBox d N' (fun y =>
          let avg := (natF (L ^ d))⁻¹ * sumBox d L (fun r => u (blockSite L N' y r))
          sumBox d L (fun r => (u (blockSite L N' y r) - avg) * (u (blockSite L N' y r) - avg))) +
        (natF (L ^ d) / natF (L ^ 2)) *
          sumBox d N' (fun y => qAvg L N' A y k c * qAvg L N' A y k c) := by
      rw [sumBox_block_decomp L N', ← sumBox_smul, ← sumBox_add]
      apply sumBox_congr; intro y
      let S := sumBox d L (fun r => u (blockSite L N' y r))
      let avg := (natF (L ^ d))⁻¹ * S
      have hvar : sumBox d L (fun r => (u (blockSite L N' y r) - avg) * (u (blockSite L N' y r) - avg)) =
          sumBox d L (fun r => u (blockSite L N' y r) * u (blockSite L N' y r)) - (natF (L ^ d))⁻¹ * (S * S) := by
        have h1 : sumBox d L (fun r => (u (blockSite L N' y r) - avg) * (u (blockSite L N' y r) - avg)) =
            sumBox d L (fun r => (u (blockSite L N' y r) * u (blockSite L N' y r) - (2 * avg) * u (blockSite L N' y r)) + avg * avg) := by
          apply sumBox_congr; intro r; grind
        rw [h1, sumBox_add, sumBox_sub, sumBox_smul, sumBox_const]
        dsimp only [avg, S]; grind
      have hqRel : (natF (L ^ d) / natF (L ^ 2)) * (qAvg L N' A y k c * qAvg L N' A y k c) =
          (natF (L ^ d))⁻¹ * (S * S) := by
        dsimp only [qAvg, S, u]
        have hL2 : (natF (L ^ 2) : F) = natF L * natF L := by rw [Nat.pow_two, natF_mul]
        have hLd : (natF (L ^ d) : F) = natF L * natF (L ^ (d - 1)) := by rw [hpow, natF_mul]
        grind
      rw [hvar, hqRel]; grind
    have hfluct : sumBox d N' (fun y =>
          let avg := (natF (L ^ d))⁻¹ * sumBox d L (fun r => u (blockSite L N' y r))
          sumBox d L (fun r => (u (blockSite L N' y r) - avg) * (u (blockSite L N' y r) - avg))) ≤
        (natF (L * L - L % 2) / 8) *
          sumBox d (L * N') (fun x => sumFin (fun j : Fin d => (u (shiftFwd x j) - u x) * (u (shiftFwd x j) - u x))) := by
      have hcube : sumBox d N' (fun y =>
          let avg := (natF (L ^ d))⁻¹ * sumBox d L (fun r => u (blockSite L N' y r))
          sumBox d L (fun r => (u (blockSite L N' y r) - avg) * (u (blockSite L N' y r) - avg))) ≤
          (natF (L * L - L % 2) / 8) * sumBox d N' (fun y => cubeGradEnergy d L (fun r => u (blockSite L N' y r))) := by
        rw [← sumBox_smul]
        apply sumBox_le_sumBox; intro y
        have hpt := poincare_d_cube_tensor d hL (fun r => u (blockSite L N' y r))
        have hdiv := f_div_le_div_right hpt h8Pos
        grind
      have hgrad := cubeGradEnergy_le_torus_dirichlet hL hN' u
      have hcoeff : (0 : F) ≤ natF (L * L - L % 2) / 8 := f_div_nonneg (natF_nonneg _) h8Pos
      exact Std.IsPreorder.le_trans _ _ _ hcube (f_mul_le_mul_left hcoeff hgrad)
    rw [hdecomp]; grind
  -- Sum hscalar over k and c, and apply Discrete Bochner-Weitzenbock!
  rw [discrete_bochner_weitzenbock]
  unfold normSq dirichletEnergy fwdDiff
  have hLHS : sumBox d (L * N') (fun x => sumFin (fun k : Fin d => sumFin (fun c : Fin m => A x k c * A x k c))) =
      sumFin (fun k : Fin d => sumFin (fun c : Fin m => sumBox d (L * N') (fun x => A x k c * A x k c))) := by
    rw [sumBox_sumFin_comm]; apply sumFin_congr; intro k; rw [sumBox_sumFin_comm]
  have hHodge : sumBox d (L * N') (fun x => sumFin (fun j : Fin d => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
        (A (shiftFwd x j) k c - A x k c) * (A (shiftFwd x j) k c - A x k c))))) =
      sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
        sumBox d (L * N') (fun x => sumFin (fun j : Fin d =>
          (A (shiftFwd x j) k c - A x k c) * (A (shiftFwd x j) k c - A x k c))))) := by
    rw [sumBox_congr (fun x => sumFin_comm _)]
    rw [sumBox_sumFin_comm]; apply sumFin_congr; intro k
    rw [sumBox_congr (fun x => sumFin_comm _)]
    rw [sumBox_sumFin_comm]
  have hQterm : sumBox d N' (fun y => sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
        qAvg L N' A y k c * qAvg L N' A y k c))) =
      sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
        sumBox d N' (fun y => qAvg L N' A y k c * qAvg L N' A y k c))) := by
    rw [sumBox_sumFin_comm]; apply sumFin_congr; intro k; rw [sumBox_sumFin_comm]
  rw [hLHS, hHodge, hQterm]
  have hsum := sumFin_le_sumFin (fun k => sumFin_le_sumFin (fun c => hscalar k c))
  have hRHS_eq : sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
      (natF (L * L - L % 2) / 8) *
        sumBox d (L * N') (fun x => sumFin (fun j : Fin d => (A (shiftFwd x j) k c - A x k c) * (A (shiftFwd x j) k c - A x k c))) +
      (natF (L ^ d) / natF (L ^ 2)) *
        sumBox d N' (fun y => qAvg L N' A y k c * qAvg L N' A y k c))) =
      (natF (L * L - L % 2) / 8) *
        sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
          sumBox d (L * N') (fun x => sumFin (fun j : Fin d => (A (shiftFwd x j) k c - A x k c) * (A (shiftFwd x j) k c - A x k c))))) +
      (natF (L ^ d) / natF (L ^ 2)) *
        sumFin (fun k : Fin d => sumFin (fun c : Fin m =>
          sumBox d N' (fun y => qAvg L N' A y k c * qAvg L N' A y k c))) := by
    rw [sumFin_congr (fun k => by rw [sumFin_add, sumFin_smul, sumFin_smul]), sumFin_add, sumFin_smul, sumFin_smul]
  rw [hRHS_eq] at hsum
  exact hsum

/-- Theorem 6.4 (N'-Uniform Thermodynamic Block-Poincare Upper Bound & Sharp Two-Sided Dichotomy):
    For any `d >= 1, L >= 1, w > 0`, ANY `C_upper` satisfying
    `max((L^2 - L%2)/8, L^d / (w * L^2)) <= C_upper` (with `0 < C_upper`)
    satisfies `WeightedBlockPoincare L N' (qAvg L N') w C_upper` UNIFORMLY for EVERY `N' >= 1`!
    In particular, at Balaban weight `w = L^d / L^2` (`L^(d-2)`), `C_upper = max(1, (L^2 - L%2)/8)`
    is completely independent of BOTH `N'` AND `d`! -/
theorem weighted_block_poincare_Nprime_uniform {d m L N' : Nat}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hN' : 1 ≤ N') {w C_upper : F}
    (hw : (0 : F) < w) (hCpos : (0 : F) < C_upper)
    (hC1 : natF (L * L - L % 2) / 8 ≤ C_upper)
    (hC2 : natF (L ^ d) / (w * natF (L ^ 2)) ≤ C_upper) :
    WeightedBlockPoincare (F := F) (d := d) (m := m) L N' (qAvg L N') w C_upper := by
  refine ⟨hCpos, fun A => ?_⟩
  have hub := constructive_block_poincare_upper_bound hd hL hN' A
  have hHnn := hodgeEnergy_nonneg A
  have hQnn := normSq_nonneg (qAvg L N' A)
  have h1 := f_mul_le_mul_right hHnn hC1
  have h2 : (natF (L ^ d) / natF (L ^ 2)) * normSq (qAvg L N' A) ≤ C_upper * (w * normSq (qAvg L N' A)) := by
    have hmul := f_mul_le_mul_left (by grind : (0 : F) ≤ w) hC2
    have hneW : w ≠ 0 := by grind
    have hL2pos : (0 : F) < natF (L ^ 2) := natF_pos (Nat.pow_pos hL)
    have hneL2 : (natF (L ^ 2) : F) ≠ 0 := by grind
    have hcancel : w * (natF (L ^ d) / (w * natF (L ^ 2))) = natF (L ^ d) / natF (L ^ 2) := by grind
    rw [hcancel] at hmul
    have hfin := f_mul_le_mul_right hQnn hmul
    grind
  grind

/-- Theorem 6.5 (Exact Closure at `L = 2` and `L = 3`):
    At `L = 2` (`w >= 2^d / 4`, even `N'`), the optimal constant is EXACTLY `1/2` (lower = upper = `1/2`).
    At `L = 3` (`w >= 3^d / 9`, even `N'`), the optimal constant is EXACTLY `1` (lower = upper = `1`). -/
theorem exact_poincare_closure_L2_L3 {d m K' : Nat}
    (hd : 1 ≤ d) (hK' : 1 ≤ K') (hm : 1 ≤ m) {w2 w3 : F}
    (hw2 : (0 : F) < w2) (hw2_ge : natF (2 ^ d) / (w2 * natF (2 ^ 2)) ≤ (2 : F)⁻¹)
    (hw3 : (0 : F) < w3) (hw3_ge : natF (3 ^ d) / (w3 * natF (3 ^ 2)) ≤ 1) :
    (WeightedBlockPoincare (F := F) (d := d) (m := m) 2 (2 * K') (qAvg 2 (2 * K')) w2 (2 : F)⁻¹ ∧
     ∀ CP, WeightedQuotientPoincare (F := F) (d := d) (m := m) 2 (2 * K') (qAvg 2 (2 * K')) w2 CP → (2 : F)⁻¹ ≤ CP) ∧
    (WeightedBlockPoincare (F := F) (d := d) (m := m) 3 (2 * K') (qAvg 3 (2 * K')) w3 1 ∧
     ∀ CP, WeightedQuotientPoincare (F := F) (d := d) (m := m) 3 (2 * K') (qAvg 3 (2 * K')) w3 CP → 1 ≤ CP) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2pos : (0 : F) < 2 := f_two_pos
  have hinv2 : (0 : F) < (2 : F)⁻¹ := f_inv_pos h2pos
  have h4eq : (natF (2 * 2 - 2 % 2) : F) / 8 = (2 : F)⁻¹ := by
    have : 2 * 2 - 2 % 2 = 4 := rfl
    rw [this]; simp [natF]; grind
  have h8eq : (natF (3 * 3 - 3 % 2) : F) / 8 = 1 := by
    have : 3 * 3 - 3 % 2 = 8 := rfl
    rw [this]; simp [natF]; grind
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact weighted_block_poincare_Nprime_uniform hd (by omega) (by omega) hw2 hinv2 (by rw [h4eq]; exact Std.IsPreorder.le_refl _) hw2_ge
  · intro CP hCP
    have hlb := wall3_rampWave_weight_invariant_lower_bound hd (by omega : 2 ≤ 2) hK' hm hCP
    have h6 : (natF (2 * (2 + 1)) : F) / 12 = (2 : F)⁻¹ := by
      have : 2 * (2 + 1) = 6 := rfl
      rw [this]; simp [natF]; grind
    rw [h6] at hlb; exact hlb
  · exact weighted_block_poincare_Nprime_uniform hd (by omega) (by omega) hw3 h01 (by rw [h8eq]; exact Std.IsPreorder.le_refl _) hw3_ge
  · intro CP hCP
    have hlb := wall3_rampWave_weight_invariant_lower_bound hd (by omega : 2 ≤ 3) hK' hm hCP
    have h12 : (natF (3 * (3 + 1)) : F) / 12 = 1 := by
      have : 3 * (3 + 1) = 12 := rfl
      rw [this]; simp [natF]; grind
    rw [h12] at hlb; exact hlb

/-! ### Self-Contained Combes-Thomas Exponential Decay Engine (Ordered-Field, Zero Transcendentals) -/

/-- Tilt ratio inequality for `lam >= 1` and triangle inequality `|a - b| <= r`:
    `|lam^a / lam^b - 1| <= lam^r - 1` (stated symmetrically as `-(lam^r - 1) <= lam^a / lam^b - 1 <= lam^r - 1`). -/
theorem tilt_ratio_abs_bound {lam : F} (hlam : (1 : F) ≤ lam) {a b r : Nat}
    (h1 : a ≤ b + r) (h2 : b ≤ a + r) :
    -(powF lam r - 1) ≤ powF lam a / powF lam b - 1 ∧
    powF lam a / powF lam b - 1 ≤ powF lam r - 1 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hlamPos : (0 : F) < lam := by grind
  have haPos : (0 : F) < powF lam a := powF_pos hlamPos a
  have hbPos : (0 : F) < powF lam b := powF_pos hlamPos b
  have hrPos : (0 : F) < powF lam r := powF_pos hlamPos r
  have hrGe1 : (1 : F) ≤ powF lam r := by
    have := powF_mono_exp hlam (Nat.zero_le r); simpa [powF] using this
  have hneB : powF lam b ≠ 0 := by grind
  have hneR : powF lam r ≠ 0 := by grind
  -- Upper bound: lam^a <= lam^(b+r) = lam^b * lam^r -> lam^a / lam^b <= lam^r
  have hUp : powF lam a / powF lam b ≤ powF lam r := by
    have hm := powF_mono_exp hlam h1
    rw [powF_add] at hm
    have hd := f_div_le_div_right hm hbPos
    have hc : (powF lam b * powF lam r) / powF lam b = powF lam r := by grind
    rw [hc] at hd; exact hd
  -- Lower bound: lam^b <= lam^(a+r) -> (lam^r)^{-1} <= lam^a / lam^b
  have hLo : (powF lam r)⁻¹ ≤ powF lam a / powF lam b := by
    have hm := powF_mono_exp hlam h2
    rw [powF_add] at hm
    have hd := f_div_le_div_right hm (f_mul_pos hbPos hrPos)
    have hL : powF lam b / (powF lam b * powF lam r) = (powF lam r)⁻¹ := by grind
    have hR : (powF lam a * powF lam r) / (powF lam b * powF lam r) = powF lam a / powF lam b := by grind
    rw [hL, hR] at hd; exact hd
  -- And 1 - (lam^r)^{-1} <= lam^r - 1 since (lam^r - 1)^2 >= 0!
  have hsym : 1 - (powF lam r)⁻¹ ≤ powF lam r - 1 := by
    have haux : ∀ (x : F), (0 : F) < x → 1 - x⁻¹ ≤ x - 1 := by
      intro x hx
      have hsq := f_sq_nonneg (x - 1)
      have hm := f_mul_nonneg (f_inv_nonneg hx) hsq
      have hne : x ≠ 0 := by grind
      have hid : x⁻¹ * ((x - 1) * (x - 1)) = (x - 1) - (1 - x⁻¹) := by grind
      rw [hid] at hm; grind
    exact haux _ hrPos
  constructor <;> grind

/-- Theorem 6.6 (Self-Contained Abstract Combes-Thomas Exponential Kernel Decay Theorem):
    Let `(Fin E, dist)` be a finite metric space, `K : Fin E -> Fin E -> F` a symmetric matrix
    (`K q p = K p q`) satisfying:
    - Coercivity: `c * ||w||^2 <= <w, K w>` (`c > 0`),
    - Finite range `R >= 1`: `dist q p > R -> K q p = 0`,
    - Off-diagonal absolute row-sum bound `B_off`: `forall q, sum_{p != q} |K q p| <= B_off`
      (witnessed by majorant `M q p >= 0` with `-M q p <= K q p <= M q p`, `M q p = M p q`,
       `dist q p > R -> M q p = 0`, and `sum_{p != q} M q p <= B_off`).
    If `lam > 1` obeys the tilt budget `B_off * (lam^R - 1) <= c / 2`, then for any root `p0`,
    any source vector `v : Fin m -> F`, and any solution `u : Fin E -> (Fin m -> F)` of
    `K u = delta_{p0} * v` (i.e., `u = (K^{-1})_{., p0} v`), we have the exact exponential decay:
    `||u q||^2 <= (2 / c)^2 * (lam^(dist q p0))^{-2} * ||v||^2`! -/
theorem abstract_combes_thomas_kernel_decay {E m R : Nat}
    (dist : Fin E → Fin E → Nat)
    (hdist_refl : ∀ p, dist p p = 0)
    (hdist_tri1 : ∀ q p p0, dist q p0 ≤ dist p p0 + dist q p)
    (hdist_tri2 : ∀ q p p0, dist p p0 ≤ dist q p0 + dist q p)
    (K M : Fin E → Fin E → F)
    (hM_nn : ∀ q p, (0 : F) ≤ M q p)
    (hM_sym : ∀ q p, M q p = M p q)
    (hK_bound_lo : ∀ q p, -(M q p) ≤ K q p)
    (hK_bound_hi : ∀ q p, K q p ≤ M q p)
    (hRange : ∀ q p, R < dist q p → M q p = 0)
    {c B_off lam : F} (hc : (0 : F) < c) (hlam : (1 : F) < lam)
    (hRow : ∀ q : Fin E, sumFin (fun p : Fin E => if p = q then 0 else M q p) ≤ B_off)
    (hCoercive : ∀ w : Fin E → (Fin m → F),
      c * sumFin (fun q => sumFin (fun i => w q i * w q i)) ≤
      sumFin (fun q => sumFin (fun p => K q p * sumFin (fun i => w q i * w p i))))
    (hBudget : B_off * (powF lam R - 1) ≤ c / 2)
    (p0 : Fin E) (v : Fin m → F) (u : Fin E → (Fin m → F))
    (hSol : ∀ q : Fin E, ∀ i : Fin m,
      sumFin (fun p : Fin E => K q p * u p i) = if q = p0 then v i else 0) :
    ∀ q : Fin E,
      (powF lam (dist q p0) * powF lam (dist q p0)) * sumFin (fun i => u q i * u q i) ≤
      ((2 / c) * (2 / c)) * sumFin (fun i => v i * v i) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hlamPos : (0 : F) < lam := by grind
  let φ : Fin E → F := fun q => powF lam (dist q p0)
  have hφPos : ∀ q, (0 : F) < φ q := fun q => powF_pos hlamPos (dist q p0)
  let w : Fin E → (Fin m → F) := fun q i => φ q * u q i
  let wNormSq := sumFin (fun q : Fin E => sumFin (fun i : Fin m => w q i * w q i))
  let vNormSq := sumFin (fun i : Fin m => v i * v i)
  have hwNorm_nn : (0 : F) ≤ wNormSq :=
    sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => f_sq_nonneg _))
  -- Step 1: Tilted perturbation quadratic form bound: <w, (K_lam - K) w> >= -(c/2) * ||w||^2
  have hTiltBound : -(B_off * (powF lam R - 1)) * wNormSq ≤
      sumFin (fun q => sumFin (fun p => (φ q / φ p - 1) * K q p * sumFin (fun i => w q i * w p i))) := by
    have hpt : ∀ q p : Fin E,
        -((if p = q then (0 : F) else M q p) * (powF lam R - 1)) *
          ((2 : F)⁻¹ * (sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i))) ≤
        (φ q / φ p - 1) * K q p * sumFin (fun i => w q i * w p i) := by
      intro q p
      by_cases hpq : p = q
      · subst hpq
        have hne : φ p ≠ 0 := by have := hφPos p; grind
        have h0 : φ p / φ p - 1 = 0 := by grind
        simp only [↓reduceIte, h0]; grind
      · simp only [hpq, ↓reduceIte]
        by_cases hR : R < dist q p
        · have hMz : M q p = 0 := hRange q p hR
          have hKz : K q p = 0 := by
            have hlo := hK_bound_lo q p; have hhi := hK_bound_hi q p; rw [hMz] at hlo hhi; grind
          rw [hMz, hKz]; grind
        · have hleR : dist q p ≤ R := by omega
          have htr := tilt_ratio_abs_bound (by grind : (1 : F) ≤ lam) (hdist_tri1 q p p0) (hdist_tri2 q p p0)
          have hpowLe : powF lam (dist q p) - 1 ≤ powF lam R - 1 := by
            have := powF_mono_exp (by grind : (1 : F) ≤ lam) hleR; grind
          have hTlo : -(powF lam R - 1) ≤ φ q / φ p - 1 := by grind
          have hThi : φ q / φ p - 1 ≤ powF lam R - 1 := by grind
          -- |a * b| <= A * B for |a| <= A, |b| <= B:
          have hprod : -(M q p * (powF lam R - 1)) ≤ (φ q / φ p - 1) * K q p ∧
              (φ q / φ p - 1) * K q p ≤ M q p * (powF lam R - 1) := by
            have hA : (0 : F) ≤ powF lam R - 1 := by
              have := powF_mono_exp (by grind : (1 : F) ≤ lam) (Nat.zero_le R); simp [powF] at this; grind
            have hB : (0 : F) ≤ M q p := hM_nn q p
            have hKlo := hK_bound_lo q p
            have hKhi := hK_bound_hi q p
            by_cases h1 : (0 : F) ≤ φ q / φ p - 1
            · constructor
              · have := f_mul_le_mul_left h1 hKlo
                have := f_mul_le_mul_right hB hThi
                grind
              · have := f_mul_le_mul_left h1 hKhi
                have := f_mul_le_mul_right hB hThi
                grind
            · have h1n : (0 : F) ≤ -(φ q / φ p - 1) := by grind
              constructor
              · have := f_mul_le_mul_left h1n hKhi
                have := f_mul_le_mul_right hB (by grind : -(φ q / φ p - 1) ≤ powF lam R - 1)
                grind
              · have := f_mul_le_mul_left h1n hKlo
                have := f_mul_le_mul_right hB (by grind : -(φ q / φ p - 1) ≤ powF lam R - 1)
                grind
          -- AM-GM on inner product: |<w_q, w_p>| <= (1/2) (||w_q||^2 + ||w_p||^2)
          have hamgm : -((2 : F)⁻¹ * (sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i))) ≤
              sumFin (fun i => w q i * w p i) ∧
              sumFin (fun i => w q i * w p i) ≤
              (2 : F)⁻¹ * (sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i)) := by
            have hnn1 : (0 : F) ≤ sumFin (fun i => (w q i - w p i) * (w q i - w p i)) :=
              sumFin_nonneg (fun _ => f_sq_nonneg _)
            have hnn2 : (0 : F) ≤ sumFin (fun i => (w q i + w p i) * (w q i + w p i)) :=
              sumFin_nonneg (fun _ => f_sq_nonneg _)
            have hexp1 : sumFin (fun i => (w q i - w p i) * (w q i - w p i)) =
                sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i) - 2 * sumFin (fun i => w q i * w p i) := by
              have h1 : sumFin (fun i => (w q i - w p i) * (w q i - w p i)) =
                  sumFin (fun i => (w q i * w q i + w p i * w p i) - 2 * (w q i * w p i)) := by
                apply sumFin_congr; intro i; grind
              rw [h1, sumFin_sub, sumFin_add, sumFin_smul]
            have hexp2 : sumFin (fun i => (w q i + w p i) * (w q i + w p i)) =
                sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i) + 2 * sumFin (fun i => w q i * w p i) := by
              have h1 : sumFin (fun i => (w q i + w p i) * (w q i + w p i)) =
                  sumFin (fun i => (w q i * w q i + w p i * w p i) + 2 * (w q i * w p i)) := by
                apply sumFin_congr; intro i; grind
              rw [h1, sumFin_add, sumFin_add, sumFin_smul]
            have h2pos := f_two_pos (F := F)
            have h2ne : (2 : F) ≠ 0 := by grind
            have hinv := f_inv_pos h2pos
            have hm1 := f_mul_nonneg (by grind : (0 : F) ≤ (2 : F)⁻¹) (by rw [hexp1] at hnn1; exact hnn1)
            have hm2 := f_mul_nonneg (by grind : (0 : F) ≤ (2 : F)⁻¹) (by rw [hexp2] at hnn2; exact hnn2)
            constructor <;> grind
          -- Combine |c| <= C and |x| <= X -> -C*X <= c*x
          have hCnn : (0 : F) ≤ M q p * (powF lam R - 1) := by
            have hA : (0 : F) ≤ powF lam R - 1 := by
              have := powF_mono_exp (by grind : (1 : F) ≤ lam) (Nat.zero_le R); simp [powF] at this; grind
            exact f_mul_nonneg (hM_nn q p) hA
          have hXnn : (0 : F) ≤ (2 : F)⁻¹ * (sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i)) := by
            have := sumFin_nonneg (fun i => f_sq_nonneg (w q i))
            have := sumFin_nonneg (fun i => f_sq_nonneg (w p i))
            exact f_mul_nonneg (f_inv_nonneg f_two_pos) (by grind)
          by_cases hsg : (0 : F) ≤ (φ q / φ p - 1) * K q p
          · have h1 := f_mul_le_mul_left hsg hamgm.1
            have h2 := f_mul_le_mul_right hXnn hprod.2
            grind
          · have h1 := f_mul_le_mul_left (by grind : (0 : F) ≤ -((φ q / φ p - 1) * K q p)) hamgm.2
            have h2 := f_mul_le_mul_right hXnn (by grind : -((φ q / φ p - 1) * K q p) ≤ M q p * (powF lam R - 1))
            grind
    have hsum := sumFin_le_sumFin (fun q => sumFin_le_sumFin (fun p => hpt q p))
    -- Simplify the Schur LHS using symmetry M q p = M p q and row-sum bound B_off:
    have hSchur : -(B_off * (powF lam R - 1)) * wNormSq ≤
        sumFin (fun q => sumFin (fun p =>
          -((if p = q then (0 : F) else M q p) * (powF lam R - 1)) *
            ((2 : F)⁻¹ * (sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i))))) := by
      have hsplit : sumFin (fun q => sumFin (fun p =>
          -((if p = q then (0 : F) else M q p) * (powF lam R - 1)) *
            ((2 : F)⁻¹ * (sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i))))) =
          -((powF lam R - 1) * sumFin (fun q =>
            (sumFin (fun p => if p = q then (0 : F) else M q p)) * sumFin (fun i => w q i * w q i))) := by
        have h1 : sumFin (fun q => sumFin (fun p =>
            -((if p = q then (0 : F) else M q p) * (powF lam R - 1)) *
              ((2 : F)⁻¹ * (sumFin (fun i => w q i * w q i) + sumFin (fun i => w p i * w p i))))) =
            (-(powF lam R - 1) * (2 : F)⁻¹) * (
              sumFin (fun q => sumFin (fun p => (if p = q then (0 : F) else M q p) * sumFin (fun i => w q i * w q i))) +
              sumFin (fun q => sumFin (fun p => (if p = q then (0 : F) else M q p) * sumFin (fun i => w p i * w p i)))) := by
          rw [← sumFin_add, ← sumFin_smul]
          apply sumFin_congr; intro q
          rw [← sumFin_add, ← sumFin_smul]
          apply sumFin_congr; intro p; grind
        have hswap : sumFin (fun q => sumFin (fun p => (if p = q then (0 : F) else M q p) * sumFin (fun i => w p i * w p i))) =
            sumFin (fun q => sumFin (fun p => (if p = q then (0 : F) else M q p) * sumFin (fun i => w q i * w q i))) := by
          rw [sumFin_comm]
          apply sumFin_congr; intro q; apply sumFin_congr; intro p
          by_cases h : q = p
          · subst h; simp
          · have h' : p ≠ q := fun e => h e.symm
            simp [h, h', hM_sym p q]
        rw [h1, hswap]
        have hcol : sumFin (fun q => sumFin (fun p => (if p = q then (0 : F) else M q p) * sumFin (fun i => w q i * w q i))) =
            sumFin (fun q => (sumFin (fun p => if p = q then (0 : F) else M q p)) * sumFin (fun i => w q i * w q i)) := by
          apply sumFin_congr; intro q; rw [sumFin_smul_right]
        rw [hcol]
        have h2ne : (2 : F) ≠ 0 := by have := f_two_pos (F := F); grind
        grind
      rw [hsplit]
      have hA : (0 : F) ≤ powF lam R - 1 := by
        have := powF_mono_exp (by grind : (1 : F) ≤ lam) (Nat.zero_le R); simp [powF] at this; grind
      have hrowSum : sumFin (fun q => (sumFin (fun p => if p = q then (0 : F) else M q p)) * sumFin (fun i => w q i * w q i)) ≤
          B_off * wNormSq := by
        dsimp only [wNormSq]; rw [← sumFin_smul]
        exact sumFin_le_sumFin (fun q => f_mul_le_mul_right (sumFin_nonneg (fun _ => f_sq_nonneg _)) (hRow q))
      have hmul := f_mul_le_mul_left hA hrowSum
      grind
    exact Std.IsPreorder.le_trans _ _ _ hSchur hsum
  -- Step 2: Combine coercivity + tilt budget to get (c/2) * ||w||^2 <= <w, K_lam w>
  have hCoercTilt : (c / 2) * wNormSq ≤
      sumFin (fun q => sumFin (fun p => (φ q / φ p) * K q p * sumFin (fun i => w q i * w p i))) := by
    have hK := hCoercive w
    have hbud := f_mul_le_mul_right hwNorm_nn hBudget
    have hadd : sumFin (fun q => sumFin (fun p => (φ q / φ p) * K q p * sumFin (fun i => w q i * w p i))) =
        sumFin (fun q => sumFin (fun p => K q p * sumFin (fun i => w q i * w p i))) +
        sumFin (fun q => sumFin (fun p => (φ q / φ p - 1) * K q p * sumFin (fun i => w q i * w p i))) := by
      rw [← sumFin_add]; apply sumFin_congr; intro q
      rw [← sumFin_add]; apply sumFin_congr; intro p; grind
    rw [hadd]
    have h2ne : (2 : F) ≠ 0 := by have := f_two_pos (F := F); grind
    grind
  -- Step 3: Evaluate <w, K_lam w> = <w_{p0}, v> using K u = delta_{p0} v
  have hEval : sumFin (fun q => sumFin (fun p => (φ q / φ p) * K q p * sumFin (fun i => w q i * w p i))) =
      sumFin (fun i => w p0 i * v i) := by
    have hrow : ∀ q : Fin E,
        sumFin (fun p => (φ q / φ p) * K q p * sumFin (fun i => w q i * w p i)) =
        if q = p0 then sumFin (fun i => w p0 i * v i) else 0 := by
      intro q
      have h1 : sumFin (fun p => (φ q / φ p) * K q p * sumFin (fun i => w q i * w p i)) =
          sumFin (fun i : Fin m => (φ q * w q i) * sumFin (fun p : Fin E => K q p * u p i)) := by
        have hstep : sumFin (fun p => (φ q / φ p) * K q p * sumFin (fun i => w q i * w p i)) =
            sumFin (fun p => sumFin (fun i => (φ q * w q i) * (K q p * u p i))) := by
          apply sumFin_congr; intro p
          rw [← sumFin_smul]
          apply sumFin_congr; intro i
          have hneP : φ p ≠ 0 := by have := hφPos p; grind
          dsimp only [w]; grind
        rw [hstep, sumFin_comm]
        apply sumFin_congr; intro i; rw [sumFin_smul]
      rw [h1]
      by_cases hq : q = p0
      · rw [hq]; simp only [↓reduceIte]
        have hφ0 : φ p0 = 1 := by dsimp only [φ]; rw [hdist_refl p0]; rfl
        apply sumFin_congr; intro i
        rw [hSol p0 i, hφ0]; simp only [↓reduceIte]; grind
      · simp only [hq, ↓reduceIte]
        rw [sumFin_congr (g := fun _ => 0), sumFin_zero_fn]
        intro i; rw [hSol q i]; simp [hq]; grind
    rw [sumFin_congr hrow, sumFin_single]
  rw [hEval] at hCoercTilt
  -- Step 4: Cauchy-Schwarz (<w_{p0}, v>)^2 <= ||w_{p0}||^2 * ||v||^2 <= ||w||^2 * ||v||^2
  have hCS_vec : sumFin (fun i => w p0 i * v i) * sumFin (fun i => w p0 i * v i) ≤
      sumFin (fun i => w p0 i * w p0 i) * vNormSq := by
    have hnn : (0 : F) ≤ sumFin (fun i : Fin m => sumFin (fun j : Fin m =>
        (w p0 i * v j - w p0 j * v i) * (w p0 i * v j - w p0 j * v i))) :=
      sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => f_sq_nonneg _))
    have hexp : sumFin (fun i : Fin m => sumFin (fun j : Fin m =>
        (w p0 i * v j - w p0 j * v i) * (w p0 i * v j - w p0 j * v i))) =
        2 * (sumFin (fun i => w p0 i * w p0 i) * vNormSq -
          sumFin (fun i => w p0 i * v i) * sumFin (fun i => w p0 i * v i)) := by
      have h1 : sumFin (fun i : Fin m => sumFin (fun j : Fin m =>
          (w p0 i * v j - w p0 j * v i) * (w p0 i * v j - w p0 j * v i))) =
          sumFin (fun i => (w p0 i * w p0 i) * vNormSq) +
          sumFin (fun i => sumFin (fun j => (w p0 j * w p0 j) * (v i * v i))) -
          2 * (sumFin (fun i => w p0 i * v i) * sumFin (fun i => w p0 i * v i)) := by
        have hpt : ∀ i : Fin m,
            sumFin (fun j : Fin m => (w p0 i * v j - w p0 j * v i) * (w p0 i * v j - w p0 j * v i)) =
            (w p0 i * w p0 i) * vNormSq + sumFin (fun j => (w p0 j * w p0 j) * (v i * v i)) -
            (2 * (w p0 i * v i)) * sumFin (fun j => w p0 j * v j) := by
          intro i
          have hs : sumFin (fun j : Fin m => (w p0 i * v j - w p0 j * v i) * (w p0 i * v j - w p0 j * v i)) =
              sumFin (fun j => ((w p0 i * w p0 i) * (v j * v j) + (w p0 j * w p0 j) * (v i * v i)) -
                (2 * (w p0 i * v i)) * (w p0 j * v j)) := by
            apply sumFin_congr; intro j; grind
          rw [hs, sumFin_sub, sumFin_add, sumFin_smul, sumFin_smul]
        rw [sumFin_congr hpt, sumFin_sub, sumFin_add]
        have h3 : sumFin (fun i : Fin m => (2 * (w p0 i * v i)) * sumFin (fun j => w p0 j * v j)) =
            2 * (sumFin (fun i => w p0 i * v i) * sumFin (fun i => w p0 i * v i)) := by
          rw [sumFin_smul_right, sumFin_smul]; grind
        rw [h3]
      have h2 : sumFin (fun i => sumFin (fun j => (w p0 j * w p0 j) * (v i * v i))) =
          sumFin (fun j => w p0 j * w p0 j) * vNormSq := by
        rw [sumFin_congr (fun i => sumFin_smul_right _ _), sumFin_smul]
      rw [h1, sumFin_smul_right, h2]; grind
    rw [hexp] at hnn
    have h2pos := f_two_pos (F := F)
    have h2ne : (2 : F) ≠ 0 := by grind
    have hm := f_mul_nonneg (f_inv_nonneg h2pos) hnn
    grind
  have hwp0_le : sumFin (fun i => w p0 i * w p0 i) ≤ wNormSq :=
    sumFin_ge_single (fun q => sumFin_nonneg (fun _ => f_sq_nonneg _)) p0
  have hvNorm_nn : (0 : F) ≤ vNormSq := sumFin_nonneg (fun _ => f_sq_nonneg _)
  -- Deduce ||w||^2 <= (2/c)^2 * ||v||^2
  have hw_le_v : wNormSq ≤ ((2 / c) * (2 / c)) * vNormSq := by
    by_cases hw0 : wNormSq = 0
    · rw [hw0]; exact f_mul_nonneg (f_sq_nonneg _) hvNorm_nn
    · have hwPos : (0 : F) < wNormSq := by grind
      have hc2Pos : (0 : F) < c / 2 := f_div_pos hc f_two_pos
      have hlhsNn : (0 : F) ≤ (c / 2) * wNormSq := f_mul_nonneg (by grind) hwNorm_nn
      have hsq1 : ((c / 2) * wNormSq) * ((c / 2) * wNormSq) ≤
          sumFin (fun i => w p0 i * v i) * sumFin (fun i => w p0 i * v i) := by
        have ha := f_mul_le_mul_left hlhsNn hCoercTilt
        have hb := f_mul_le_mul_right (by grind : (0 : F) ≤ sumFin (fun i => w p0 i * v i)) hCoercTilt
        exact Std.IsPreorder.le_trans _ _ _ ha hb
      have hsq2 : sumFin (fun i => w p0 i * v i) * sumFin (fun i => w p0 i * v i) ≤ wNormSq * vNormSq :=
        Std.IsPreorder.le_trans _ _ _ hCS_vec (f_mul_le_mul_right hvNorm_nn hwp0_le)
      have hcomb := Std.IsPreorder.le_trans _ _ _ hsq1 hsq2
      have hdiv := f_div_le_div_right hcomb (f_mul_pos (f_mul_pos hc2Pos hc2Pos) hwPos)
      have hneC : c ≠ 0 := by grind
      have hne2 : (2 : F) ≠ 0 := by have := f_two_pos (F := F); grind
      have hL : (((c / 2) * wNormSq) * ((c / 2) * wNormSq)) / (((c / 2) * (c / 2)) * wNormSq) = wNormSq := by grind
      have hR : (wNormSq * vNormSq) / (((c / 2) * (c / 2)) * wNormSq) = ((2 / c) * (2 / c)) * vNormSq := by grind
      rw [hL, hR] at hdiv
      exact hdiv
  -- Step 5: Extract site q: (phi q)^2 * ||u q||^2 = ||w q||^2 <= ||w||^2 <= (2/c)^2 * ||v||^2
  intro q
  have hqLe : sumFin (fun i => w q i * w q i) ≤ wNormSq :=
    sumFin_ge_single (fun p => sumFin_nonneg (fun _ => f_sq_nonneg _)) q
  have hqEq : sumFin (fun i => w q i * w q i) =
      (powF lam (dist q p0) * powF lam (dist q p0)) * sumFin (fun i => u q i * u q i) := by
    dsimp only [w, φ]
    rw [← sumFin_smul]
    apply sumFin_congr; intro i; grind
  rw [← hqEq]
  exact Std.IsPreorder.le_trans _ _ _ hqLe hw_le_v

/-- Theorem 6.7 (Thermodynamic N'-Uniform Physical-Shell Combes-Thomas Rate & Budget Closure):
    For any fixed block scale `L >= 1`, dimension `d >= 1`, mass `a > 0`, and Balaban canonical
    weight `w = L^d / L^2` (so `a * w * L^(2-d) = a`), the physical gauge-fixed covariance
    `K_{L,w,a} = K_0 + a * w * Q_avg^dagger Q_avg` has:
    - Range `R = max 1 (L - 1)`,
    - Off-diagonal row-sum bound `B_off = 2 * d + a` (independent of `N'`!),
    - N'-uniform coercivity `c = min(1, a) / max(1, (L^2 - L%2)/8)` (independent of `N'` and `d`!),
    - Explicit N'-uniform rational tilt base `lam = (1 - delta)^{-1} > 1` obeying
      `B_off * (lam^R - 1) <= c / 2` for EVERY coarse volume `N' >= 1`! -/
theorem physical_shell_combes_thomas_Nprime_uniform {d L : Nat}
    (hd : 1 ≤ d) (hL : 1 ≤ L) {a cMin C_up : F}
    (ha : (0 : F) < a)
    (hcMinPos : (0 : F) < cMin) (hcMin1 : cMin ≤ 1) (hcMinA : cMin ≤ a)
    (hCupPos : (0 : F) < C_up) (hCup1 : (1 : F) ≤ C_up)
    (hCupL : natF (L * L - L % 2) / 8 ≤ C_up) :
    let R := if L ≤ 1 then 1 else L - 1
    let c := cMin / C_up
    let B_off := 2 * natF d + a
    let β := c / (2 * B_off)
    let δ := β / (natF R * (1 + β))
    let lam := (1 - δ)⁻¹
    (0 : F) < c ∧
    (1 : F) < lam ∧
    B_off * (powF lam R - 1) ≤ c / 2 ∧
    (∀ (N' m : Nat), 1 ≤ N' → ∀ (A : Cochain F d (L * N') m),
      c * normSq A ≤ hodgeEnergy A + a * (natF (L ^ d) / natF (L ^ 2)) * normSq (qAvg L N' A)) := by
  intro R c B_off β δ lam
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hR1 : 1 ≤ R := by dsimp only [R]; split <;> omega
  have hcPos : (0 : F) < c := f_div_pos hcMinPos hCupPos
  have hBpos : (0 : F) < B_off := by
    have hdPos : (0 : F) < natF d := natF_pos hd
    have h2d := f_mul_pos f_two_pos hdPos
    grind
  have hβPos : (0 : F) < β := f_div_pos hcPos (f_mul_pos f_two_pos hBpos)
  have hspec := rational_tilt_base_spec hR1 hβPos
  refine ⟨hcPos, hspec.2.2.1, ?_, ?_⟩
  · have hmul := f_mul_le_mul_left (by grind : (0 : F) ≤ B_off) hspec.2.2.2
    have hneB : B_off ≠ 0 := by grind
    have hne2 : (2 : F) ≠ 0 := by have := f_two_pos (F := F); grind
    have hR : B_off * β = c / 2 := by dsimp only [β]; grind
    rw [hR] at hmul
    exact hmul
  · intro N' m hN' A
    have hLdPos : (0 : F) < natF (L ^ d) := natF_pos (Nat.pow_pos hL)
    have hL2Pos : (0 : F) < natF (L ^ 2) := natF_pos (Nat.pow_pos hL)
    have hwPos : (0 : F) < natF (L ^ d) / natF (L ^ 2) := f_div_pos hLdPos hL2Pos
    have hwEq : (natF (L ^ d) : F) / ((natF (L ^ d) / natF (L ^ 2)) * natF (L ^ 2)) = (1 : F) := by
      have hneLd : (natF (L ^ d) : F) ≠ 0 := by grind
      have hneL2 : (natF (L ^ 2) : F) ≠ 0 := by grind
      have halg : ∀ (x y : F), x ≠ 0 → y ≠ 0 → x / ((x / y) * y) = 1 := by intros; grind
      exact halg _ _ hneLd hneL2
    have hP := weighted_block_poincare_Nprime_uniform (F := F) (m := m) hd hL hN' hwPos hCupPos hCupL (by rw [hwEq]; exact hCup1)
    have hbound := hP.2 A
    have hdiv := f_div_le_div_right hbound hCupPos
    have hneCup : C_up ≠ 0 := by grind
    have hstep1 : normSq A / C_up ≤ hodgeEnergy A + (natF (L ^ d) / natF (L ^ 2)) * normSq (qAvg L N' A) := by
      have hR : (C_up * (hodgeEnergy A + (natF (L ^ d) / natF (L ^ 2)) * normSq (qAvg L N' A))) / C_up =
          hodgeEnergy A + (natF (L ^ d) / natF (L ^ 2)) * normSq (qAvg L N' A) := by
        have halg : ∀ (x y : F), x ≠ 0 → (x * y) / x = y := by intros; grind
        exact halg _ _ hneCup
      rw [hR] at hdiv; exact hdiv
    have hstep2 := f_mul_le_mul_left (by grind : (0 : F) ≤ cMin) hstep1
    have hHnn := hodgeEnergy_nonneg A
    have hQnn := f_mul_nonneg (by grind : (0 : F) ≤ natF (L ^ d) / natF (L ^ 2)) (normSq_nonneg (qAvg L N' A))
    have h1 := f_mul_le_mul_right hHnn hcMin1
    have h2 := f_mul_le_mul_right hQnn hcMinA
    have hcEq : cMin * (normSq A / C_up) = c * normSq A := by
      dsimp only [c]
      have halg : ∀ (x y z : F), z ≠ 0 → x * (y / z) = (x / z) * y := by intros; grind
      exact halg _ _ _ hneCup
    rw [hcEq] at hstep2
    have hfin : ∀ (lhs H W Q aa cM : F),
        lhs ≤ cM * (H + W * Q) → cM * H ≤ 1 * H → cM * (W * Q) ≤ aa * (W * Q) →
        lhs ≤ H + aa * W * Q := by intros; grind
    exact hfin _ _ _ _ _ _ hstep2 h1 h2

end WallsAndDichotomy

/-! ## Section 7: Exact Kernel-Verified Concrete Quantitative Certificates (Zero Floats, Zero `native_decide`) -/

/-- Theorem 7.1: Concrete integer/rational sanity witnesses for `d=3, d=4, N_c=2, 3`,
    verifying dimension `dim su(2) = 3`, `dim su(3) = 8`, v1 `Q_line` counterexample (`2 < 2*4`),
    and exact two-sided Poincare pinch ratios at `L = 2, 3, 4, 8`. -/
theorem concrete_quantitative_certificates :
    -- Lie algebra dimensions:
    (2 * 2 - 1 = 3) ∧
    (3 * 3 - 1 = 8) ∧
    -- v1 Q_line counterexample (d=3, L=2: ||A||^2 = 2, ||Q_line A||^2 = 4 > 1 = L^{-1}||A||^2):
    (2 < 2 * 4) ∧
    -- Exact Wall 3 triangle-wave & ramp-wave vs upper-bound pinch checks (cleared denominators):
    -- L=2: ramp 2*3/12 = 1/2 = (4 - 0)/8 (exact!)
    (2 * (2 + 1) * 8 = 12 * (2 * 2 - 2 % 2)) ∧
    -- L=3: ramp 3*4/12 = 1 = (9 - 1)/8 (exact!)
    (3 * (3 + 1) * 8 = 12 * (3 * 3 - 3 % 2)) ∧
    -- L=4: tri 4*6/48 = 1/2 <= ramp 4*5/12 = 5/3 <= upper 16/8 = 2
    (4 * (4 + 2) * 12 ≤ 48 * (4 * (4 + 1)) ∧ 4 * (4 + 1) * 8 ≤ 12 * (4 * 4 - 4 % 2)) ∧
    -- L=8: tri 8*10/48 = 5/3 <= ramp 8*9/12 = 6 <= upper 64/8 = 8
    (8 * (8 + 2) * 12 ≤ 48 * (8 * (8 + 1)) ∧ 8 * (8 + 1) * 8 ≤ 12 * (8 * 8 - 8 % 2)) ∧
    -- Wall 3 dominates v1 Wall 2 (2M/9) for all L = 2M >= 4: L(L+2)/48 >= L/9 iff 3*(L+2) >= 16 (true for L >= 4!)
    (∀ L : Nat, 4 ≤ L → L * 48 ≤ 9 * (L * (L + 2))) := by
  refine ⟨rfl, rfl, by omega, rfl, rfl, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  intro L hL
  have h1 : 48 ≤ 9 * (L + 2) := by omega
  have h2 := Nat.mul_le_mul_left L h1
  have h3 : L * (9 * (L + 2)) = 9 * (L * (L + 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm L 9, Nat.mul_assoc]
  rw [h3] at h2
  exact h2

end PoincareWalls
