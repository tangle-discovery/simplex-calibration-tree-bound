import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The round lower bound for multiclass calibration: its combinatorial core

This file formalizes the two-time test, the coloured tree and the parameter estimates for the simplex-outcome lower bound.

Scope. This statement covers Sections 1, 2 and 4 of the page in the distributional protocol with
outcomes in the simplex: the total-variation lemma, the pathwise bound and the expectation bound
`E[Cal_T] ≥ (a - 2b) T` of Section 1; the coverage and the conditional inclusion probability of
the coloured tree and its bound (1), `E[Cal_T] ≥ (1/R - 2/M) T`, of Section 2; the constants of
Section 4; and their combination, `E[Cal_T] ≥ 2 ε T` with simplex outcomes for every
`T ≤ d^(1/(56 ε))`. A forecaster here is deterministic: an announcement is a function of the past
outcomes. A randomized forecaster is one of these for each value of its private coins, drawn
independently of the colours; `randomized_bound` states the final bound for coins with finitely
many values, and the same averaging over a general coin space is left informal. Not covered: Section 3 (the vertex outcomes `X_t`, the averaged
announcement `μ̄_t` and the sampled protocol), the minimax remarks of Section 3, the upper bound
(U) and the horizon `T*(d, ε)` with its comparison to (L1) and (L2), so a proof of this file proves
nothing about them.

Conventions. Coordinates are any finite type `ι` (the page's `[d]` is `Fin d`). A forecaster sees
the past outcomes, oldest first, and announces a finitely supported distribution `μ_t` on points
of the simplex `Δ_ι`. `Cal_T = ∑_p ‖∑_t μ_t(p) (y_t - p)‖₁`, the calibration score, which
equals the page's `∑_p W_p ‖ν_p - p‖₁`. Times are `0, …, T - 1` and the leaf at time `t` is the
`t`-th leaf of the complete ordered `B`-ary tree of depth `R` in lexicographic order: the base-`B`
digits of `t`, most significant first. A node at depth `r + 1` is its string of `r + 1` child
indices; a colouring gives every nonroot node a colour in `[M]`, and the colours are independent
and uniform, so an expectation over them is the average over all colourings. The tree's
coordinates `(r, j, c)` sit in `ι` through an injection `e`.
-/

noncomputable section

namespace SimplexRate

open Finset

section Calibration

variable {ι : Type*} [Fintype ι]

/-- `p(A) = ∑_{i ∈ A} p_i`. -/
def mass (p : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ A, p i

/-- `‖x‖₁ = ∑_i |x_i|`. -/
def l1 (x : ι → ℝ) : ℝ := ∑ i, |x i|

/-- `p` lies in the simplex `Δ_ι`. -/
def InSimplex (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- An announcement `μ_t`: a finitely supported probability distribution on points of `Δ_ι`. -/
def IsAnnouncement (μ : (ι → ℝ) →₀ ℝ) : Prop :=
  (∀ p, 0 ≤ μ p) ∧ ∑ p ∈ μ.support, μ p = 1 ∧ ∀ p ∈ μ.support, InSimplex p

open Classical in
/-- `Cal_T = ∑_p ‖∑_t μ_t(p) (y_t - p)‖₁`, the sum over the finitely many points `p` that some
announcement charges. -/
def cal {T : ℕ} (μ : Fin T → (ι → ℝ) →₀ ℝ) (y : Fin T → ι → ℝ) : ℝ :=
  ∑ p ∈ univ.biUnion (fun t => (μ t).support), l1 fun i => ∑ t, μ t p * (y t i - p i)

/-- The mean forecast `m_t = ∑_p μ_t(p) p`. -/
def meanForecast (μ : (ι → ℝ) →₀ ℝ) (i : ι) : ℝ := ∑ p ∈ μ.support, μ p * p i

/-- A deterministic distributional forecaster: on the past outcomes `y₁, …, y_{t-1}` (oldest
first) it announces `announce [y₁, …, y_{t-1}]`. -/
structure Forecaster (ι : Type*) [Fintype ι] where
  announce : List (ι → ℝ) → (ι → ℝ) →₀ ℝ
  valid : ∀ past, IsAnnouncement (announce past)

/-- The outcomes before time `t`, oldest first. -/
def past {T : ℕ} (y : Fin T → ι → ℝ) (t : Fin T) : List (ι → ℝ) :=
  List.ofFn fun s : Fin t => y ⟨s, by have := s.2; have := t.2; omega⟩

/-- The announcement of `F` at time `t` on the outcome sequence `y`. -/
def plays (F : Forecaster ι) {T : ℕ} (y : Fin T → ι → ℝ) (t : Fin T) : (ι → ℝ) →₀ ℝ :=
  F.announce (past y t)

/-- Section 1, total variation: `‖ν - p‖₁ ≥ 2 (ν(A) - p(A))` whenever the coordinates of `ν - p`
sum to zero (for instance `ν, p ∈ Δ_ι`). -/
theorem l1_ge_two_mul (ν p : ι → ℝ) (hsum : ∑ i, ν i = ∑ i, p i) (A : Finset ι) :
    2 * (mass ν A - mass p A) ≤ l1 fun i => ν i - p i := by
  classical
  let x := fun i => ν i - p i
  have hz : ∑ i, x i = 0 := by simp [x, sum_sub_distrib, hsum]
  have hA := sum_le_sum (s := A) (fun i _ => le_abs_self (x i))
  have hC := sum_le_sum (s := Aᶜ) (fun i _ => neg_le_abs (x i))
  have hx := sum_add_sum_compl A x
  have hab := sum_add_sum_compl A (fun i => |x i|)
  rw [sum_neg_distrib] at hC
  change 2 * ((∑ i ∈ A, ν i) - ∑ i ∈ A, p i) ≤ ∑ i, |x i|
  rw [← sum_sub_distrib]
  change 2 * (∑ i ∈ A, x i) ≤ _
  linarith

/-- Pair each ordered pair of times with its transpose. At least one of
the two outcomes covers the witness of the other time. -/
private lemma bin_bound {T : ℕ} (w : Fin T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hW : 0 < ∑ t, w t) (p : ι → ℝ) (hp : InSimplex p)
    (y : Fin T → ι → ℝ) (hy : ∀ t, InSimplex (y t)) (A : Fin T → Finset ι)
    (a : ℝ) (hcov : ∀ t s, t ≤ s → a ≤ mass (y s) (A t)) :
    a * (∑ t, w t) - 2 * ∑ t, w t * mass p (A t) ≤
      l1 (fun i => ∑ t, w t * (y t i - p i)) := by
  classical
  let W := ∑ t, w t
  let v := fun i => ∑ s, w s * (y s i - p i)
  have hv : ∑ i, v i = 0 := by
    dsimp [v]
    rw [sum_comm]
    apply sum_eq_zero
    intro s _
    simp [← mul_sum, sum_sub_distrib, (hy s).2, hp.2]
  have hm (t) : mass v (A t) =
      (∑ s, w s * mass (y s) (A t)) - W * mass p (A t) := by
    unfold mass
    dsimp [v,W]
    rw [sum_comm]
    simp_rw [← mul_sum, sum_sub_distrib, mul_sub]
    rw [sum_sub_distrib, sum_mul]
  let q := fun (t s : Fin T) => w t * (w s * mass (y s) (A t))
  have htv (t) : 2 * (∑ s, q t s) - 2 * W * (w t * mass p (A t)) ≤ w t * l1 v := by
    have h := l1_ge_two_mul v (fun _ => 0) (by simpa using hv) (A t)
    simp only [mass, sum_const_zero, sub_zero] at h
    change 2 * mass v (A t) ≤ l1 v at h
    rw [hm] at h
    have h' := mul_le_mul_of_nonneg_left h (hw t)
    dsimp [q]
    rw [← mul_sum]
    linarith only [h']
  have hmass (s t) : 0 ≤ mass (y s) (A t) := sum_nonneg fun i _ => (hy s).1 i
  have hpair (t s) : a * (w t * w s) ≤ q t s + q s t := by
    have h : a ≤ mass (y s) (A t) + mass (y t) (A s) := by
      rcases le_total t s with h | h
      · linarith [hcov t s h, hmass t s]
      · linarith [hcov s t h, hmass s t]
    dsimp [q]
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (hw t) (hw s))]
  have hdouble := sum_le_sum (s := univ) (fun t _ =>
    sum_le_sum (s := univ) (fun s _ => hpair t s))
  simp_rw [← mul_sum, sum_add_distrib] at hdouble
  rw [sum_comm (f := fun t s => q s t)] at hdouble
  have hsingle := sum_le_sum (s := univ) (fun t _ => htv t)
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul] at hsingle
  apply le_of_mul_le_mul_left (a := W) _ hW
  dsimp [W] at *
  rw [← sum_mul] at hdouble
  change W * (_ - _) ≤ W * l1 v
  linarith only [hdouble, hsingle]

/-- Section 1, the pathwise bound: for any announcements and simplex outcomes, and sets `A_t`
with `y_s(A_t) ≥ a ≥ 0` for every `s ≥ t` (property 1),
`Cal_T ≥ a T - 2 ∑_t m_t(A_t)`. -/
theorem cal_ge_pathwise {T : ℕ} (μ : Fin T → (ι → ℝ) →₀ ℝ) (hμ : ∀ t, IsAnnouncement (μ t))
    (y : Fin T → ι → ℝ) (hy : ∀ t, InSimplex (y t)) (A : Fin T → Finset ι) (a : ℝ) (ha : 0 ≤ a)
    (hcov : ∀ t s, t ≤ s → a ≤ mass (y s) (A t)) :
    a * T - 2 * ∑ t, mass (meanForecast (μ t)) (A t) ≤ cal μ y := by
  classical
  let P := univ.biUnion fun t => (μ t).support
  have hsub (t) : (μ t).support ⊆ P :=
    subset_biUnion_of_mem (fun s => (μ s).support) (mem_univ t)
  have hext (t) (f : (ι → ℝ) → ℝ) :
      ∑ p ∈ P, μ t p * f p = ∑ p ∈ (μ t).support, μ t p * f p := by
    symm
    apply sum_subset (hsub t)
    intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]
  have htot (t) : ∑ p ∈ P, μ t p = 1 := by
    simpa using (hext t (fun _ => 1)).trans (by simpa using (hμ t).2.1)
  have hmean (t) : ∑ p ∈ P, μ t p * mass p (A t) = mass (meanForecast (μ t)) (A t) := by
    rw [hext]
    simp only [mass, meanForecast, mul_sum]
    exact sum_comm
  have hb (p) (hp : p ∈ P) :
      a * (∑ t, μ t p) - 2 * ∑ t, μ t p * mass p (A t) ≤
        l1 (fun i => ∑ t, μ t p * (y t i - p i)) := by
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp hp
    have hpos := lt_of_le_of_ne ((hμ t).1 p) (Finsupp.mem_support_iff.mp ht).symm
    exact bin_bound _ (fun s => (hμ s).1 p)
      (hpos.trans_le (single_le_sum (fun s _ => (hμ s).1 p) (mem_univ t)))
      p ((hμ t).2.2 p ht) y hy A a hcov
  have h := sum_le_sum hb
  simp only [sum_sub_distrib, ← mul_sum] at h
  rw [sum_comm (s := P), sum_comm (s := P)] at h
  simpa [htot, hmean, cal, P] using h

private lemma mean_simplex (μ : (ι → ℝ) →₀ ℝ) (hμ : IsAnnouncement μ) :
    InSimplex (meanForecast μ) := by
  classical
  constructor
  · intro i
    exact sum_nonneg fun p hp => mul_nonneg (hμ.1 p) ((hμ.2.2 p hp).1 i)
  · unfold meanForecast
    rw [sum_comm]
    simp_rw [← mul_sum]
    apply Eq.trans _ hμ.2.1
    exact sum_congr rfl fun p hp => by rw [(hμ.2.2 p hp).2, mul_one]

open Classical in
/-- Section 1, the lemma: on a finite probability space `(Ω, π)`, if outcomes `y` and sets `A`
satisfy property 1 (`y_s(A_t) ≥ a ≥ 0` for every `s ≥ t`, on every realization) and property 2
(given the outcomes before `t`, each coordinate lies in `A_t` with conditional probability at most
`b`, written `P(past = h ∧ i ∈ A_t) ≤ b P(past = h)`), then every forecaster has
`E[Cal_T] ≥ (a - 2b) T`. -/
theorem expected_cal_ge {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (hπ0 : ∀ ω, 0 ≤ π ω)
    (hπ1 : ∑ ω, π ω = 1) {T : ℕ} (y : Ω → Fin T → ι → ℝ) (hy : ∀ ω t, InSimplex (y ω t))
    (A : Ω → Fin T → Finset ι) (a b : ℝ) (ha : 0 ≤ a)
    (h1 : ∀ ω t s, t ≤ s → a ≤ mass (y ω s) (A ω t))
    (h2 : ∀ (t : Fin T) (i : ι) (ω₀ : Ω),
      ∑ ω ∈ univ.filter (fun ω => past (y ω) t = past (y ω₀) t ∧ i ∈ A ω t), π ω ≤
        b * ∑ ω ∈ univ.filter (fun ω => past (y ω) t = past (y ω₀) t), π ω)
    (F : Forecaster ι) :
    (a - 2 * b) * T ≤ ∑ ω, π ω * cal (plays F (y ω)) (y ω) := by
  classical
  have htime (t : Fin T) :
      ∑ ω, π ω * mass (meanForecast (plays F (y ω) t)) (A ω t) ≤ b := by
    let H := fun ω => past (y ω) t
    let S := univ.image H
    have maps : ∀ ω ∈ (univ : Finset Ω), H ω ∈ S := fun ω h => mem_image_of_mem H h
    have hfiber (h) (hh : h ∈ S) :
        ∑ ω ∈ univ.filter (fun ω => H ω = h),
            π ω * mass (meanForecast (plays F (y ω) t)) (A ω t) ≤
          b * ∑ ω ∈ univ.filter (fun ω => H ω = h), π ω := by
      obtain ⟨z, _, rfl⟩ := mem_image.mp hh
      let m := meanForecast (F.announce (H z))
      have hm : InSimplex m := mean_simplex _ (F.valid _)
      let D := univ.filter (fun ω => H ω = H z)
      have hi (i) : (∑ ω ∈ D, if i ∈ A ω t then π ω else 0) ≤ b * ∑ ω ∈ D, π ω := by
        simpa only [D, H, ← sum_filter, filter_filter] using h2 t i z
      calc
        _ = ∑ ω ∈ D, ∑ i, m i * (if i ∈ A ω t then π ω else 0) := by
          apply sum_congr rfl
          intro ω hω
          have eqh := (mem_filter.mp hω).2
          change H ω = H z at eqh
          change π ω * mass (meanForecast (F.announce (H ω))) _ = _
          rw [eqh]
          simp [m, mass, mul_sum, mul_comm]
        _ = ∑ i, m i * ∑ ω ∈ D, (if i ∈ A ω t then π ω else 0) := by
          rw [sum_comm]
          simp_rw [mul_sum]
        _ ≤ ∑ i, m i * (b * ∑ ω ∈ D, π ω) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hm.1 i)
        _ = _ := by rw [← sum_mul, hm.2, one_mul]
    rw [← sum_fiberwise_of_maps_to maps]
    exact (sum_le_sum hfiber).trans_eq (by rw [← mul_sum, sum_fiberwise_of_maps_to maps, hπ1, mul_one])
  have htot := sum_le_sum (s := univ) (fun t _ => htime t)
  rw [sum_comm] at htot
  simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have hpath := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left
    (cal_ge_pathwise (plays F (y ω)) (fun t => F.valid _) _ (hy ω) _ _ ha (h1 ω)) (hπ0 ω))
  change ∑ ω, π ω * (a * T - 2 * ∑ t, mass (meanForecast (plays F (y ω) t)) (A ω t)) ≤ _ at hpath
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ1, one_mul] at hpath
  simp_rw [mul_left_comm (π _) 2, ← mul_sum] at hpath
  linarith

end Calibration

section Tree

variable (R B M : ℕ)

/-- A colouring: a colour in `[M]` for every nonroot node of the complete ordered `B`-ary tree of
depth `R`; `C r u` is the colour of the node at depth `r + 1` with child-index string `u`. -/
abbrev Colouring := (r : Fin R) → (Fin (r + 1) → Fin B) → Fin M

variable {R B M}

/-- The leaf at time `t`, the `t`-th leaf in lexicographic order: digit `r` (depth `r + 1`) is
`⌊t / B^(R-1-r)⌋ mod B`, the base-`B` digits of `t` most significant first. -/
def leaf (hB : 0 < B) (t : ℕ) : Fin R → Fin B :=
  fun r => ⟨t / B ^ (R - 1 - r) % B, Nat.mod_lt _ hB⟩

/-- The node `k_{≤ r}` at depth `r + 1` on the path to leaf `k`. -/
def pre (k : Fin R → Fin B) (r : Fin R) : Fin (r + 1) → Fin B :=
  fun s => k ⟨s, by have := s.2; have := r.2; omega⟩

/-- The node `(k_{<r}, j)` at depth `r + 1`: the path to leaf `k` down to depth `r`, then child `j`. -/
def sibling (k : Fin R → Fin B) (r : Fin R) (j : Fin B) : Fin (r + 1) → Fin B :=
  fun s => if hs : (s : ℕ) < r then k ⟨s, by have := r.2; omega⟩ else j

/-- The outcome at time `t`: `y_t = (1/R) ∑_r e_{(r, k_r, C_{k≤r})}` for the leaf `k` of time `t`. -/
def outcome {ι : Type*} [DecidableEq ι] (e : Fin R × Fin B × Fin M → ι) (hB : 0 < B) (C : Colouring R B M)
    (t : ℕ) : ι → ℝ :=
  fun i => ∑ r : Fin R,
    if e (r, leaf hB t r, C r (pre (leaf hB t) r)) = i then 1 / (R : ℝ) else 0

/-- The witness set `A_t`: the coordinates `(r, j, C_{(k_{<r}, j)})` of the roots of all sibling
subtrees to the right of the path to the leaf `k` of time `t` (`k_r < j`), and the coordinate
`(R, k_R, C_k)` of the leaf itself. -/
def witness {ι : Type*} [DecidableEq ι] (e : Fin R × Fin B × Fin M → ι) (hB : 0 < B) (C : Colouring R B M)
    (t : ℕ) : Finset ι :=
  (univ.filter (fun rj : Fin R × Fin B => leaf hB t rj.1 < rj.2)).image
      (fun rj => e (rj.1, rj.2, C rj.1 (sibling (leaf hB t) rj.1 rj.2))) ∪
    (univ.filter (fun r : Fin R => (r : ℕ) + 1 = R)).image
      (fun r => e (r, leaf hB t r, C r (pre (leaf hB t) r)))

/-- The outcomes of times `0, …, T - 1` under colouring `C`. -/
def outcomes {ι : Type*} [DecidableEq ι] (e : Fin R × Fin B × Fin M → ι) (hB : 0 < B) (C : Colouring R B M)
    (T : ℕ) : Fin T → ι → ℝ :=
  fun t => outcome e hB C t

/-- `E[Cal_T]` of forecaster `F` on the first `T` leaves, the colours independent and uniform. -/
def expectedCal {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin R × Fin B × Fin M → ι) (hB : 0 < B)
    (F : Forecaster ι) (T : ℕ) : ℝ :=
  (∑ C : Colouring R B M, cal (plays F (outcomes e hB C T)) (outcomes e hB C T)) /
    Fintype.card (Colouring R B M)

/-- Every outcome lies in the simplex. -/
theorem outcome_mem_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] (hR : 1 ≤ R) (e : Fin R × Fin B × Fin M → ι)
    (hB : 0 < B) (C : Colouring R B M) (t : ℕ) : InSimplex (outcome e hB C t) := by
  constructor
  · intro i
    apply sum_nonneg
    intro r _
    split <;> positivity
  · unfold outcome
    rw [sum_comm]
    simp [ne_of_gt (show 0 < (R : ℝ) by exact_mod_cast hR)]

/-- The number represented by the first n digits. Appending a digit
multiplies this number by B and adds the digit. -/
private def prefixValue (R B t n : ℕ) := t / B ^ (R - n)

private lemma prefix_succ (hB : 0 < B) (t : ℕ) (r : Fin R) :
    prefixValue R B t (r.val + 1) =
      (leaf hB t r).val + B * prefixValue R B t r.val := by
  have h : R - r.val = (R - 1 - r.val) + 1 := by omega
  unfold prefixValue leaf
  simp only
  rw [show R - (r.val + 1) = R - 1 - r.val by omega, h, pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ _).symm

private lemma leaf_lex (hB : 0 < B) {t s : ℕ} (hts : t < s) (hs : s < B^R) :
    ∃ r : Fin R, leaf hB t r < leaf hB s r ∧
      ∀ q : Fin R, q < r → leaf hB t q = leaf hB s q := by
  classical
  let P := fun n => prefixValue R B t n ≠ prefixValue R B s n
  have h : ∃ n, P n := ⟨R, by simpa [P, prefixValue] using hts.ne⟩
  have hzero : ¬ P 0 := by simp [P, prefixValue, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt (hts.trans hs)]
  have hle := Nat.find_min' h (show P R by simpa [P, prefixValue] using hts.ne)
  have hpos : Nat.find h ≠ 0 := fun he => hzero (he ▸ Nat.find_spec h)
  let r : Fin R := ⟨Nat.find h - 1, by omega⟩
  have hr : r.val + 1 = Nat.find h := by dsimp [r]; omega
  have hprev (n) (hn : n < Nat.find h) : prefixValue R B t n = prefixValue R B s n :=
    not_ne_iff.mp (Nat.find_min h hn)
  have eqr := hprev r.val (by omega)
  have hne : prefixValue R B t (r.val+1) ≠ prefixValue R B s (r.val+1) := hr ▸ Nat.find_spec h
  have hmono : prefixValue R B t (r.val+1) ≤ prefixValue R B s (r.val+1) :=
    Nat.div_le_div_right hts.le
  have hlt := lt_of_le_of_ne hmono hne
  rw [prefix_succ hB t r, prefix_succ hB s r, eqr] at hlt
  refine ⟨r, Nat.lt_of_add_lt_add_right hlt, ?_⟩
  intro q hq
  change q.val < r.val at hq
  have hboth := hprev (q.val+1) (by omega)
  rw [prefix_succ hB t q, prefix_succ hB s q, hprev q.val (by omega)] at hboth
  exact Fin.ext (Nat.add_right_cancel hboth)

private lemma prefix_at_split {k l : Fin R → Fin B} (r : Fin R)
    (h : ∀ q, q < r → k q = l q) : pre l r = sibling k r (l r) := by
  funext q
  unfold pre sibling
  split <;> rename_i hq
  · exact (h _ hq).symm
  · congr 1
    exact Fin.ext (by change q.val = r.val; have := q.isLt; omega)

/-- Section 2, coverage (property 1 with `a = 1/R`): for times `t ≤ s` among the `B^R` leaves,
`y_s(A_t) ≥ 1/R`, under every colouring. -/
theorem coverage {ι : Type*} [Fintype ι] [DecidableEq ι] (hR : 1 ≤ R) (e : Fin R × Fin B × Fin M → ι)
    (hB : 0 < B) (C : Colouring R B M) (t s : ℕ) (hts : t ≤ s) (hs : s < B ^ R) :
    1 / (R : ℝ) ≤ mass (outcome e hB C s) (witness e hB C t) := by
  classical
  have hit : ∃ r : Fin R,
      e (r, leaf hB s r, C r (pre (leaf hB s) r)) ∈ witness e hB C t := by
    rcases eq_or_lt_of_le hts with rfl | hlt
    · let r : Fin R := ⟨R-1, by omega⟩
      refine ⟨r, mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩)⟩
      dsimp [r]
      omega
    · obtain ⟨r, hr, heq⟩ := leaf_lex hB hlt hs
      refine ⟨r, mem_union_left _ (mem_image.mpr ⟨(r, leaf hB s r),
        mem_filter.mpr ⟨mem_univ _, hr⟩, ?_⟩)⟩
      simp [prefix_at_split r heq]
  obtain ⟨r, hr⟩ := hit
  let i := e (r, leaf hB s r, C r (pre (leaf hB s) r))
  have hi : 1 / (R : ℝ) ≤ outcome e hB C s i := by
    unfold outcome
    apply le_trans _ (single_le_sum (fun q _ => ?_) (mem_univ r))
    · simp [i]
    · split <;> positivity
  exact hi.trans (single_le_sum (fun j _ => (outcome_mem_simplex hR e hB C s).1 j) hr)

private lemma witness_cases {ι : Type*} [DecidableEq ι] (e : Fin R × Fin B × Fin M → ι)
    (hB : 0 < B) (C : Colouring R B M) (t : ℕ) {i : ι} (hi : i ∈ witness e hB C t) :
    ∃ (r : Fin R) (j : Fin B),
      (leaf hB t r < j ∨ r.val + 1 = R ∧ j = leaf hB t r) ∧
      e (r, j, C r (sibling (leaf hB t) r j)) = i := by
  rcases mem_union.mp hi with h | h
  · obtain ⟨⟨r,j⟩, hj, he⟩ := mem_image.mp h
    exact ⟨r, j, Or.inl (mem_filter.mp hj).2, he⟩
  · obtain ⟨r, hr, he⟩ := mem_image.mp h
    refine ⟨r, leaf hB t r, Or.inr ⟨(mem_filter.mp hr).2, rfl⟩, ?_⟩
    rwa [← prefix_at_split r (fun _ _ => rfl)]

private lemma prefix_unvisited (hB : 0 < B) {s t : ℕ} (hs : s < t) (ht : t < B^R)
    (r : Fin R) (j : Fin B)
    (hj : leaf hB t r < j ∨ r.val + 1 = R ∧ j = leaf hB t r) :
    pre (leaf hB s) r ≠ sibling (leaf hB t) r j := by
  obtain ⟨q, hq, hprev⟩ := leaf_lex hB hs ht
  intro eqn
  have hlast := congrFun eqn (Fin.last r.val)
  have hj' : leaf hB s r = j := by simpa [pre, sibling] using hlast
  rcases lt_trichotomy q r with hl | rfl | hg
  · have hq' := congrFun eqn (⟨q.val, by change q.val < r.val at hl; omega⟩ : Fin (r.val+1))
    have : leaf hB s q = leaf hB t q := by simpa [pre, sibling, show q.val < r.val from hl] using hq'
    exact hq.ne this
  · rcases hj with hj | ⟨_, hj⟩
    · exact (lt_trans hq hj).ne hj'
    · exact hq.ne (hj'.trans hj)
  · have h := hprev r hg
    rcases hj with hj | ⟨hr, _⟩
    · exact hj.ne (h.symm.trans hj')
    · change r.val < q.val at hg
      have := q.isLt
      omega

private def recolour (C : Colouring R B M) (r : Fin R) (u : Fin (r.val+1) → Fin B)
    (v : Fin M) : Colouring R B M :=
  Function.update C r (Function.update (C r) u v)

private lemma history_recolour {ι : Type*} [DecidableEq ι] (e : Fin R × Fin B × Fin M → ι)
    (hB : 0 < B) (C : Colouring R B M) {T : ℕ} (t : Fin T) (ht : t.val < B^R)
    (r : Fin R) (j : Fin B)
    (hj : leaf hB t r < j ∨ r.val + 1 = R ∧ j = leaf hB t r) (v : Fin M) :
    past (outcomes e hB (recolour C r (sibling (leaf hB t) r j) v) T) t =
      past (outcomes e hB C T) t := by
  unfold past
  congr 1
  funext s i
  unfold outcomes outcome
  apply sum_congr rfl
  intro q _
  by_cases hq : q = r
  · subst q
    simp [recolour, Function.update_of_ne (prefix_unvisited hB s.isLt ht r j hj)]
  · simp [recolour, Function.update_of_ne hq]

open Classical in
/-- Section 2, the conditional probability (property 2 with `b = 1/M`): for a time `t` among the
`B^R` leaves, a coordinate `i` and every history of outcomes before `t` (that of a colouring
`C₀`), at most a `1/M` share of the colourings with that history put `i` in `A_t`. -/
theorem inclusion_le {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin R × Fin B × Fin M → ι)
    (he : Function.Injective e) (hB : 0 < B) (hM : 1 ≤ M) (T : ℕ) (t : Fin T)
    (ht : (t : ℕ) < B ^ R) (i : ι) (C₀ : Colouring R B M) :
    ((univ.filter (fun C : Colouring R B M =>
        past (outcomes e hB C T) t = past (outcomes e hB C₀ T) t ∧
          i ∈ witness e hB C t)).card : ℝ) ≤
      1 / (M : ℝ) * (univ.filter (fun C : Colouring R B M =>
        past (outcomes e hB C T) t = past (outcomes e hB C₀ T) t)).card := by
  classical
  let H := fun C : Colouring R B M => past (outcomes e hB C T) t
  let S := univ.filter (fun C => H C = H C₀ ∧ i ∈ witness e hB C t)
  let D := univ.filter (fun C => H C = H C₀)
  change (S.card : ℝ) ≤ 1 / (M : ℝ) * D.card
  by_cases hS : S.Nonempty
  · obtain ⟨C₁, hC₁⟩ := hS
    obtain ⟨r, j, hj, heq⟩ := witness_cases e hB C₁ t (mem_filter.mp hC₁).2.2
    let u := sibling (leaf hB t) r j
    let c := C₁ r u
    -- Injectivity identifies one node and one colour throughout the witness event.
    have fixed (C) (hC : C ∈ S) : C r u = c := by
      obtain ⟨q, k, _, hk⟩ := witness_cases e hB C t (mem_filter.mp hC).2.2
      have h := he (hk.trans heq.symm)
      obtain ⟨rfl, rfl, hc⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
      exact hc
    have restore (C : Colouring R B M) (hC : C ∈ S) (v : Fin M) :
        recolour (recolour C r u v) r u c = C := by
      funext q k
      by_cases eq : q = r
      · subst q
        by_cases ek : k = u
        · subst k
          simpa [recolour] using (fixed C hC).symm
        · simp [recolour, Function.update_of_ne ek]
      · simp [recolour, Function.update_of_ne eq]
    -- Recolouring that node embeds the event times all M colours in the history fibre.
    have hc : (S ×ˢ (univ : Finset (Fin M))).card ≤ D.card := by
      apply card_le_card_of_injOn (fun x => recolour x.1 r u x.2)
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (history_recolour e hB x.1 t ht r j hj x.2).trans
          (mem_filter.mp (mem_product.mp hx).1).2.1⟩
      · rintro ⟨C,v⟩ hx ⟨C',v'⟩ hx' heq'
        change recolour C r u v = recolour C' r u v' at heq'
        apply Prod.ext
        · simpa only [restore _ (mem_product.mp hx).1, restore _ (mem_product.mp hx').1] using
            congrArg (fun K => recolour K r u c) heq'
        · simpa [recolour] using congrArg (fun K : Colouring R B M => K r u) heq'
    simp only [card_product, card_univ, Fintype.card_fin] at hc
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (by exact_mod_cast hM : 0 < (M : ℝ))).2 (by exact_mod_cast hc)
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simp only [card_empty, Nat.cast_zero]
    positivity

/-- Section 2, bound (1): for `R ≥ 1`, `B ≥ 2`, `M ≥ 1`, coordinates embedded injectively (so
`RBM ≤ |ι|`) and `1 ≤ T ≤ B^R`, every forecaster has `E[Cal_T] ≥ (1/R - 2/M) T`. -/
theorem tree_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (hR : 1 ≤ R) (hB2 : 2 ≤ B) (hM : 1 ≤ M)
    (e : Fin R × Fin B × Fin M → ι) (he : Function.Injective e) (hB : 0 < B) (T : ℕ)
    (hT1 : 1 ≤ T) (hT : T ≤ B ^ R) (F : Forecaster ι) :
    (1 / (R : ℝ) - 2 / M) * T ≤ expectedCal e hB F T := by
  classical
  let N := Fintype.card (Colouring R B M)
  let : Nonempty (Colouring R B M) := ⟨fun _ _ => ⟨0, hM⟩⟩
  have hN : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := Colouring R B M)
  have hu : ∑ _ : Colouring R B M, 1 / (N : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change (N : ℝ) * (1 / N) = 1
    field_simp
  have h := expected_cal_ge (fun _ : Colouring R B M => 1 / (N : ℝ)) (fun _ => by positivity) hu
    (fun C => outcomes e hB C T) (fun C t => outcome_mem_simplex hR e hB C t)
    (fun C t => witness e hB C t) (1 / (R : ℝ)) (1 / (M : ℝ)) (by positivity)
    (fun C t s hts => coverage hR e hB C t s hts (s.isLt.trans_le hT)) (by
      intro t i C₀
      have hi := inclusion_le e he hB hM T t (t.isLt.trans_le hT) i C₀
      simp only [sum_const, nsmul_eq_mul, ← mul_assoc]
      convert!
        mul_le_mul_of_nonneg_right hi (show 0 ≤ 1 / (N : ℝ) by positivity)) F
  rw [← mul_sum] at h
  simpa only [expectedCal, N, one_div_mul_eq_div, mul_one_div] using h

end Tree

/-- Section 4: `R = ⌊1/(4ε)⌋`. -/
def depthOf (ε : ℝ) : ℕ := ⌊1 / (4 * ε)⌋₊

/-- Section 4: `M = 4R`. -/
def coloursOf (ε : ℝ) : ℕ := 4 * depthOf ε

/-- Section 4: `B = ⌊d / (4R²)⌋`. -/
def branchingOf (ε : ℝ) (d : ℕ) : ℕ := ⌊(d : ℝ) / (4 * (depthOf ε : ℝ) ^ 2)⌋₊

/-- Section 4, the constants: for `0 < ε ≤ 1/8` and `d ≥ ε^(-7/3)`, `RBM ≤ d`, `R ≥ 1/(8ε)`,
`d/(4R²) ≥ 4dε² ≥ 4d^(1/7)`, `B ≥ 2d^(1/7) ≥ 2`, `B^R ≥ d^(1/(56ε))` and
`1/R - 2/M = 1/(2R) ≥ 2ε`. -/
theorem constants (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (d : ℕ)
    (hd : ε ^ (-(7 / 3 : ℝ)) ≤ d) :
    depthOf ε * branchingOf ε d * coloursOf ε ≤ d ∧
      1 / (8 * ε) ≤ depthOf ε ∧
      4 * d * ε ^ 2 ≤ (d : ℝ) / (4 * (depthOf ε : ℝ) ^ 2) ∧
      4 * (d : ℝ) ^ (1 / 7 : ℝ) ≤ 4 * d * ε ^ 2 ∧
      2 * (d : ℝ) ^ (1 / 7 : ℝ) ≤ branchingOf ε d ∧
      2 ≤ branchingOf ε d ∧
      (d : ℝ) ^ (1 / (56 * ε)) ≤ (branchingOf ε d : ℝ) ^ depthOf ε ∧
      1 / (depthOf ε : ℝ) - 2 / coloursOf ε = 1 / (2 * depthOf ε) ∧
      2 * ε ≤ 1 / (2 * (depthOf ε : ℝ)) := by
  let R := depthOf ε
  let B := branchingOf ε d
  have hr : (R : ℝ) ≤ 1 / (4 * ε) := Nat.floor_le (by positivity)
  have hr' : 1 / (4 * ε) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have htwo : (2 : ℝ) ≤ 1 / (4 * ε) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hrlo : 1 / (8 * ε) ≤ (R : ℝ) := by
    rw [show 1 / (8 * ε) = (1 / (4 * ε)) / 2 by ring]
    linarith
  have hR : 0 < (R : ℝ) := lt_of_lt_of_le (by positivity) hrlo
  have hrε : (R : ℝ) * (4 * ε) ≤ 1 := (le_div_iff₀ (by positivity)).1 hr
  have hb : (B : ℝ) ≤ (d : ℝ) / (4 * (R : ℝ)^2) := Nat.floor_le (by positivity)
  have hb' : (d : ℝ) / (4 * (R : ℝ)^2) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd1 : (1 : ℝ) ≤ d := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε
    (by linarith) (show -(7 / 3 : ℝ) ≤ 0 by norm_num)).trans hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hroot := Real.one_le_rpow hd1 (show (0 : ℝ) ≤ 1/7 by norm_num)
  have hden : 4 * (d : ℝ) * ε^2 ≤ (d : ℝ) / (4 * (R : ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).2
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ (R : ℝ) * (4 * ε)) hrε
    linarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) d)]
  have hscale : (ε ^ (-(7/3 : ℝ))) ^ (6/7 : ℝ) ≤ (d : ℝ) ^ (6/7 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hd (by norm_num)
  rw [← Real.rpow_mul hε.le, show -(7/3 : ℝ) * (6/7) = -(2 : ℝ) by norm_num,
    Real.rpow_neg hε.le, Real.rpow_two] at hscale
  have hscaled : 1 ≤ (d : ℝ) ^ (6/7 : ℝ) * ε^2 := by
    exact (div_le_iff₀ (by positivity)).1 (by simpa [one_div] using hscale)
  have hpower : (d : ℝ) ^ (1/7 : ℝ) * (d : ℝ) ^ (6/7 : ℝ) = d := by
    rw [← Real.rpow_add hdpos]
    norm_num
  have hroot2 : 4 * (d : ℝ) ^ (1/7 : ℝ) ≤ 4 * d * ε^2 := by
    have hh := mul_le_mul_of_nonneg_left hscaled (le_trans zero_le_one hroot)
    rw [← mul_assoc, hpower, mul_one] at hh
    linarith
  have hB : 2 * (d : ℝ) ^ (1/7 : ℝ) ≤ B := by linarith
  refine ⟨?_, hrlo, hden, hroot2, hB, ?_, ?_, ?_, ?_⟩
  · have hh := (le_div_iff₀ (by positivity)).1 hb
    change R * B * (4 * R) ≤ d
    exact_mod_cast (show (R : ℝ) * B * (4 * R) ≤ d by linarith only [hh])
  · exact_mod_cast (show (2 : ℝ) ≤ B by linarith)
  · calc
      _ ≤ (d : ℝ) ^ ((1/7 : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le hd1 (by
        rw [show 1 / (56 * ε) = (1/7 : ℝ) * (1/(8*ε)) by ring]
        linarith)
      _ = ((d : ℝ) ^ (1/7 : ℝ)) ^ R := by rw [Real.rpow_mul hdpos.le, Real.rpow_natCast]
      _ ≤ (B : ℝ) ^ R := pow_le_pow_left₀ (by positivity) (by linarith) _
  · change 1 / (R : ℝ) - 2 / ((4 * R : ℕ) : ℝ) = 1 / (2 * R)
    push_cast
    field_simp
    ring
  · exact (le_div_iff₀ (by positivity : 0 < 2 * (R : ℝ))).2 (by linarith)

/-- The theorem with simplex outcomes: for `0 < ε ≤ 1/8`, `d ≥ ε^(-7/3)` and every integer
`1 ≤ T ≤ d^(1/(56ε))`, the coloured tree with the constants of Section 4, embedded in `[d]` by any
injection (one exists), forces `E[Cal_T] ≥ 2εT` on every forecaster on `Δ_d`. -/
theorem simplex_outcome_bound (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (d : ℕ)
    (hd : ε ^ (-(7 / 3 : ℝ)) ≤ d) (T : ℕ) (hT1 : 1 ≤ T) (hT : (T : ℝ) ≤ (d : ℝ) ^ (1 / (56 * ε))) :
    ∃ hB : 0 < branchingOf ε d,
      (∃ e : Fin (depthOf ε) × Fin (branchingOf ε d) × Fin (coloursOf ε) → Fin d,
        Function.Injective e) ∧
      ∀ e : Fin (depthOf ε) × Fin (branchingOf ε d) × Fin (coloursOf ε) → Fin d,
        Function.Injective e → ∀ F : Forecaster (Fin d),
          2 * ε * T ≤ expectedCal e hB F T := by
  obtain ⟨hcard, hr, _, _, _, hb, hsize, heq, hcoef⟩ := constants ε hε hε8 d hd
  have hR' : 0 < (depthOf ε : ℝ) := lt_of_lt_of_le (by positivity) hr
  have hR : 0 < depthOf ε := by exact_mod_cast hR'
  have hM : 1 ≤ coloursOf ε := by unfold coloursOf; omega
  have hB : 0 < branchingOf ε d := by omega
  refine ⟨hB, ?_, ?_⟩
  · have hc : Fintype.card (Fin (depthOf ε) × Fin (branchingOf ε d) × Fin (coloursOf ε)) ≤
        Fintype.card (Fin d) := by simpa [mul_assoc] using hcard
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨e, e.injective⟩
  · intro e he F
    have hT' : T ≤ branchingOf ε d ^ depthOf ε := by exact_mod_cast hT.trans hsize
    exact (mul_le_mul_of_nonneg_right (heq.symm ▸ hcoef : 2 * ε ≤ 1 / (depthOf ε : ℝ) - 2 / coloursOf ε)
      (Nat.cast_nonneg T)).trans (tree_bound hR hb hM e he hB T hT1 hT' F)

/-- Randomized forecasters, with finitely many coin values: the private coin `θ` is drawn with
probability `ρ θ`, independently of the colours, and the forecaster plays `F θ`. Under the law of
`simplex_outcome_bound` (which asserts that `0 < B` and an injection `e` exist), `E[Cal_T]`,
the `ρ`-average of the expected calibration errors given the coin, is at least `2εT`. -/
theorem randomized_bound (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (d : ℕ)
    (hd : ε ^ (-(7 / 3 : ℝ)) ≤ d) (T : ℕ) (hT1 : 1 ≤ T) (hT : (T : ℝ) ≤ (d : ℝ) ^ (1 / (56 * ε)))
    (hB : 0 < branchingOf ε d)
    (e : Fin (depthOf ε) × Fin (branchingOf ε d) × Fin (coloursOf ε) → Fin d)
    (he : Function.Injective e) {Θ : Type*} [Fintype Θ] (ρ : Θ → ℝ) (hρ0 : ∀ θ, 0 ≤ ρ θ)
    (hρ1 : ∑ θ, ρ θ = 1) (F : Θ → Forecaster (Fin d)) :
    2 * ε * T ≤ ∑ θ, ρ θ * expectedCal e hB (F θ) T := by
  obtain ⟨_, _, h⟩ := simplex_outcome_bound ε hε hε8 d hd T hT1 hT
  calc
    _ = ∑ θ, ρ θ * (2 * ε * T) := by rw [← sum_mul, hρ1, one_mul]
    _ ≤ _ := sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h e he (F θ)) (hρ0 θ)

end SimplexRate
