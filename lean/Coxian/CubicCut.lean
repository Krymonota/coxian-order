module

public import Coxian.CutInterpolation
public import Mathlib.Analysis.Real.Sqrt

/-!
# An exact cubic obstruction for sorted Coxian lists

Translate the original variable by +1/2. If ρ is the real zero of
the original cubic, put d=ρ+1/2>0. The shifted cubic is
x(x+1/2)²−d(d+1/2)². A cut leaves a finite set of distinct poles s
strictly to the right of d. The real extra nodes in the cut are a list,
so ties and arbitrary magnitudes are allowed.

The theorem `extra_count` derives |s|−1 ≤ length extras from the four
nonnegative prefix tests. Its proof is entirely finite.
-/

@[expose] public noncomputable section

namespace Coxian.Cut
open Finset

/-- Shifted cubic used in the obstruction. -/
def q (d x : ℝ) : ℝ := x * (x + 1/2)^2 - d * (d + 1/2)^2

/-- Complex evaluation of the same cubic. -/
def qc (d : ℝ) (z : ℂ) : ℂ := z * (z + 1/2)^2 - ↑d * (↑d + 1/2)^2

lemma q_cast (d x : ℝ) : (↑(q d x) : ℂ) = qc d x := by
  simp [q, qc]

/-- First divided difference, including repeated arguments. -/
def slope (a b : ℝ) : ℝ := a^2 + a*b + b^2 + a + b + 1/4

lemma slope_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < slope a b := by
  unfold slope
  positivity

lemma q_pos {d a : ℝ} (hd : 0 < d) (ha : d < a) : 0 < q d a := by
  have he : q d a = (a - d) * slope a d := by unfold q slope; ring
  rw [he]
  exact mul_pos (sub_pos.mpr ha) (slope_pos (hd.trans ha) hd)

/-- The four-term Newton identity, valid also when the next nodes coincide. -/
lemma q_newton (d a b c x : ℝ) :
    q d x = q d a + slope a b * (x-a) +
      (a+b+c+1) * ((x-a)*(x-b)) + (x-a)*(x-b)*(x-c) := by
  unfold q slope
  ring

/-- A nonreal zero from the quadratic factor after removing the real zero d. -/
theorem nonreal_zero {d : ℝ} (hd : 0 < d) :
    ∃ z : ℂ, qc d z = 0 ∧ ∀ x : ℝ, z ≠ ↑x := by
  let t := Real.sqrt (d * (3*d+2))
  have hrad : 0 < d * (3*d+2) := by positivity
  have ht : 0 < t := Real.sqrt_pos_of_pos hrad
  have hsq : (↑t : ℂ)^2 = ↑d * (3*↑d+2) := by
    exact_mod_cast Real.sq_sqrt hrad.le
  let z : ℂ := ↑(-(d+1)/2) + ↑(t/2) * Complex.I
  refine ⟨z, ?_, ?_⟩
  · have hquad : (2*z + ↑d + 1)^2 + ↑d * (3*↑d+2) = 0 := by
      have hlin : 2*z + ↑d + 1 = ↑t * Complex.I := by
        simp only [z, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add,
          Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
      rw [hlin, mul_pow, Complex.I_sq, hsq]
      ring
    calc
      qc d z = (z - ↑d) * ((2*z + ↑d + 1)^2 + ↑d * (3*↑d+2)) / 4 := by
        unfold qc
        ring
      _ = 0 := by rw [hquad]; ring
  · intro x hx
    have him := congrArg Complex.im hx
    simp [z] at him
    linarith

/-- The four tested coefficients of the residue sum in the Newton basis. -/
def m0 (s : Finset ℝ) (w : ℝ → ℝ) : ℝ := ∑ x ∈ s, w x
def m1 (s : Finset ℝ) (w : ℝ → ℝ) (a : ℝ) : ℝ := ∑ x ∈ s, w x * (x-a)
def m2 (s : Finset ℝ) (w : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ x ∈ s, w x * ((x-a)*(x-b))
def m3 (s : Finset ℝ) (w : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  ∑ x ∈ s, w x * ((x-a)*(x-b)*(x-c))

/-- The zero functional and positive Newton coefficients force all four moments to vanish. -/
theorem newton_vanish {s : Finset ℝ} {w : ℝ → ℝ} {d a b c : ℝ}
    (hd : 0 < d) (ha : d < a) (hb : d < b) (hc : d < c)
    (hzero : ∑ x ∈ s, w x * q d x = 0)
    (h0 : 0 ≤ m0 s w) (h1 : 0 ≤ m1 s w a)
    (h2 : 0 ≤ m2 s w a b) (h3 : 0 ≤ m3 s w a b c) :
    m0 s w = 0 ∧ m1 s w a = 0 ∧ m2 s w a b = 0 ∧ m3 s w a b c = 0 := by
  have hsum : q d a * m0 s w + slope a b * m1 s w a +
      (a+b+c+1) * m2 s w a b + m3 s w a b c = 0 := by
    rw [← hzero]
    unfold m0 m1 m2 m3
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [q_newton d a b c x]
    ring
  have hp := q_pos hd ha
  have hq := slope_pos (hd.trans ha) (hd.trans hb)
  have hr : 0 < a+b+c+1 := by linarith
  have h0' := mul_nonneg hp.le h0
  have h1' := mul_nonneg hq.le h1
  have h2' := mul_nonneg hr.le h2
  have e0 : q d a * m0 s w = 0 := by linarith only [hsum, h0', h1', h2', h3]
  have e1 : slope a b * m1 s w a = 0 := by linarith only [hsum, h0', h1', h2', h3]
  have e2 : (a+b+c+1) * m2 s w a b = 0 := by linarith only [hsum, h0', h1', h2', h3]
  exact ⟨(mul_eq_zero.mp e0).resolve_left hp.ne',
    (mul_eq_zero.mp e1).resolve_left hq.ne',
    (mul_eq_zero.mp e2).resolve_left hr.ne', by linarith only [hsum, e0, e1, e2]⟩

/-- At a nonreal zero z of q, the quotient q(x)/(z−x) is quadratic in x.
The first three vanishing Newton moments kill its residue sum. -/
theorem quotient_vanish {s : Finset ℝ} {w : ℝ → ℝ} {d a b : ℝ} {z : ℂ}
    (hq : qc d z = 0) (hz : ∀ x : ℝ, z ≠ ↑x)
    (h0 : m0 s w = 0) (h1 : m1 s w a = 0) (h2 : m2 s w a b = 0) :
    ∑ x ∈ s, (↑(w x * q d x) : ℂ) / (z-x) = 0 := by
  let A : ℂ := (↑a)^2 + ↑a*z + z^2 + ↑a + z + 1/4
  let B : ℂ := ↑a + ↑b + z + 1
  calc
    _ = -(A * ↑(m0 s w) + B * ↑(m1 s w a) + ↑(m2 s w a b)) := by
      unfold m0 m1 m2
      simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro x _
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, q_cast]
      rw [div_eq_iff (sub_ne_zero.mpr (hz x))]
      calc
        _ = ↑(w x) * (qc d x - qc d z) := by rw [hq, sub_zero]
        _ = _ := by unfold A B qc; ring
    _ = 0 := by simp [h0, h1, h2]

/-- The real product of the extra factors. The list retains multiplicities. -/
def extras : List ℝ → ℝ → ℝ
  | [], _ => 1
  | y :: ys, x => (x-y) * extras ys x

lemma extras_cast (ys : List ℝ) (x : ℝ) :
    (↑(extras ys x) : ℂ) = factors ys x := by
  induction ys with
  | nil => simp [extras, factors]
  | cons y ys ih => simp [extras, factors, ih]

/-- The unscaled signed residue after the cut. -/
def weight (s : Finset ℝ) (ys : List ℝ) (d x : ℝ) : ℝ :=
  extras ys x / (q d x * ∏ r ∈ s.erase x, (x-r))

lemma weight_cancel {s : Finset ℝ} {ys : List ℝ} {d x : ℝ}
    (hd : 0 < d) (hx : d < x) :
    (↑(weight s ys d x * q d x) : ℂ) = factors ys x / poleProd (s.erase x) x := by
  have h : q d x ≠ 0 := (q_pos hd hx).ne'
  unfold weight
  rw [div_mul_eq_div_div, div_right_comm, div_mul_cancel₀ _ h]
  simp [extras_cast, poleProd]

/-- Four nonnegative prefix coefficients imply at least |s|−1 real extras.
No separation or ordering of the extras is needed. The next three nodes
may coincide and need only be strictly to the right of the cut. -/
theorem extra_count {s : Finset ℝ} {ys : List ℝ} {d a b c : ℝ}
    (hd : 0 < d) (hs : ∀ x ∈ s, d < x)
    (ha : d < a) (hb : d < b) (hc : d < c)
    (h0 : 0 ≤ m0 s (weight s ys d)) (h1 : 0 ≤ m1 s (weight s ys d) a)
    (h2 : 0 ≤ m2 s (weight s ys d) a b) (h3 : 0 ≤ m3 s (weight s ys d) a b c) :
    s.card ≤ ys.length + 1 := by
  by_contra! hsmall
  let w := weight s ys d
  have hzero : ∑ x ∈ s, w x * q d x = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← product_sum_zero (s := s) (ys := ys) (by omega)]
    unfold dd
    exact Finset.sum_congr rfl (fun x hx => weight_cancel hd (hs x hx))
  obtain ⟨e0, e1, e2, _⟩ := newton_vanish hd ha hb hc hzero h0 h1 h2 h3
  obtain ⟨z, hq, hz⟩ := nonreal_zero hd
  have he : factors ys z / poleProd s z = 0 := by
    rw [← cauchy_product (s := s) (ys := ys) (by omega) hz]
    refine Eq.trans ?_ (quotient_vanish hq hz e0 e1 e2)
    unfold dd
    refine Finset.sum_congr rfl ?_
    intro x hx
    dsimp only [w]
    rw [weight_cancel hd (hs x hx), div_right_comm]
  exact div_ne_zero (factors_ne_zero ys hz) (poleProd_ne_zero s hz) he

end Coxian.Cut
