module

public import Coxian.GreedyBound

/-!
# From a feasible prefix list to normalized serial phase mixtures

The j-th weight is the j-th proper prefix coefficient divided by the
product of the first j+1 rates, using zero-based indices. A serial law
mixes convolutions of the first 1, 2, ... exponential phases. Reversing
the direction of this chain makes each mixture an initial distribution
on the same transient states.

For s ≥ 0 the resulting transform solves the original resolvent equation.
With input −T1 and an injective matrix action, its value at s=0 is 1
in every coordinate, so all rows of weights are probability vectors.
-/

@[expose] public noncomputable section

namespace Coxian.Greedy

variable {ι : Type*} [Fintype ι]

/-- Row weights on the successive prefixes of the common rate list. -/
def weights (T : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : List ℝ → List ℝ
  | [] => []
  | a :: rs => q i / a :: (weights T (step T a q) i rs).map (fun p => p / a)

/-- The Laplace transform of a mixture of serial exponential prefixes.
Only lists of matching lengths are used for probability laws. -/
def serial (s : ℝ) : List ℝ → List ℝ → ℝ
  | a :: rs, p :: ps => a / (s+a) * (p + serial s rs ps)
  | _, _ => 0

def transform (T : ι → ι → ℝ) (q : ι → ℝ) (rs : List ℝ) (s : ℝ) (i : ι) : ℝ :=
  serial s rs (weights T q i rs)

variable {T : ι → ι → ℝ} {q : ι → ℝ} {rs : List ℝ} {s : ℝ}

lemma Feasible.positive (h : Feasible T q rs) : ∀ a ∈ rs, 0 < a := by
  induction rs generalizing q with
  | nil => simp
  | cons a rs ih =>
    obtain ⟨_, ha, ht⟩ := h
    exact List.forall_mem_cons.mpr ⟨ha, ih ht⟩

lemma weights_length (T : ι → ι → ℝ) (q : ι → ℝ) (i : ι) (rs : List ℝ) :
    (weights T q i rs).length = rs.length := by
  induction rs generalizing q with
  | nil => rfl
  | cons a rs ih => simp [weights, ih]

lemma weights_nonneg (h : Feasible T q rs) (i : ι) :
    ∀ p ∈ weights T q i rs, 0 ≤ p := by
  induction rs generalizing q with
  | nil => simp [weights]
  | cons a rs ih =>
    obtain ⟨hq, ha, ht⟩ := h
    intro p hp
    rw [weights] at hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact div_nonneg (hq i) ha.le
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact div_nonneg (ih ht r hr) ha.le

lemma serial_scale (s a : ℝ) (rs ps : List ℝ) :
    serial s rs (ps.map (fun p => p / a)) = serial s rs ps / a := by
  induction rs generalizing ps with
  | nil => cases ps <;> simp [serial]
  | cons x rs ih =>
    cases ps with
    | nil => simp [serial]
    | cons p ps =>
      rw [List.map_cons, serial, serial, ih]
      ring

lemma serial_zero {ps : List ℝ} (hp : ∀ a ∈ rs, 0 < a) (hlen : ps.length = rs.length) :
    serial 0 rs ps = ps.sum := by
  induction rs generalizing ps with
  | nil => simpa [serial] using congrArg List.sum (List.eq_nil_of_length_eq_zero hlen).symm
  | cons x rs ih =>
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp hp
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [serial, ih ht hlen, zero_add, div_self hx.ne', one_mul, List.sum_cons]

/-- The factor 1/(s+a) multiplies the current state and the entire tail. -/
lemma transform_cons {a : ℝ} (ha : 0 < a) (T : ι → ι → ℝ)
    (q : ι → ℝ) (rs : List ℝ) (s : ℝ) :
    transform T q (a :: rs) s =
      fun i => (q i + transform T (step T a q) rs s i) / (s+a) := by
  funext i
  unfold transform
  rw [weights, serial, serial_scale, ← add_div]
  rw [div_mul_div_comm, mul_comm a, mul_div_mul_right _ _ ha.ne']

lemma action_add_div (T : ι → ι → ℝ) (q v : ι → ℝ) (a : ℝ) (i : ι) :
    action T (fun j => (q j + v j) / a) i =
      (action T q i + action T v i) / a := by
  unfold action
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- Finite telescoping proves the resolvent equation, without an inverse. -/
theorem transform_solves (h : Feasible T q rs) (hs : 0 ≤ s) (i : ι) :
    s * transform T q rs s i - action T (transform T q rs s) i = q i := by
  induction rs generalizing q with
  | nil =>
    change q = 0 at h
    simp [h, transform, serial, action]
  | cons a rs ih =>
    obtain ⟨_, ha, ht⟩ := h
    have he := ih ht
    change s * transform T (step T a q) rs s i -
      action T (transform T (step T a q) rs s) i = action T q i + a * q i at he
    rw [transform_cons ha, action_add_div, ← mul_div_assoc, ← sub_div,
      div_eq_iff (ne_of_gt (add_pos_of_nonneg_of_pos hs ha))]
    linarith

/-- At input −T1 and s=0, injectivity forces unit row sums. -/
theorem weights_normalized (h : Feasible T q rs)
    (hexit : ∀ i, q i = -action T (fun _ => 1) i)
    (hinj : Function.Injective (action T)) (i : ι) :
    (weights T q i rs).sum = 1 := by
  have he : transform T q rs 0 = fun _ => 1 := by
    apply hinj
    funext j
    have hj := transform_solves h (le_refl 0) j
    linarith [hexit j]
  rw [← serial_zero h.positive (weights_length T q i rs)]
  exact congrFun he i

end Coxian.Greedy
