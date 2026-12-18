module

public import Coxian.GreedySigns
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Ring

/-!
# Greedy updates for finite real Metzler matrices

Rows and states are real functions on any finite index type. The action
uses actual matrix entries. Commutation, positivity on a zero coordinate,
and the bidiagonal update of each remaining coefficient row are derived
from these data.
-/

@[expose] public noncomputable section

namespace Coxian.Greedy
open scoped Classical

variable {ι : Type*} [Fintype ι]

def Metzler (T : ι → ι → ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ T i j

def Nonneg (q : ι → ℝ) : Prop := ∀ i, 0 ≤ q i

def action (T : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : ℝ := ∑ j, T i j * q j

def step (T : ι → ι → ℝ) (x : ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  action T q i + x * q i

/-- All true factors have been applied. -/
def finalState (T : ι → ι → ℝ) (q : ι → ℝ) : List ℝ → (ι → ℝ)
  | [] => q
  | x :: xs => finalState T (step T x q) xs

/-- One coordinate of the input and all proper true-prefix updates. -/
def coeff (T : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : List ℝ → List ℝ
  | [] => []
  | x :: xs => q i :: coeff T (step T x q) i xs

variable {T : ι → ι → ℝ} {q : ι → ℝ} {rs : List ℝ}

lemma at_zero (hT : Metzler T) (hq : Nonneg q) {i : ι} (hi : q i = 0) :
    0 ≤ action T q i := by
  apply Finset.sum_nonneg
  intro j _
  by_cases h : i = j
  · subst j
    simp [hi]
  exact mul_nonneg (hT i j h) (hq j)

lemma step_at_zero (hT : Metzler T) (hq : Nonneg q) {i : ι} (hi : q i = 0) (a : ℝ) :
    0 ≤ step T a q i := by
  simpa [step, hi] using at_zero hT hq hi

lemma action_step (T : ι → ι → ℝ) (q : ι → ℝ) (x : ℝ) (i : ι) :
    action T (step T x q) i = action T (action T q) i + x * action T q i := by
  change (∑ j, T i j * (action T q j + x * q j)) =
    (∑ j, T i j * action T q j) + x * (∑ j, T i j * q j)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma step_comm (T : ι → ι → ℝ) (q : ι → ℝ) (x a : ℝ) :
    step T x (step T a q) = step T a (step T x q) := by
  funext i
  change action T (step T a q) i + x * step T a q i =
    action T (step T x q) i + a * step T x q i
  rw [action_step, action_step]
  unfold step
  ring

lemma final_step (T : ι → ι → ℝ) (q : ι → ℝ) (x : ℝ) (rs : List ℝ) :
    finalState T (step T x q) rs = step T x (finalState T q rs) := by
  induction rs generalizing q with
  | nil => rfl
  | cons a rs ih =>
    rw [finalState, step_comm T q a x, ih, finalState]

lemma final_zero_step (hz : finalState T q rs = 0) (x : ℝ) :
    finalState T (step T x q) rs = 0 := by
  rw [final_step, hz]
  funext i
  simp [step, action]

lemma coeff_length (T : ι → ι → ℝ) (q : ι → ℝ) (i : ι) (rs : List ℝ) :
    (coeff T q i rs).length = rs.length := by
  induction rs generalizing q with
  | nil => rfl
  | cons a rs ih => simp [coeff, ih]

lemma coeff_head (hz : finalState T q rs = 0) (i : ι) :
    (coeff T q i rs).headD 0 = q i := by
  cases rs with
  | nil =>
    change q = 0 at hz
    simp [hz, coeff]
  | cons => rfl

/-- Appending an extra rate before the true suffix acts bidiagonally on its row. -/
lemma coeff_advance (hz : finalState T q rs = 0) (i : ι) (x : ℝ) :
    coeff T (step T x q) i rs =
      advance (rs.map (fun a => x-a)) (coeff T q i rs) := by
  induction rs generalizing q with
  | nil => rfl
  | cons a rs ih =>
    change finalState T (step T a q) rs = 0 at hz
    rw [coeff, coeff, List.map_cons, advance, coeff_head hz,
      step_comm T q a x, ih hz]
    congr 1
    unfold step
    ring

/-- Sum of row budgets plus the number of unprocessed true rates. -/
def fuel (T : ι → ι → ℝ) (q : ι → ℝ) (rs : List ℝ) : ℕ :=
  rs.length + ∑ i, budget (coeff T q i rs)

lemma fuel_true (T : ι → ι → ℝ) (q : ι → ℝ) (a : ℝ) (rs : List ℝ) :
    fuel T (step T a q) rs < fuel T q (a :: rs) := by
  have hb : ∑ i, budget (coeff T (step T a q) i rs) ≤
      ∑ i, budget (coeff T q i (a :: rs)) := by
    refine Finset.sum_le_sum ?_
    intro i _
    rw [coeff]
    exact budget_tail _ _
  unfold fuel
  rw [List.length_cons]
  omega

/-- The extra shifts every row by nonnegative differences, and the
contact at i uses one strict unit of the total budget. -/
lemma fuel_extra (hT : Metzler T) (hz : finalState T q rs = 0)
    {x : ℝ} (hx : ∀ a ∈ rs, a < x) (hnew : Nonneg (step T x q))
    {i : ι} (hi : 0 < q i) (hcontact : step T x q i = 0) :
    fuel T (step T x q) rs < fuel T q rs := by
  let cs := rs.map (fun a => x-a)
  have hc : ∀ c ∈ cs, 0 < c := by
    intro c h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact sub_pos.mpr (hx a ha)
  apply Nat.add_lt_add_left
  apply Finset.sum_lt_sum
  · intro j _
    rw [coeff_advance hz]
    exact budget_advance (cs := cs) (fun c h => (hc c h).le) _
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [coeff_advance hz]
  have hlen : cs.length = (coeff T q i rs).length := by simp [cs, coeff_length]
  apply contact_cost hlen hc
  · rwa [coeff_head hz]
  · rw [← coeff_advance hz, coeff_head (final_zero_step hz x)]
    exact hcontact
  · rw [← coeff_advance hz]
    cases rs with
    | nil => simp [coeff]
    | cons a rs =>
      rw [coeff, List.tail_cons]
      have htail : finalState T (step T a (step T x q)) rs = 0 :=
        final_zero_step hz x
      rw [coeff_head htail]
      exact step_at_zero hT hnew hcontact a

theorem fuel_bounds (T : ι → ι → ℝ) (q : ι → ℝ) (rs : List ℝ) :
    fuel T q rs ≤ rs.length + ∑ i, runs false (coeff T q i rs) ∧
    fuel T q rs ≤ rs.length + Fintype.card ι * ((rs.length-1)/2) := by
  constructor
  · exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
      (budget_bounds (coeff T q i rs)).1) _
  · have hb : ∑ i, budget (coeff T q i rs) ≤ ∑ _i : ι, (rs.length-1)/2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      simpa only [coeff_length] using (budget_bounds (coeff T q i rs)).2
    rw [Finset.sum_const_nat (m := (rs.length-1)/2) (fun _ _ => rfl),
      Finset.card_univ] at hb
    exact Nat.add_le_add_left hb _

end Coxian.Greedy
