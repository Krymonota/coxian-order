module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Finite interpolation for a product of real linear factors

The poles form a finite set of distinct real numbers. The extra nodes
form a list and may repeat or coincide with poles. No polynomial or
rational-function library is needed. The two main identities are
`product_sum_zero` and `cauchy_product`.
-/

@[expose] public noncomputable section

namespace Coxian.Cut
open Finset

/-- The value of the monic product with the indicated real nodes. -/
def factors : List ℝ → ℂ → ℂ
  | [], _ => 1
  | y :: ys, z => (z - y) * factors ys z

/-- The monic product on the remaining true poles. -/
def poleProd (s : Finset ℝ) (z : ℂ) : ℂ := ∏ x ∈ s, (z - x)

/-- A finite divided difference on distinct poles. -/
def dd (s : Finset ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑ x ∈ s, f x / poleProd (s.erase x) x

lemma factors_ne_zero (ys : List ℝ) {z : ℂ} (hz : ∀ x : ℝ, z ≠ ↑x) :
    factors ys z ≠ 0 := by
  induction ys with
  | nil => simp [factors]
  | cons y ys ih => exact mul_ne_zero (sub_ne_zero.mpr (hz y)) ih

lemma poleProd_ne_zero (s : Finset ℝ) {z : ℂ} (hz : ∀ x : ℝ, z ≠ ↑x) :
    poleProd s z ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun x _ => sub_ne_zero.mpr (hz x)

lemma poleProd_erase {s : Finset ℝ} {a : ℝ} (ha : a ∈ s) (z : ℂ) :
    poleProd s z = (z - a) * poleProd (s.erase a) z := by
  exact (Finset.mul_prod_erase s (fun x : ℝ => z - x) ha).symm

/-- Multiplication by one nodal factor cancels the corresponding node. -/
lemma dd_cancel {s : Finset ℝ} {a : ℝ} (ha : a ∈ s) (f : ℝ → ℂ) :
    dd s (fun x => (↑x - ↑a) * f x) = dd (s.erase a) f := by
  unfold dd
  rw [← Finset.sum_erase_add _ _ ha]
  simp only [sub_self, zero_mul, zero_div, add_zero]
  refine Finset.sum_congr rfl ?_
  intro x hx
  obtain ⟨hxa, hxs⟩ := Finset.mem_erase.mp hx
  have ha' : a ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxa, ha⟩
  have hne : (↑x : ℂ) - ↑a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxa)
  rw [poleProd_erase ha', Finset.erase_right_comm]
  exact mul_div_mul_left _ _ hne

/-- The two-node divided-difference recurrence. -/
lemma dd_step {s : Finset ℝ} {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (f : ℝ → ℂ) :
    (↑a - ↑b) * dd s f = dd (s.erase b) f - dd (s.erase a) f := by
  rw [← dd_cancel hb, ← dd_cancel ha]
  unfold dd
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

lemma dd_one {s : Finset ℝ} (hs : s.Nonempty) :
    dd s (fun _ => 1) = if s.card = 1 then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨a, ha⟩ := hs
    by_cases h : s.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h
      simp [dd, poleProd]
    have hcard : 0 < (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp hcard
    obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
    have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
    have hab : (↑a : ℂ) - ↑b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hba)
    apply mul_left_cancel₀ hab
    rw [dd_step ha hb, ih _ (Finset.erase_ssubset hb) ⟨a, ha'⟩,
      ih _ (Finset.erase_ssubset ha) ⟨b, hb'⟩,
      Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, ite_eq_right h]
    ring

/-- Partial fractions of the reciprocal of the pole product. -/
lemma dd_reciprocal {s : Finset ℝ} (hs : s.Nonempty)
    {z : ℂ} (hz : ∀ x : ℝ, z ≠ ↑x) :
    dd s (fun x => 1 / (z - x)) = 1 / poleProd s z := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨a, ha⟩ := hs
    by_cases h : s.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h
      simp [dd, poleProd]
    have hcard : 0 < (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp hcard
    obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
    have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
    have hab : (↑a : ℂ) - ↑b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hba)
    have recErase (x : ℝ) (hx : x ∈ s) :
        1 / poleProd (s.erase x) z = (z - x) / poleProd s z := by
      rw [poleProd_erase hx z]
      simpa using (mul_div_mul_left 1 (poleProd (s.erase x) z) (sub_ne_zero.mpr (hz x))).symm
    apply mul_left_cancel₀ hab
    rw [dd_step ha hb, ih _ (Finset.erase_ssubset hb) ⟨a, ha'⟩,
      ih _ (Finset.erase_ssubset ha) ⟨b, hb'⟩, recErase b hb, recErase a ha]
    ring

/-- The leading interpolation coefficient vanishes at degree at most |s|−2. -/
theorem product_sum_zero {s : Finset ℝ} {ys : List ℝ}
    (hdeg : ys.length + 2 ≤ s.card) :
    dd s (fun x => factors ys x) = 0 := by
  induction ys generalizing s with
  | nil =>
    have hcard : 2 ≤ s.card := by simpa using hdeg
    change dd s (fun _ => 1) = 0
    rw [dd_one (Finset.card_pos.mp (by omega)), ite_eq_right (by omega)]
  | cons y ys ih =>
    simp only [List.length_cons] at hdeg
    obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have ha' := Finset.card_erase_of_mem ha
    calc
      _ = dd (s.erase a) (fun x => factors ys x) +
          (↑a - ↑y) * dd s (fun x => factors ys x) := by
        rw [← dd_cancel ha]
        unfold dd
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _
        simp only [factors]
        ring
      _ = 0 := by rw [ih (by omega), ih (by omega)]; ring

/-- Exact interpolation at any nonreal point, with repetitions among the extras. -/
theorem cauchy_product {s : Finset ℝ} {ys : List ℝ}
    (hdeg : ys.length < s.card) {z : ℂ} (hz : ∀ x : ℝ, z ≠ ↑x) :
    dd s (fun x => factors ys x / (z - x)) = factors ys z / poleProd s z := by
  induction ys with
  | nil =>
    change dd s (fun x => 1 / (z - x)) = 1 / poleProd s z
    exact dd_reciprocal (Finset.card_pos.mp (by simpa using hdeg)) hz
  | cons y ys ih =>
    simp only [List.length_cons] at hdeg
    calc
      _ = (z - y) * dd s (fun x => factors ys x / (z - x)) -
          dd s (fun x => factors ys x) := by
        unfold dd
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _
        simp only [factors]
        have hne := sub_ne_zero.mpr (hz x)
        rw [← mul_div_assoc, ← sub_div]
        congr 1
        field_simp
        ring
      _ = _ := by
        rw [ih (by omega), product_sum_zero (by omega)]
        simp only [factors]
        ring

end Coxian.Cut
