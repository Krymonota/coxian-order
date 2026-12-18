module

public import Coxian.PathBound
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The uniform bound on the nonnegative Laplace axis.

Starting with the transient matrix itself, produce the rates required by
the greedy construction. Repeated eigenvalues count with multiplicity.
No eigenbasis is required.
-/

@[expose] public noncomputable section

namespace Coxian.Greedy
open Polynomial
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def factors (xs : List ℝ) : ℝ[X] :=
  (xs.map (fun x => X - C x)).prod

/-- Applying the rate -x is the same as applying the polynomial X - x. -/
private lemma one_factor (T : Matrix ι ι ℝ) (x : ℝ) (q : ι → ℝ) :
    step T (-x) q = (T - x • (1 : Matrix ι ι ℝ)) *ᵥ q := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  change action T q i + -x * q i = action T q i - x * q i
  rw [neg_mul, sub_eq_add_neg]

private lemma apply_factors (T : Matrix ι ι ℝ) (xs : List ℝ) (q : ι → ℝ) :
    finalState T q (xs.map Neg.neg) = (aeval T (factors xs)) *ᵥ q := by
  induction xs generalizing q with
  | nil => simp [finalState, factors]
  | cons x xs ih =>
    have h : factors (x :: xs) = factors xs * (X - C x) := by
      simp only [factors, List.map_cons, List.prod_cons, mul_comm]
    change finalState T (step T (-x) q) (xs.map Neg.neg) = _
    rw [ih, h, map_mul, ← Matrix.mulVec_mulVec,
        map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, one_factor]

/-- Sorting changes the order of the linear factors but preserves their product. -/
private lemma from_roots (T : Matrix ι ι ℝ) (hs : T.charpoly.Splits) :
    factors (T.charpoly.roots.sort (· ≤ ·)) = T.charpoly := by
  refine Eq.trans ?_ (hs.eq_prod_roots_of_monic T.charpoly_monic).symm
  have equ : ∀ l : List ℝ, factors l =
      ((↑l : Multiset ℝ).map (fun x => X - C x)).prod := by
    intro l
    simp [factors]
  rw [equ, Multiset.sort_eq]

private lemma negative_spectrum (T : Matrix ι ι ℝ)
    (hneg : ∀ x ∈ T.charpoly.roots, x < 0) {s : ℝ} (hs : 0 ≤ s) :
    IsUnit (s • (1 : Matrix ι ι ℝ) - T).det := by
  have he : Matrix.scalar ι s = s • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [← he, ← Matrix.eval_charpoly, isUnit_iff_ne_zero]
  intro hz
  exact (not_lt.mpr hs) (hneg s ((mem_roots T.charpoly_monic.ne_zero).mpr hz))

private lemma length_estimate (n : ℕ) :
    n + n * ((n - 1) / 2) = n * ((n + 1) / 2) := by
  by_cases hn : n = 0
  · simp [hn]
  calc
    _ = n * (1 + (n - 1) / 2) := by ring
    _ = _ := congrArg (fun m => n * m) (by omega)

/-- A shared list and one normalized row per coordinate start.
The equality is for the inverse of the actual matrix sI - T, including s = 0. -/
theorem uniform_resolvent_paths (T : Matrix ι ι ℝ) (hT : Metzler T)
    (hexit : Nonneg (-(T *ᵥ (fun _ => 1))))
    (hsplit : T.charpoly.Splits) (hneg : ∀ x ∈ T.charpoly.roots, x < 0) :
    ∃ (out : List ℝ) (P : ι → List ℝ),
      (∀ a ∈ out, 0 < a) ∧ out.Pairwise (· ≥ ·) ∧
      out.length ≤ Fintype.card ι * ((Fintype.card ι + 1) / 2) ∧
      (∀ i, (∀ k, k+1 < Fintype.card ι → ¬ExitWalk T (-(T *ᵥ (fun _ => 1))) k i) →
        out.length ≤ (Fintype.card ι + 1)^2/4) ∧
      (∀ i, (P i).length = out.length ∧ (∀ p ∈ P i, 0 ≤ p) ∧ (P i).sum = 1) ∧
      ∀ s : ℝ, 0 ≤ s →
        (s • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (fun _ => 1))) =
          fun i => serial s out (P i) := by
  let q := -(T *ᵥ (fun _ => 1))
  let xs := T.charpoly.roots.sort (· ≤ ·)
  let rs := xs.map Neg.neg
  have hp : ∀ a ∈ rs, 0 < a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact neg_pos.mpr (hneg x (by simpa [xs] using hx))
  have hs : rs.Pairwise (· ≥ ·) := by
    apply List.pairwise_map.mpr
    exact (Multiset.pairwise_sort T.charpoly.roots (· ≤ ·)).imp
      (fun {_ _} h => neg_le_neg h)
  have hl : rs.length = Fintype.card ι := by
    unfold rs xs
    rw [List.length_map, Multiset.length_sort,
      ← hsplit.natDegree_eq_card_roots, T.charpoly_natDegree_eq_dim]
  have hz : finalState T q rs = 0 := by
    unfold rs xs
    rw [apply_factors, from_roots T hsplit, Matrix.aeval_self_charpoly, Matrix.zero_mulVec]
  have hi : Function.Injective (action T) := by
    have hu : IsUnit (-T) := by
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      simpa only [zero_smul, zero_sub] using negative_spectrum T hneg (le_refl (0 : ℝ))
    change Function.Injective T.mulVec
    exact Matrix.mulVec_injective_iff_isUnit.mpr (by simpa only [neg_neg] using hu.neg)
  obtain ⟨out, P, _, ho, ho', _, _, _, hb, hbpath, hw, hr⟩ :=
    common_serial_paths (q := q) hT hexit (fun _ => rfl) hi hp hs hz
  rw [hl, length_estimate] at hb
  refine ⟨out, P, ho, ho', hb, hbpath hl, hw, ?_⟩
  intro s h
  apply (hr s h _).mp
  have hv := congrArg (fun A : Matrix ι ι ℝ => A *ᵥ q)
    (Matrix.mul_nonsing_inv _ (negative_spectrum T hneg h))
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec] at hv
  exact fun i => congrFun hv i

/-- The uniform estimate without retaining the path information. -/
theorem uniform_resolvent (T : Matrix ι ι ℝ) (hT : Metzler T)
    (hexit : Nonneg (-(T *ᵥ (fun _ => 1))))
    (hsplit : T.charpoly.Splits) (hneg : ∀ x ∈ T.charpoly.roots, x < 0) :
    ∃ (out : List ℝ) (P : ι → List ℝ),
      (∀ a ∈ out, 0 < a) ∧ out.Pairwise (· ≥ ·) ∧
      out.length ≤ Fintype.card ι * ((Fintype.card ι + 1) / 2) ∧
      (∀ i, (P i).length = out.length ∧ (∀ p ∈ P i, 0 ≤ p) ∧ (P i).sum = 1) ∧
      ∀ s : ℝ, 0 ≤ s →
        (s • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (fun _ => 1))) =
          fun i => serial s out (P i) := by
  obtain ⟨out, P, ho, hs, hb, _, hw, hr⟩ := uniform_resolvent_paths T hT hexit hsplit hneg
  exact ⟨out, P, ho, hs, hb, hw, hr⟩

end Coxian.Greedy
