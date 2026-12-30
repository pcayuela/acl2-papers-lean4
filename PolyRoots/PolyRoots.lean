/-
  PolyRoots.lean
  ==============
  Lean 4 (Mathlib) version of the ACL2 book `poly-roots-coeffs.lisp` by
  Pablo O. Cayuela: coefficients of a monic polynomial from its roots.

  Reading this file coming from ACL2
  ----------------------------------
  * Each theorem keeps the name of the original `defthm`, with `_` for `-`.
  * In ACL2 the hypotheses `true-listp`, `number-listp` and `natp` restrict the
    statements to well-formed objects. Here the type `List R` does that job, so
    those hypotheses disappear: an ill-formed object cannot even be written.
  * ACL2 works over its own numbers. Here `R` is any commutative ring, so each
    theorem holds at once for ℤ, ℚ, ℝ, ℂ, the integers modulo n, and so on.
  * An out-of-range `nth` returns `nil` in ACL2; here `coef` returns 0, which is
    the mathematically right value.

  Contents
  --------
  Part 0  Polynomials as coefficient lists
  Part 1  The table of successive multiplication               (Theorem 1)
  Part 2  The Cardano-Vieta relation                           (Theorem 2)
  Part 3  Forward and reverse readings; permutations           (Theorem 3)
  Part 4  Bridge to Mathlib's polynomials                      (new)
  Part 5  Numeric checks
  Part 6  Axioms used
-/
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace PolyRoots

variable {R : Type*} [CommRing R]

/-! ## Part 0. Polynomials as coefficient lists

The list `[c0, c1, ..., cd]` stands for `c0 + c1*x + ... + cd*x^d`. -/

/-- Evaluation by Horner's rule (`poly-eval`). -/
def polyEval : List R → R → R
  | [],      _ => 0
  | c :: cs, x => c + x * polyEval cs x

/-- Termwise sum; the shorter list is padded with zeros (`poly-add`). -/
def polyAdd : List R → List R → List R
  | [],     q      => q
  | a :: p, []     => a :: p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Multiplies every coefficient by `c` (`poly-scale`). -/
def polyScale : List R → R → List R
  | [],     _ => []
  | a :: p, c => (c * a) :: polyScale p c

/-- Multiplication by `x`: prepends a 0 (`poly-shift`). -/
def polyShift (p : List R) : List R := 0 :: p

/-- Multiplication by the linear factor `(x - a)` (`mult-by-root`). -/
def multByRoot (p : List R) (a : R) : List R :=
  polyAdd (polyShift p) (polyScale p (-a))

/-- Coefficient of `x^k` (ACL2's `nth`, but equal to 0 out of range). -/
def coef (p : List R) (k : ℕ) : R := p.getD k 0

@[simp] theorem coef_nil (k : ℕ) : coef ([] : List R) k = 0 := by
  simp [coef]

@[simp] theorem coef_cons_zero (a : R) (p : List R) : coef (a :: p) 0 = a := by
  simp [coef]

@[simp] theorem coef_cons_succ (a : R) (p : List R) (k : ℕ) :
    coef (a :: p) (k + 1) = coef p k := by
  simp [coef]

theorem coef_out_of_range (p : List R) (k : ℕ) (h : p.length ≤ k) :
    coef p k = 0 := by
  simp [coef, List.getElem?_eq_none h]

/-- Two lists are equal if they have the same length and the same coefficients.
    This replaces the normalization of sums needed in ACL2. -/
theorem ext_coef : ∀ {p q : List R}, p.length = q.length →
    (∀ k, coef p k = coef q k) → p = q
  | [],     [],     _,  _ => rfl
  | [],     _ :: _, hl, _ => by simp at hl
  | _ :: _, [],     hl, _ => by simp at hl
  | a :: p, b :: q, hl, h => by
      have h0 : a = b := by simpa using h 0
      have ht : p = q :=
        ext_coef (by simpa using hl) (fun k => by simpa using h (k + 1))
      rw [h0, ht]

theorem len_poly_add (p q : List R) :
    (polyAdd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q => simp [polyAdd, ih]

theorem len_poly_scale (p : List R) (c : R) :
    (polyScale p c).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [polyScale, ih]

/-- `nth-poly-add`, without type or range hypotheses. -/
theorem nth_poly_add (p q : List R) (k : ℕ) :
    coef (polyAdd p q) k = coef p k + coef q k := by
  induction p generalizing q k with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q =>
      cases k with
      | zero => simp [polyAdd]
      | succ k => simp [polyAdd, ih]

theorem nth_poly_scale (p : List R) (c : R) (k : ℕ) :
    coef (polyScale p c) k = c * coef p k := by
  induction p generalizing k with
  | nil => simp [polyScale]
  | cons a p ih =>
    cases k with
    | zero => simp [polyScale]
    | succ k => simp [polyScale, ih]

theorem poly_add_commutative (p q : List R) : polyAdd p q = polyAdd q p :=
  ext_coef (by simp [len_poly_add, max_comm])
    (fun k => by simp [nth_poly_add, add_comm])

theorem poly_add_associative (p q r : List R) :
    polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) :=
  ext_coef (by simp [len_poly_add, max_assoc])
    (fun k => by simp [nth_poly_add, add_assoc])

theorem poly_eval_poly_add (p q : List R) (x : R) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q => simp only [polyAdd, polyEval, ih]; ring

theorem poly_eval_poly_scale (p : List R) (c x : R) :
    polyEval (polyScale p c) x = c * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a p ih => simp only [polyScale, polyEval, ih]; ring

/-- One step of the table: `(x - a) * P` evaluates to `(x - a)` times the value of `P`. -/
theorem poly_eval_mult_by_root (p : List R) (a x : R) :
    polyEval (multByRoot p a) x = (x - a) * polyEval p x := by
  simp only [multByRoot, polyShift, poly_eval_poly_add, poly_eval_poly_scale, polyEval]
  ring

theorem len_mult_by_root (p : List R) (a : R) :
    (multByRoot p a).length = p.length + 1 := by
  simp [multByRoot, polyShift, len_poly_add, len_poly_scale]

/-- Constant term after one step of the table. -/
theorem nth_mult_by_root_zero (p : List R) (a : R) :
    coef (multByRoot p a) 0 = -a * coef p 0 := by
  simp [multByRoot, polyShift, nth_poly_add, nth_poly_scale]

/-- The recurrence of the paper: `b_k(new) = b_(k-1) - a * b_k`. -/
theorem nth_mult_by_root_succ (p : List R) (a : R) (k : ℕ) :
    coef (multByRoot p a) (k + 1) = coef p k - a * coef p (k + 1) := by
  simp only [multByRoot, polyShift, nth_poly_add, nth_poly_scale, coef_cons_succ]
  ring

/-- `mult-by-root` is linear in the coefficient list. -/
theorem mult_by_root_poly_scale (p : List R) (c a : R) :
    multByRoot (polyScale p c) a = polyScale (multByRoot p a) c := by
  refine ext_coef (by simp [len_mult_by_root, len_poly_scale]) (fun k => ?_)
  cases k with
  | zero => simp only [nth_mult_by_root_zero, nth_poly_scale]; ring
  | succ k => simp only [nth_mult_by_root_succ, nth_poly_scale]; ring

/-- The order in which two roots are multiplied in does not matter. In ACL2 this
    was the most laborious step; here coefficients are compared and `ring` closes. -/
theorem mult_by_root_commutes (p : List R) (a b : R) :
    multByRoot (multByRoot p a) b = multByRoot (multByRoot p b) a := by
  refine ext_coef (by simp [len_mult_by_root]) (fun k => ?_)
  match k with
  | 0     => simp only [nth_mult_by_root_zero]; ring
  | 1     => simp only [nth_mult_by_root_succ, nth_mult_by_root_zero]; ring
  | k + 2 => simp only [nth_mult_by_root_succ]; ring

/-! ## Part 1. The table of successive multiplication (Theorem 1) -/

/-- Coefficients of `(x - a1)(x - a2)...(x - an)`, one factor at a time
    (`poly-from-roots`). -/
def polyFromRoots : List R → List R
  | []         => [1]
  | a :: roots => multByRoot (polyFromRoots roots) a

/-- Reference specification: the product of the factors, evaluated directly
    (`prod-factors`). -/
def prodFactors : List R → R → R
  | [],         _ => 1
  | a :: roots, x => (x - a) * prodFactors roots x

/-- **Theorem 1.** The list built by the table, evaluated at any `x`, gives the
    product of the linear factors. -/
theorem poly_from_roots_correct (roots : List R) (x : R) :
    polyEval (polyFromRoots roots) x = prodFactors roots x := by
  induction roots with
  | nil => simp [polyFromRoots, polyEval, prodFactors]
  | cons a roots ih =>
    simp only [polyFromRoots, prodFactors, poly_eval_mult_by_root, ih]

/-- With `n` roots there are exactly `n + 1` coefficients. -/
theorem len_poly_from_roots (roots : List R) :
    (polyFromRoots roots).length = roots.length + 1 := by
  induction roots with
  | nil => rfl
  | cons a roots ih => simp [polyFromRoots, len_mult_by_root, ih]

/-- The polynomial is monic: the coefficient of `x^n` is 1. -/
theorem car_last_poly_from_roots_is_one (roots : List R) :
    coef (polyFromRoots roots) roots.length = 1 := by
  induction roots with
  | nil => simp [polyFromRoots]
  | cons a roots ih =>
    have h : coef (polyFromRoots roots) (roots.length + 1) = 0 :=
      coef_out_of_range _ _ (by simp [len_poly_from_roots])
    simp only [polyFromRoots, List.length_cons, nth_mult_by_root_succ, ih, h]
    ring

/-! ## Part 2. The Cardano-Vieta relation (Theorem 2) -/

/-- Elementary symmetric function `e_k`: "include the first root, or don't"
    (`elem-sym`). -/
def elemSym : ℕ → List R → R
  | 0,     _      => 1
  | _ + 1, []     => 0
  | k + 1, a :: l => a * elemSym k l + elemSym (k + 1) l

/-- `e_k` of a list with fewer than `k` elements is 0. -/
theorem elem_sym_zero_above_length (l : List R) (k : ℕ) (h : l.length < k) :
    elemSym k l = 0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at h
    | succ k => rfl
  | cons a l ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      simp [elemSym, ih k (by omega), ih (k + 1) (by omega)]

/-- **Theorem 2 (Cardano-Vieta, coefficient by coefficient).**
    `b_k = (-1)^(n-k) * e_(n-k)(a1, ..., an)`, for `0 ≤ k ≤ n`. -/
theorem cardano_vieta (roots : List R) (k : ℕ) (hk : k ≤ roots.length) :
    coef (polyFromRoots roots) k =
      (-1) ^ (roots.length - k) * elemSym (roots.length - k) roots := by
  induction roots generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst this
    simp [polyFromRoots, elemSym]
  | cons a roots ih =>
    simp only [List.length_cons] at hk ⊢
    cases k with
    | zero =>
      -- Constant term: only the product of all the roots survives.
      have h0 := ih 0 (Nat.zero_le _)
      have hz : elemSym (roots.length + 1) roots = 0 :=
        elem_sym_zero_above_length _ _ (Nat.lt_succ_self _)
      simp only [Nat.sub_zero] at h0 ⊢
      simp only [polyFromRoots, nth_mult_by_root_zero, h0, elemSym, hz]
      ring
    | succ j =>
      have hj : j ≤ roots.length := by omega
      rw [Nat.add_sub_add_right]
      simp only [polyFromRoots, nth_mult_by_root_succ]
      rcases Nat.lt_or_ge j roots.length with hlt | hge
      · -- General case: the induction hypothesis is used at `j` and at `j + 1`.
        obtain ⟨m, hm⟩ : ∃ m, roots.length - j = m + 1 :=
          ⟨roots.length - j - 1, by omega⟩
        have h1 := ih j hj
        have h2 := ih (j + 1) (by omega)
        have hm' : roots.length - (j + 1) = m := by omega
        rw [hm] at h1
        rw [hm'] at h2
        rw [h1, h2, hm]
        simp only [elemSym]
        ring
      · -- Leading coefficient.
        have hjn : j = roots.length := by omega
        subst hjn
        have h : coef (polyFromRoots roots) (roots.length + 1) = 0 :=
          coef_out_of_range _ _ (by simp [len_poly_from_roots])
        rw [car_last_poly_from_roots_is_one, h]
        simp [elemSym]

/-- Negates every root (`negate-list`). -/
def negateList : List R → List R
  | []     => []
  | a :: l => -a :: negateList l

/-- Alternates the signs: `[c0, c1, c2, ...]` becomes `[c0, -c1, c2, ...]`
    (`alternate-sign`). -/
def alternateSign : List R → List R
  | []     => []
  | a :: p => a :: polyScale (alternateSign p) (-1)

theorem len_alternate_sign (p : List R) :
    (alternateSign p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [alternateSign, len_poly_scale, ih]

theorem nth_alternate_sign (p : List R) (k : ℕ) :
    coef (alternateSign p) k = (-1) ^ k * coef p k := by
  induction p generalizing k with
  | nil => simp [alternateSign]
  | cons a p ih =>
    cases k with
    | zero => simp [alternateSign]
    | succ k =>
      simp only [alternateSign, coef_cons_succ, nth_poly_scale, ih]
      ring

theorem len_negate_list (l : List R) : (negateList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [negateList, ih]

/-- Coefficients of `(x + a1)...(x + an)` (`elem-sym-list`). -/
def elemSymList : List R → List R
  | []         => [1]
  | a :: roots => multByRoot (elemSymList roots) (-a)

theorem elem_sym_list_is_poly_from_negated_roots (roots : List R) :
    elemSymList roots = polyFromRoots (negateList roots) := by
  induction roots with
  | nil => rfl
  | cons a roots ih => simp only [elemSymList, negateList, polyFromRoots, ih]

/-- **Theorem 2 (list form).** This is the book's `cardano-vieta-list-form`. -/
theorem cardano_vieta_list_form (roots : List R) :
    polyFromRoots (negateList roots) =
      polyScale (alternateSign (polyFromRoots roots)) ((-1) ^ roots.length) := by
  refine ext_coef ?_ (fun k => ?_)
  · simp [len_poly_from_roots, len_poly_scale, len_alternate_sign, len_negate_list]
  · rw [nth_poly_scale, nth_alternate_sign]
    induction roots generalizing k with
    | nil =>
      cases k with
      | zero => simp [negateList, polyFromRoots]
      | succ k => simp [negateList, polyFromRoots]
    | cons a roots ih =>
      cases k with
      | zero =>
        simp only [negateList, polyFromRoots, nth_mult_by_root_zero, ih,
          List.length_cons]
        ring
      | succ k =>
        simp only [negateList, polyFromRoots, nth_mult_by_root_succ, ih,
          List.length_cons]
        ring

/-! ## Part 3. The two readings of the table (Theorem 3) -/

/-- Appending a root at the end amounts to multiplying by it last. -/
theorem poly_from_roots_append_singleton (xs : List R) (a : R) :
    polyFromRoots (xs ++ [a]) = multByRoot (polyFromRoots xs) a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, polyFromRoots, ih]
    exact mult_by_root_commutes _ _ _

/-- **Theorem 3.** The forward and the reverse readings give the same coefficients. -/
theorem poly_from_roots_reverse_invariant (roots : List R) :
    polyFromRoots roots.reverse = polyFromRoots roots := by
  induction roots with
  | nil => rfl
  | cons a roots ih =>
    simp only [List.reverse_cons, poly_from_roots_append_singleton, ih, polyFromRoots]

/-- Corollary, coefficient by coefficient. -/
theorem reverse_order_construction_agrees_per_coefficient (roots : List R) (k : ℕ) :
    coef (polyFromRoots roots.reverse) k = coef (polyFromRoots roots) k := by
  rw [poly_from_roots_reverse_invariant]

/-- Stronger (book `poly-roots-permutations`): this holds for any permutation. -/
theorem poly_from_roots_permutation_invariant {xs ys : List R} (h : xs.Perm ys) :
    polyFromRoots xs = polyFromRoots ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [polyFromRoots, ih]
  | swap a b l => exact mult_by_root_commutes _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Part 4. Bridge to Mathlib (not in ACL2)

The definitions above are self-contained. This part proves that they agree with
Mathlib's, so `polyFromRoots` and `elemSym` really are "the polynomial with those
roots" and "the elementary symmetric functions". -/

open Polynomial in
/-- The Mathlib polynomial represented by a coefficient list. -/
noncomputable def toPoly : List R → R[X]
  | []     => 0
  | a :: p => C a + X * toPoly p

theorem coeff_toPoly (p : List R) (k : ℕ) : (toPoly p).coeff k = coef p k := by
  induction p generalizing k with
  | nil => simp [toPoly]
  | cons a p ih =>
    cases k with
    | zero => simp [toPoly]
    | succ k => simp [toPoly, ih]

theorem eval_toPoly (p : List R) (x : R) : (toPoly p).eval x = polyEval p x := by
  induction p with
  | nil => simp [toPoly, polyEval]
  | cons a p ih => simp [toPoly, polyEval, ih]

theorem toPoly_mult_by_root (p : List R) (a : R) :
    toPoly (multByRoot p a) = (Polynomial.X - Polynomial.C a) * toPoly p := by
  ext k
  rw [coeff_toPoly, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp [nth_mult_by_root_zero, coeff_toPoly]
  | succ k => simp [nth_mult_by_root_succ, coeff_toPoly]

/-- The table builds exactly Mathlib's polynomial `∏ (X - a_i)`. This is stronger
    than Theorem 1: it identifies the polynomials, not only their values (over a
    finite ring, two different polynomials may take the same values everywhere). -/
theorem toPoly_poly_from_roots (roots : List R) :
    toPoly (polyFromRoots roots) =
      (roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
  induction roots with
  | nil => simp [polyFromRoots, toPoly]
  | cons a roots ih => simp [polyFromRoots, toPoly_mult_by_root, ih]

/-- `elemSym` agrees with Mathlib's elementary symmetric function. -/
theorem elemSym_eq_esymm (k : ℕ) (l : List R) :
    elemSym k l = (l : Multiset R).esymm k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [elemSym, Multiset.esymm]
    | succ k => simp [elemSym, Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a l ih =>
    cases k with
    | zero => simp [elemSym, Multiset.esymm]
    | succ k =>
      rw [elemSym, ih, ih, ← Multiset.cons_coe]
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
        Multiset.sum_add, Multiset.map_map, Function.comp_def, Multiset.prod_cons,
        Multiset.sum_map_mul_left]
      exact add_comm _ _

/-- `e_k` does not depend on the order of the roots. In ACL2 this carried the
    hypothesis `k ≤ n`; here it holds for every `k`. -/
theorem elem_sym_permutation_invariant {xs ys : List R} (h : xs.Perm ys) (k : ℕ) :
    elemSym k xs = elemSym k ys := by
  rw [elemSym_eq_esymm, elemSym_eq_esymm, Multiset.coe_eq_coe.2 h]

/-- Over an integral domain (ℤ, ℚ, ℝ, ℂ), the zeros of the polynomial are exactly
    the given roots: none is missing and none is added. -/
theorem poly_from_roots_zeros [IsDomain R] (roots : List R) (x : R) :
    polyEval (polyFromRoots roots) x = 0 ↔ x ∈ roots := by
  rw [poly_from_roots_correct]
  induction roots with
  | nil => simp [prodFactors]
  | cons a roots ih => simp [prodFactors, ih, sub_eq_zero]

/-! ## Part 5. Numeric checks -/

/-- Example of the paper: roots 3, -5, -11, -1 and
    `P(x) = x^4 + 14x^3 + 20x^2 - 158x - 165`. -/
example : polyFromRoots ([3, -5, -11, -1] : List ℤ) = [-165, -158, 20, 14, 1] := by
  decide

example : polyFromRoots ([3, -5, -11, -1] : List ℤ).reverse = [-165, -158, 20, 14, 1] := by
  decide

-- It can also be computed live, as in the ACL2 REPL:
#eval polyFromRoots ([3, -5, -11, -1] : List ℤ)

/-- Roots `r` and `-r` with `r² = 2` (for instance `√2` in ℝ): `x² - 2`. -/
theorem poly_from_roots_plus_minus_sqrt_2 (r : R) (h : r * r = 2) :
    polyFromRoots [r, -r] = [-2, 0, 1] := by
  simp [polyFromRoots, multByRoot, polyShift, polyScale, polyAdd, h]

/-- Conjugate pair `s ± j·w`, with `j² = -1`: `x² - 2s·x + (s² + w²)`. -/
theorem poly_from_roots_conjugate_pair (s w j : R) (hj : j * j = -1) :
    polyFromRoots [s + j * w, s - j * w] = [s * s + w * w, -2 * s, 1] := by
  simp only [polyFromRoots, multByRoot, polyShift, polyScale, polyAdd,
    List.cons.injEq, and_true]
  exact ⟨by linear_combination (-(w * w)) * hj, by ring⟩

/-! ## Part 6. Axioms used

Only `propext`, `Classical.choice` and `Quot.sound` should appear. An unproved step
would show up as `sorryAx`. -/

#print axioms poly_from_roots_correct
#print axioms len_poly_from_roots
#print axioms car_last_poly_from_roots_is_one
#print axioms cardano_vieta
#print axioms cardano_vieta_list_form
#print axioms poly_from_roots_reverse_invariant
#print axioms poly_from_roots_permutation_invariant
#print axioms elem_sym_permutation_invariant
#print axioms toPoly_poly_from_roots
#print axioms elemSym_eq_esymm
#print axioms poly_from_roots_zeros
#print axioms poly_from_roots_plus_minus_sqrt_2
#print axioms poly_from_roots_conjugate_pair

end PolyRoots
