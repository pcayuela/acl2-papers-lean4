/-
  PolyRootsGeneral.lean
  =====================
  Two results that the ACL2 books of `acl2-rump-poly-roots` list under "What is NOT
  proved here", by Pablo O. Cayuela. Continues `PolyRootsMore.lean`.

  Contents
  --------
  Part 14  Traces of an arbitrary matrix
  Part 15  Fundamental theorem of symmetric polynomials
  Part 16  Axioms used
-/
import PolyRootsMore
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

namespace PolyRoots

open Polynomial

/-! ## Part 14. Traces of an arbitrary matrix -/

section Closed
variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- An `n × n` matrix has `n` eigenvalues, counted with multiplicity. -/
theorem card_eigen (A : Matrix (Fin n) (Fin n) K) : A.charpoly.roots.card = n := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- `det(tI - A) = ∏ (t - λ)`. -/
theorem det_scalar_sub (A : Matrix (Fin n) (Fin n) K) (t : K) :
    (Matrix.scalar (Fin n) t - A).det = (A.charpoly.roots.map (fun r => t - r)).prod := by
  rw [← Matrix.eval_charpoly]
  conv_lhs => rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic]
  rw [eval_multiset_prod, Multiset.map_map]
  simp

/-- `det(A - tI) = ∏ (λ - t)`. -/
theorem det_sub_scalar (A : Matrix (Fin n) (Fin n) K) (t : K) :
    (A - Matrix.scalar (Fin n) t).det = (A.charpoly.roots.map (fun r => r - t)).prod := by
  have h : A - Matrix.scalar (Fin n) t = -(Matrix.scalar (Fin n) t - A) := by abel
  have h2 : (A.charpoly.roots.map (fun r => r - t))
      = (A.charpoly.roots.map (fun r => t - r)).map Neg.neg := by
    rw [Multiset.map_map]; simp
  rw [h, Matrix.det_neg, det_scalar_sub, h2, Multiset.prod_map_neg, Multiset.card_map, card_eigen,
    Fintype.card_fin]

/-- For every polynomial `p`, `det p(A) = ∏ p(λ)`. -/
theorem det_aeval (A : Matrix (Fin n) (Fin n) K) (p : K[X]) :
    (aeval A p).det = (A.charpoly.roots.map (fun r => p.eval r)).prod := by
  have key : ∀ s : Multiset K, (aeval A (s.map (X - C ·)).prod).det
      = (A.charpoly.roots.map (fun r => ((s.map (X - C ·)).prod).eval r)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : aeval A (X - C a) = A - Matrix.scalar (Fin n) a := by
        simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, ih, eval_mul,
        Multiset.prod_map_mul, ha, det_sub_scalar]
      simp
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  conv_rhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  simp only [map_mul, Matrix.det_mul, key, eval_mul, Multiset.prod_map_mul, eval_C, aeval_C]
  congr 1
  simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, card_eigen]

/-- The eigenvalues of `A^k` are the `k`-th powers of those of `A`, with multiplicity. -/
theorem charpoly_pow (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (A ^ k).charpoly = ((A.charpoly.roots.map (· ^ k)).map (X - C ·)).prod := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly]
  have h := det_aeval A (C t - X ^ k)
  have h1 : aeval A (C t - X ^ k) = Matrix.scalar (Fin n) t - A ^ k := by
    simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
  rw [h1] at h
  rw [h, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp

/-- `tr(A^k)` is the sum of the `k`-th powers of the eigenvalues, for any matrix. -/
theorem trace_pow (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_pow, roots_multiset_prod_X_sub_C]

/-- The coefficients from the traces, over an algebraically closed field. -/
theorem coeff_from_traces_closed [CharZero K] (A : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (hk : k ≤ n) :
    A.charpoly.coeff k
      = (-1) ^ (n - k) * eOfPowerSums (fun i => (A ^ i).trace) (n - k) := by
  obtain ⟨l, hl⟩ := Quot.exists_rep A.charpoly.roots
  have hl' : (l : Multiset K) = A.charpoly.roots := hl
  have hlen : l.length = n := by rw [← card_eigen A, ← hl']; rfl
  have hp : A.charpoly = toPoly (polyFromRoots l) := by
    rw [toPoly_poly_from_roots]
    conv_lhs => rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic, ← hl']
    simp
  have ht : (fun i => (A ^ i).trace) = fun i => powerSum i l := by
    funext i; rw [trace_pow, ← hl']; simp [powerSum]
  have h := coefficient_from_power_sums l k (by omega)
  rw [hlen] at h
  rw [ht, ← h, hp, coeff_toPoly]

end Closed

/-- The Newton-Girard recursion commutes with field homomorphisms. -/
theorem eOfPowerSums_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (p : ℕ → K) (k : ℕ) :
    f (eOfPowerSums p k) = eOfPowerSums (fun i => f (p i)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [eOfPowerSums]
    | succ k =>
      rw [eOfPowerSums, eOfPowerSums]
      simp only [map_div₀, map_sum, map_mul, map_pow, map_neg, map_one, map_add, map_natCast]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih _ (by omega)]

/-- **Characteristic polynomial from traces, for any matrix**: each coefficient of
    `det(sI - A)` is computed only from the traces of the powers of `A`. It holds over
    any field of characteristic zero, such as `ℚ`, `ℝ` or `ℂ`. The proof passes to the
    algebraic closure, where the eigenvalues exist, and comes back. -/
theorem char_poly_from_traces_general {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : k ≤ n) :
    A.charpoly.coeff k
      = (-1) ^ (n - k) * eOfPowerSums (fun i => (A ^ i).trace) (n - k) := by
  let f := algebraMap K (AlgebraicClosure K)
  have : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap f.injective
  apply f.injective
  have h := coeff_from_traces_closed (A.map f) k hk
  rw [Matrix.charpoly_map, coeff_map] at h
  rw [h, map_mul, eOfPowerSums_map]
  simp only [map_pow, map_neg, map_one]
  congr 2
  funext i
  rw [← Matrix.map_pow]
  simp [Matrix.trace, map_sum]

/-! ## Part 15. Fundamental theorem of symmetric polynomials -/

/-- Every symmetric polynomial in `n` variables is, in a unique way, a polynomial in
    `e_1, ..., e_n`. The proof is Mathlib's (`MvPolynomial.esymmAlgEquiv`); here it is
    only stated in the form used by the ACL2 book. -/
theorem fundamental_theorem_symmetric {R : Type*} [CommRing R] (n : ℕ)
    (p : MvPolynomial (Fin n) R) (hp : p.IsSymmetric) :
    ∃! q : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i + 1)) q = p := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  refine ⟨e.symm ⟨p, hp⟩, ?_, ?_⟩
  · have h : (e (e.symm ⟨p, hp⟩) : MvPolynomial (Fin n) R) = p := by rw [e.apply_symm_apply]
    rwa [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at h
  · intro q hq
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    simpa [e, MvPolynomial.esymmAlgHom_apply] using hq

/-! ## Part 16. Axioms used

Only `propext`, `Classical.choice` and `Quot.sound` should appear. -/

#print axioms trace_pow
#print axioms char_poly_from_traces_general
#print axioms fundamental_theorem_symmetric

end PolyRoots
