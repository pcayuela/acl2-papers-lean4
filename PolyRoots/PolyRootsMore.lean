/-
  PolyRootsMore.lean
  ==================
  Lean 4 (Mathlib) version of the remaining ACL2 books of `acl2-rump-poly-roots`
  by Pablo O. Cayuela (ACL2 2026 Workshop, rump session). It builds on
  `PolyRoots.lean`.

  Contents
  --------
  Part 7   Nested sums: the two closed formulas        (book `nested-sums`)
  Part 8   Terms of the two formulas as index chains   (book `nested-chains`)
  Part 9   Newton-Girard identities                    (book `newton-girard`)
  Part 10  Cofactor determinant and Leibniz's formula  (book `leibniz`)
  Part 11  Characteristic polynomial and traces        (book `traces`)
  Part 12  Numeric checks
  Part 13  Axioms used
-/
import PolyRoots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp

namespace PolyRoots

variable {R : Type*} [CommRing R]

/-! ## Part 7. Nested sums

Roots are numbered from 1, as in the paper: `root a i` is `a_i`. -/

/-- The root `a_i`, with `i` starting at 1 (`ai`). -/
def root (a : List R) (i : ℕ) : R := coef a (i - 1)

/-- Descending reading, eq. (6): `Σ_{i=k}^{m} a_i Σ_{j=k-1}^{i-1} a_j ...`, with `k`
    nested sums (`desc-sum`, whose first two arguments are always equal). -/
def descSum (a : List R) : ℕ → ℕ → R
  | 0,     _ => 1
  | k + 1, m => ∑ i ∈ Finset.Icc (k + 1) m, root a i * descSum a k (i - 1)

/-- Ascending reading, eq. (7): `Σ_{i=k}^{u} a_i Σ_{j=i+1}^{u+1} a_j ...`, with `c`
    nested sums (`asc-sum`). -/
def ascSum (a : List R) : ℕ → ℕ → ℕ → R
  | 0,     _, _ => 1
  | c + 1, k, u => ∑ i ∈ Finset.Icc k u, root a i * ascSum a c (i + 1) (u + 1)

/-- `e_(k+1)` when a root is appended at the end (`elem-sym-append-last`). -/
theorem elem_sym_append_last (l : List R) (x : R) (k : ℕ) :
    elemSym (k + 1) (l ++ [x]) = elemSym (k + 1) l + x * elemSym k l := by
  induction l generalizing k with
  | nil => cases k <;> simp [elemSym]
  | cons a l ih =>
    cases k with
    | zero => simp only [List.cons_append, elemSym, ih]; ring
    | succ k => simp only [List.cons_append, elemSym, ih]; ring

/-- Each nested descending sum is an elementary symmetric function of the first
    `m` roots (`desc-sum-is-elem-sym`). -/
theorem desc_sum_is_elem_sym (a : List R) (k m : ℕ) (hm : m ≤ a.length) :
    descSum a k m = elemSym k (a.take m) := by
  induction k generalizing m with
  | zero => simp [descSum, elemSym]
  | succ k ihk =>
    induction m with
    | zero => simp [descSum, elemSym]
    | succ m ihm =>
      have hlt : m < a.length := by omega
      have hr : root a (m + 1) = a[m] := by simp [root, coef, hlt]
      rw [List.take_succ_eq_append_getElem hlt, elem_sym_append_last, ← ihm (by omega),
        ← ihk m (by omega), ← hr]
      rcases Nat.lt_or_ge m k with h | h
      · -- Fewer than `k + 1` roots: both sides vanish.
        have h0 : descSum a k m = 0 := by
          rw [ihk m (by omega)]
          exact elem_sym_zero_above_length _ _ (by simp; omega)
        rw [h0, descSum, descSum, Finset.Icc_eq_empty (by omega),
          Finset.Icc_eq_empty (by omega)]
        simp
      · rw [descSum, Finset.sum_Icc_succ_top (by omega), ← descSum]
        simp

/-- Each nested ascending sum is an elementary symmetric function of the roots
    `a_(j+1), ..., a_(u+c-1)` (`asc-sum-is-elem-sym`). -/
theorem asc_sum_is_elem_sym (a : List R) (c j u : ℕ) (h : u + c ≤ a.length + 1) :
    ascSum a c (j + 1) u = elemSym c ((a.drop j).take (u + c - 1 - j)) := by
  induction c generalizing j u with
  | zero => simp [ascSum, elemSym]
  | succ c ihc =>
    induction hd : u - j generalizing j with
    | zero =>
      rw [ascSum, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        elem_sym_zero_above_length _ _ (by simp; omega)]
    | succ d ihd =>
      have hj : j < a.length := by omega
      have hr : root a (j + 1) = a[j] := by simp [root, coef, hj]
      have hs : ascSum a (c + 1) (j + 1) u
          = root a (j + 1) * ascSum a c (j + 2) (u + 1) + ascSum a (c + 1) (j + 2) u := by
        rw [ascSum, ascSum, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : j + 1 ≤ u),
          Finset.sum_insert (by simp)]
        rfl
      rw [hs, ihc (j + 1) (u + 1) (by omega), ihd (j + 1) (by omega),
        List.drop_eq_getElem_cons hj,
        show u + (c + 1) - 1 - j = (u + (c + 1) - 1 - (j + 1)) + 1 by omega,
        List.take_succ_cons, elemSym, hr,
        show u + 1 + c - 1 - (j + 1) = u + (c + 1) - 1 - (j + 1) by omega]

/-- **Eq. (6)** (`eq6-descending-reading`): closed formula, descending reading. -/
theorem eq6_descending_reading (a : List R) (p : ℕ) (hp : p ≤ a.length) :
    coef (polyFromRoots a) p
      = (-1) ^ (a.length - p) * descSum a (a.length - p) a.length := by
  rw [desc_sum_is_elem_sym a _ _ le_rfl, List.take_length, cardano_vieta a p hp]

/-- **Eq. (7)** (`eq7-ascending-reading`): closed formula, ascending reading. -/
theorem eq7_ascending_reading (a : List R) (p : ℕ) (hp : p ≤ a.length) :
    coef (polyFromRoots a) p
      = (-1) ^ (a.length - p) * ascSum a (a.length - p) 1 (p + 1) := by
  rw [asc_sum_is_elem_sym a _ 0 _ (by omega), List.drop_zero,
    show p + 1 + (a.length - p) - 1 - 0 = a.length by omega, List.take_length,
    cardano_vieta a p hp]

/-- **Eq. (8)** (`eq8-readings-agree`): the two closed formulas agree. -/
theorem eq8_readings_agree (a : List R) (p : ℕ) (hp : p ≤ a.length) :
    descSum a (a.length - p) a.length = ascSum a (a.length - p) 1 (p + 1) := by
  rw [desc_sum_is_elem_sym a _ _ le_rfl, asc_sum_is_elem_sym a _ 0 _ (by omega),
    show p + 1 + (a.length - p) - 1 - 0 = a.length by omega, List.drop_zero]

/-! ## Part 8. Index chains

Each formula, once expanded, is a sum of products of roots. A term is represented
by the list of its indices, in the order in which the formula produces it. -/

/-- Terms of the descending formula (`desc-ch`). -/
def descCh : ℕ → ℕ → List (List ℕ)
  | 0,     _ => [[]]
  | k + 1, m =>
      (List.range' (k + 1) (m - k)).flatMap fun i => (descCh k (i - 1)).map (i :: ·)

/-- Terms of the ascending formula (`asc-ch`). -/
def ascCh : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,     _, _ => [[]]
  | c + 1, k, u =>
      (List.range' k (u + 1 - k)).flatMap fun i => (ascCh c (i + 1) (u + 1)).map (i :: ·)

/-- Product of the roots named by a chain (`prod-chain`). -/
def prodChain (a : List R) (ch : List ℕ) : R := (ch.map (root a)).prod

/-- Sum of the products of a list of chains (`sum-prods`). -/
def sumProds (a : List R) (chs : List (List ℕ)) : R := (chs.map (prodChain a)).sum

/-- `mirror-chain`: replaces each index `i` by `N - i`. -/
def mirrorChain (N : ℕ) (ch : List ℕ) : List ℕ := ch.map (N - ·)

theorem descCh_empty (k m : ℕ) (h : m ≤ k) : descCh (k + 1) m = [] := by
  simp [descCh, Nat.sub_eq_zero_of_le h]

/-- One more root: the new chains are those that begin with `m + 1`. -/
theorem descCh_succ (k m : ℕ) (h : k ≤ m) :
    descCh (k + 1) (m + 1) = descCh (k + 1) m ++ (descCh k m).map ((m + 1) :: ·) := by
  rw [descCh, descCh, show m + 1 - k = (m - k) + 1 by omega, List.range'_concat,
    List.flatMap_append]
  simp [show k + 1 + (m - k) = m + 1 by omega]

theorem sum_prods_append (a : List R) (x y : List (List ℕ)) :
    sumProds a (x ++ y) = sumProds a x + sumProds a y := by
  simp [sumProds]

theorem sum_prods_cons_each (a : List R) (i : ℕ) (l : List (List ℕ)) :
    sumProds a (l.map (i :: ·)) = root a i * sumProds a l := by
  simp [sumProds, prodChain, Function.comp_def, List.sum_map_mul_left]
  rfl

/-- `desc-sum-is-sum-over-chains`. -/
theorem desc_sum_is_sum_over_chains (a : List R) (k m : ℕ) :
    descSum a k m = sumProds a (descCh k m) := by
  induction k generalizing m with
  | zero => simp [descSum, descCh, sumProds, prodChain]
  | succ k ihk =>
    induction m with
    | zero => simp [descSum, descCh_empty, sumProds]
    | succ m ihm =>
      rcases Nat.lt_or_ge m k with h | h
      · rw [descSum, Finset.Icc_eq_empty (by omega), descCh_empty k _ (by omega)]
        simp [sumProds]
      · rw [descCh_succ k m h, sum_prods_append, sum_prods_cons_each, ← ihm, ← ihk,
          descSum, Finset.sum_Icc_succ_top (by omega), ← descSum]
        simp

/-- The mirror image of the descending terms is the reversed list of ascending ones,
    for any upper limit `m < N`. -/
theorem mirror_desc_ch (N k m : ℕ) (hm : m < N) :
    (descCh k m).map (mirrorChain N) = (ascCh k (N - m) (N - k)).reverse := by
  induction k generalizing m with
  | zero => simp [descCh, ascCh, mirrorChain]
  | succ k ih =>
    have hr : (List.range' (N - m) (N - (k + 1) + 1 - (N - m))).reverse
        = (List.range' (k + 1) (m - k)).map (N - ·) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp at h1 h2 ⊢
        omega
    rw [descCh, ascCh, List.reverse_flatMap, hr, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun i hi => ?_
    have hi' : k + 1 ≤ i ∧ i < N := by
      rw [List.mem_range'_1] at hi; omega
    have e := ih (i - 1) (by omega)
    rw [show N - (i - 1) = N - i + 1 by omega] at e
    simp only [Function.comp_apply, List.map_map, ← List.map_reverse]
    rw [show N - (k + 1) + 1 = N - k by omega, ← e, List.map_map]
    rfl

/-- **The two readings are mirror images** (`readings-are-mirror-images`): replacing
    each index `i` by `n + 1 - i` turns the terms of eq. (6) into those of eq. (7),
    in reverse order. -/
theorem readings_are_mirror_images (n p : ℕ) (hp : p ≤ n) :
    (descCh (n - p) n).map (mirrorChain (n + 1)) = (ascCh (n - p) 1 (p + 1)).reverse := by
  have h := mirror_desc_ch (n + 1) (n - p) n (by omega)
  rwa [show n + 1 - n = 1 by omega, show n + 1 - (n - p) = p + 1 by omega] at h

/-- Number of descending terms. -/
theorem len_desc_ch (k m : ℕ) : (descCh k m).length = m.choose k := by
  induction k generalizing m with
  | zero => simp [descCh]
  | succ k ihk =>
    induction m with
    | zero => simp [descCh_empty]
    | succ m ihm =>
      rcases Nat.lt_or_ge m k with h | h
      · rw [descCh_empty k _ (by omega), Nat.choose_eq_zero_of_lt (by omega)]; rfl
      · rw [descCh_succ k m h, List.length_append, List.length_map, ihm, ihk,
          Nat.choose_succ_succ, add_comm]

/-- `number-of-terms-descending`: eq. (6) has `C(n, n-p)` terms. -/
theorem number_of_terms_descending (n p : ℕ) :
    (descCh (n - p) n).length = n.choose (n - p) := len_desc_ch _ _

/-- `number-of-terms-ascending`: eq. (7) has the same number of terms. -/
theorem number_of_terms_ascending (n p : ℕ) (hp : p ≤ n) :
    (ascCh (n - p) 1 (p + 1)).length = n.choose (n - p) := by
  rw [← List.length_reverse, ← readings_are_mirror_images n p hp, List.length_map,
    len_desc_ch]

/-- The descending terms are exactly the strictly decreasing chains of `k` indices
    between 1 and `m` (`desc-ch-members`). -/
theorem desc_ch_members (k m : ℕ) (ch : List ℕ) :
    ch ∈ descCh k m ↔
      ch.Pairwise (· > ·) ∧ (∀ i ∈ ch, 1 ≤ i ∧ i ≤ m) ∧ ch.length = k := by
  induction k generalizing m ch with
  | zero =>
    simp only [descCh, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.2.2
  | succ k ihk =>
    induction m with
    | zero =>
      simp only [descCh_empty k 0 (Nat.zero_le _), List.not_mem_nil, false_iff]
      rintro ⟨-, h2, h3⟩
      cases ch with
      | nil => simp at h3
      | cons x t => have := h2 x (by simp); omega
    | succ m ihm =>
      have key : ch ∈ descCh (k + 1) (m + 1) ↔
          ch ∈ descCh (k + 1) m ∨ ∃ t ∈ descCh k m, (m + 1) :: t = ch := by
        rcases Nat.lt_or_ge m k with h | h
        · rw [descCh_empty k _ (by omega), descCh_empty k _ (by omega)]
          have hz : descCh k m = [] := by
            apply List.eq_nil_of_length_eq_zero
            rw [len_desc_ch, Nat.choose_eq_zero_of_lt h]
          simp [hz]
        · rw [descCh_succ k m h, List.mem_append, List.mem_map]
      rw [key, ihm]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨h1, fun i hi => ⟨(h2 i hi).1, by have := (h2 i hi).2; omega⟩, h3⟩
        · obtain ⟨h1, h2, h3⟩ := (ihk m t).1 ht
          refine ⟨List.pairwise_cons.2 ⟨fun i hi => ?_, h1⟩, ?_, by simp [h3]⟩
          · have := (h2 i hi).2; show i < m + 1; omega
          · intro i hi
            rcases List.mem_cons.1 hi with rfl | hi
            · omega
            · have := h2 i hi; omega
      · rintro ⟨h1, h2, h3⟩
        cases ch with
        | nil => simp at h3
        | cons x t =>
          obtain ⟨hx, ht⟩ := List.pairwise_cons.1 h1
          have hxm := h2 x (by simp)
          by_cases hc : x = m + 1
          · right
            refine ⟨t, (ihk m t).2 ⟨ht, fun i hi => ?_, by simpa using h3⟩, by rw [hc]⟩
            have h5 : i < x := hx i hi
            have := h2 i (by simp [hi]); omega
          · left
            refine ⟨h1, fun i hi => ⟨(h2 i hi).1, ?_⟩, h3⟩
            rcases List.mem_cons.1 hi with rfl | hi
            · omega
            · have h5 : i < x := hx i hi
              omega

/-- No descending term is repeated (`no-duplicate-terms-descending`). -/
theorem no_duplicate_terms_descending (k m : ℕ) : (descCh k m).Nodup := by
  induction k generalizing m with
  | zero => simp [descCh]
  | succ k ihk =>
    induction m with
    | zero => simp [descCh_empty]
    | succ m ihm =>
      rcases Nat.lt_or_ge m k with h | h
      · rw [descCh_empty k _ (by omega)]; exact List.nodup_nil
      · rw [descCh_succ k m h]
        refine List.Nodup.append ihm ((ihk m).map fun x y hxy => by simpa using hxy) ?_
        intro ch h1 h2
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 h2
        have := ((desc_ch_members _ _ _).1 h1).2.1 (m + 1) (by simp)
        omega

/-- No ascending term is repeated (`no-duplicate-terms-ascending`). -/
theorem no_duplicate_terms_ascending (n p : ℕ) (hp : p ≤ n) :
    (ascCh (n - p) 1 (p + 1)).Nodup := by
  rw [← List.nodup_reverse, ← readings_are_mirror_images n p hp]
  refine (List.nodup_map_iff_inj_on (no_duplicate_terms_descending _ _)).2 ?_
  intro x hx y hy hxy
  have hx' := ((desc_ch_members _ _ _).1 hx).2.1
  have hy' := ((desc_ch_members _ _ _).1 hy).2.1
  have back : ∀ z : List ℕ, (∀ i ∈ z, 1 ≤ i ∧ i ≤ n) →
      mirrorChain (n + 1) (mirrorChain (n + 1) z) = z := by
    intro z hz
    rw [mirrorChain, mirrorChain, List.map_map]
    conv_rhs => rw [← List.map_id z]
    refine List.map_congr_left fun i hi => ?_
    have := hz i hi
    simp only [Function.comp_apply, id]; omega
  rw [← back x hx', ← back y hy', hxy]

/-- The ascending terms are exactly the strictly increasing chains of `n - p`
    indices between 1 and `n` (`ascending-terms-are-all-increasing-chains`). -/
theorem ascending_terms_are_all_increasing_chains (n p : ℕ) (hp : p ≤ n) (ch : List ℕ) :
    ch ∈ ascCh (n - p) 1 (p + 1) ↔
      ch.Pairwise (· < ·) ∧ (∀ i ∈ ch, 1 ≤ i ∧ i ≤ n) ∧ ch.length = n - p := by
  have inv : ∀ z : List ℕ, (∀ i ∈ z, 1 ≤ i ∧ i ≤ n) →
      mirrorChain (n + 1) (mirrorChain (n + 1) z) = z := by
    intro z hz
    rw [mirrorChain, mirrorChain, List.map_map]
    conv_rhs => rw [← List.map_id z]
    refine List.map_congr_left fun i hi => ?_
    have := hz i hi
    simp only [Function.comp_apply, id]; omega
  rw [← List.mem_reverse, ← readings_are_mirror_images n p hp, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (desc_ch_members _ _ _).1 ht
    refine ⟨?_, ?_, by simpa [mirrorChain] using h3⟩
    · rw [mirrorChain, List.pairwise_map]
      refine h1.imp_of_mem fun {x y} hx hy hxy => ?_
      have := h2 x hx
      have h5 : y < x := hxy
      omega
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      have := h2 x hx; omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mirrorChain (n + 1) ch, (desc_ch_members _ _ _).2 ⟨?_, ?_, ?_⟩, inv ch h2⟩
    · rw [mirrorChain, List.pairwise_map]
      refine h1.imp_of_mem fun {x y} hx hy hxy => ?_
      have := h2 y hy
      show n + 1 - y < n + 1 - x
      omega
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      have := h2 x hx; omega
    · simpa [mirrorChain] using h3

/-! ## Part 9. Newton-Girard identities -/

/-- Power sum `p_i = a_1^i + ... + a_n^i` (`power-sum`). -/
def powerSum (i : ℕ) (l : List R) : R := (l.map (· ^ i)).sum

/-- `Σ_{i=1}^{k} (-1)^(i-1) e_(k-i) p_i` (`ng-sum`, with both arguments equal),
    written with `j = i - 1`. -/
def ngSum (k : ℕ) (l : List R) : R :=
  ∑ j ∈ Finset.range k, (-1) ^ j * elemSym (k - 1 - j) l * powerSum (j + 1) l

/-- Telescoping sum used in the induction step. -/
theorem ng_telescope (a : R) (l : List R) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1) ^ j * elemSym (k - j) (a :: l) * a ^ (j + 1)
      = a * elemSym k l := by
  induction k with
  | zero => simp [elemSym]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have h : ∑ j ∈ Finset.range (k + 1),
        (-1) ^ (j + 1) * elemSym (k + 1 - (j + 1)) (a :: l) * a ^ (j + 1 + 1)
        = -a * ∑ j ∈ Finset.range (k + 1),
            (-1) ^ j * elemSym (k - j) (a :: l) * a ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right]; ring
    rw [h, ih, Nat.sub_zero, elemSym]
    ring

/-- `ngSum` for one more root (`ng-sum-cons-full`). -/
theorem ng_sum_cons (a : R) (l : List R) (k : ℕ) :
    ngSum (k + 1) (a :: l) = ngSum (k + 1) l + a * ngSum k l + a * elemSym k l := by
  have hp : ∀ j, powerSum (j + 1) (a :: l) = a ^ (j + 1) + powerSum (j + 1) l := by
    intro j; simp [powerSum]
  have h2 : ∑ j ∈ Finset.range (k + 1),
      (-1) ^ j * elemSym (k - j) (a :: l) * powerSum (j + 1) l
      = ngSum (k + 1) l + a * ngSum k l := by
    rw [ngSum, ngSum, Finset.sum_range_succ, Finset.sum_range_succ _ k, Finset.mul_sum]
    have h3 : ∀ j ∈ Finset.range k,
        (-1) ^ j * elemSym (k - j) (a :: l) * powerSum (j + 1) l
        = (-1) ^ j * elemSym (k + 1 - 1 - j) l * powerSum (j + 1) l
          + a * ((-1) ^ j * elemSym (k - 1 - j) l * powerSum (j + 1) l) := by
      intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
      rw [show k + 1 - 1 - j = m + 1 by omega, show k - 1 - j = m by omega, hm, elemSym]
      ring
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib]
    simp [elemSym]
    ring
  rw [← h2, ← ng_telescope a l k, ngSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp, Nat.add_sub_cancel]
  ring

/-- **Newton-Girard** (`newton-girard`): `k e_k = Σ_{i=1}^{k} (-1)^(i-1) e_(k-i) p_i`. -/
theorem newton_girard (k : ℕ) (l : List R) : ngSum k l = k * elemSym k l := by
  induction l generalizing k with
  | nil => cases k <;> simp [ngSum, powerSum, elemSym]
  | cons a l ih =>
    cases k with
    | zero => simp [ngSum]
    | succ k => rw [ng_sum_cons, ih, ih, elemSym]; push_cast; ring

/-- `newton-girard-1`: `e_1 = p_1`. -/
theorem newton_girard_1 (l : List R) : elemSym 1 l = powerSum 1 l := by
  have h := newton_girard 1 l
  simpa [ngSum, elemSym] using h.symm

/-- `newton-girard-2`: `2 e_2 = e_1 p_1 - p_2`. -/
theorem newton_girard_2 (l : List R) :
    2 * elemSym 2 l = elemSym 1 l * powerSum 1 l - powerSum 2 l := by
  have h := newton_girard 2 l
  simp only [ngSum, Finset.sum_range_succ, Finset.sum_range_zero] at h
  push_cast at h
  rw [← h]
  simp [elemSym]
  ring

section Field

variable {K : Type*} [Field K]

/-- The elementary symmetric functions computed only from the power sums `p`, by
    solving Newton-Girard (`e-up-to`). -/
def eOfPowerSums (p : ℕ → K) : ℕ → K
  | 0     => 1
  | k + 1 => (∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * eOfPowerSums p (k - j) * p (j + 1)) / (k + 1)
decreasing_by omega

/-- `e-up-to-is-elem-list`: the recursion does give the elementary symmetric
    functions. -/
theorem e_of_power_sums_is_elem_sym [CharZero K] (l : List K) (k : ℕ) :
    eOfPowerSums (fun i => powerSum i l) k = elemSym k l := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [eOfPowerSums, elemSym]
    | succ k =>
      have h : ∑ j : Fin (k + 1), (-1) ^ (j : ℕ)
            * eOfPowerSums (fun i => powerSum i l) (k - j) * powerSum (j + 1) l
          = ngSum (k + 1) l := by
        rw [ngSum, ← Fin.sum_univ_eq_sum_range
          (fun j => (-1) ^ j * elemSym (k + 1 - 1 - j) l * powerSum (j + 1) l) (k + 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih (k - j) (by omega), Nat.add_sub_cancel]
      have hk : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [eOfPowerSums, h, newton_girard]
      push_cast
      field_simp

/-- **Coefficients from power sums** (`coefficient-from-power-sums`). -/
theorem coefficient_from_power_sums [CharZero K] (l : List K) (k : ℕ)
    (hk : k ≤ l.length) :
    coef (polyFromRoots l) k
      = (-1) ^ (l.length - k)
        * eOfPowerSums (fun i => powerSum i l) (l.length - k) := by
  rw [e_of_power_sums_is_elem_sym, cardano_vieta l k hk]

end Field

/-! ## Part 10. Cofactor determinant and Leibniz's formula -/

/-- Determinant by cofactor expansion along column 0 (`ldet`). -/
def ldet : (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0,     _ => 1
  | n + 1, A => ∑ i : Fin (n + 1),
      (-1) ^ (i : ℕ) * A i 0 * ldet n (A.submatrix i.succAbove Fin.succ)

/-- The cofactor determinant is Mathlib's `Matrix.det`. -/
theorem ldet_eq_det (n : ℕ) (A : Matrix (Fin n) (Fin n) R) : ldet n A = A.det := by
  induction n with
  | zero => simp [ldet]
  | succ n ih => rw [ldet, Matrix.det_succ_column_zero]; simp only [ih]

/-- **Leibniz** (`ldet-is-leibniz`): the cofactor determinant is the sum over all
    permutations of the signed products of entries. In ACL2 this needed
    Russinoff's linear algebra books. -/
theorem ldet_is_leibniz (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    ldet n A = ∑ s : Equiv.Perm (Fin n), (Equiv.Perm.sign s : ℤ) * ∏ i, A (s i) i := by
  rw [ldet_eq_det, Matrix.det_apply']

/-! ## Part 11. Characteristic polynomial and traces -/

/-- Upper-triangular matrix (`c-upper-tri`). -/
def UpperTri {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j, j < i → A i j = 0

/-- Diagonal of a matrix, as a list (`diag-list`). -/
def diagList {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : List R := List.ofFn fun i => A i i

/-- `ldet-upper-tri`: the determinant is the product of the diagonal. -/
theorem ldet_upper_tri {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (h : UpperTri A) :
    ldet n A = (diagList A).prod := by
  rw [ldet_eq_det, Matrix.det_of_isUpperTriangular (fun i j hij => h i j hij), diagList,
    List.prod_ofFn]

theorem prodFactors_eq_prod (l : List R) (x : R) :
    prodFactors l x = (l.map (x - ·)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [prodFactors, ih]

/-- `char-poly-upper-tri`: `det(sI - A)` is the polynomial whose roots are the
    entries of the diagonal, evaluated at `s`. -/
theorem char_poly_upper_tri {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (h : UpperTri A)
    (s : R) :
    ldet n (s • (1 : Matrix (Fin n) (Fin n) R) - A)
      = polyEval (polyFromRoots (diagList A)) s := by
  have ht : UpperTri (s • (1 : Matrix (Fin n) (Fin n) R) - A) := by
    intro i j hij
    simp [Matrix.one_apply_ne (ne_of_gt hij), h i j hij]
  rw [ldet_upper_tri _ ht, poly_from_roots_correct, prodFactors_eq_prod, diagList, diagList,
    List.map_ofFn]
  congr 2
  funext i
  simp

/-- The product of upper-triangular matrices is upper triangular, and its diagonal
    is the product of the diagonals (`c-upper-tri-cmat*`, `dsum-diag`). -/
theorem upper_tri_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (hA : UpperTri A)
    (hB : UpperTri B) : UpperTri (A * B) ∧ ∀ i, (A * B) i i = A i i * B i i := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hk | hk
    · rw [hA i k hk, zero_mul]
    · rw [hB k j (lt_of_lt_of_le hij hk), mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hA i k hk, zero_mul]
      · rw [hB k i hk, mul_zero]
    · simp

/-- Powers of an upper-triangular matrix (`c-upper-tri-cmat-expt`, `diag-cmat-expt`). -/
theorem upper_tri_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (h : UpperTri A) (k : ℕ) :
    UpperTri (A ^ k) ∧ ∀ i, (A ^ k) i i = A i i ^ k := by
  induction k with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => by simp⟩
    rw [pow_zero, Matrix.one_apply_ne (ne_of_gt hij)]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := upper_tri_mul (A ^ k) A ih.1 h
    rw [pow_succ]
    exact ⟨h1, fun i => by rw [h2, ih.2, pow_succ]⟩

/-- `ctrace-cmat-expt`: the trace of `A^k` is the `k`-th power sum of the diagonal. -/
theorem trace_pow_upper_tri {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (h : UpperTri A)
    (k : ℕ) : (A ^ k).trace = powerSum k (diagList A) := by
  rw [powerSum, diagList, List.map_ofFn, List.sum_ofFn, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => (upper_tri_pow A h k).2 i

/-- **Characteristic polynomial from traces** (`char-poly-from-traces`): for an
    upper-triangular matrix, each coefficient of `det(sI - A)` is computed from the
    traces of the powers of `A` alone. -/
theorem char_poly_from_traces {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (h : UpperTri A) (s : K) (k : ℕ) (hk : k ≤ n) :
    ldet n (s • (1 : Matrix (Fin n) (Fin n) K) - A)
        = polyEval (polyFromRoots (diagList A)) s ∧
    coef (polyFromRoots (diagList A)) k
        = (-1) ^ (n - k) * eOfPowerSums (fun j => (A ^ j).trace) (n - k) := by
  have hl : (diagList A).length = n := by simp [diagList]
  refine ⟨char_poly_upper_tri A h s, ?_⟩
  have h1 := coefficient_from_power_sums (diagList A) k (by omega)
  rw [hl] at h1
  simp only [trace_pow_upper_tri A h]
  exact h1

/-! ## Part 12. Numeric checks -/

example : descCh 2 4 = [[2, 1], [3, 1], [3, 2], [4, 1], [4, 2], [4, 3]] := by decide

example : ascCh 2 1 3 = [[1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]] := by decide

example : (descCh 2 4).map (mirrorChain 5) = (ascCh 2 1 3).reverse := by decide

example : descSum ([3, -5, -11, -1] : List ℤ) 2 4 = 20 := by decide

example : ascSum ([3, -5, -11, -1] : List ℤ) 2 1 3 = 20 := by decide

example : descSum ([3, -5, -11, -1] : List ℤ) 4 4 = -165 := by decide

example : ([1, 2, 3].map fun i => powerSum i ([1, 2, 3] : List ℤ)) = [6, 14, 36] := by decide

/-! ## Part 13. Axioms used

Only `propext`, `Classical.choice` and `Quot.sound` should appear. -/

#print axioms eq6_descending_reading
#print axioms eq7_ascending_reading
#print axioms eq8_readings_agree
#print axioms desc_sum_is_sum_over_chains
#print axioms readings_are_mirror_images
#print axioms number_of_terms_descending
#print axioms number_of_terms_ascending
#print axioms desc_ch_members
#print axioms no_duplicate_terms_descending
#print axioms no_duplicate_terms_ascending
#print axioms ascending_terms_are_all_increasing_chains
#print axioms newton_girard
#print axioms newton_girard_1
#print axioms newton_girard_2
#print axioms coefficient_from_power_sums
#print axioms ldet_is_leibniz
#print axioms ldet_upper_tri
#print axioms char_poly_upper_tri
#print axioms trace_pow_upper_tri
#print axioms char_poly_from_traces

end PolyRoots
