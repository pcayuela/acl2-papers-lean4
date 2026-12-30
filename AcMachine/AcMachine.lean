/-
  AcMachine.lean
  ==============
  Lean 4 (Mathlib) version of the ACL2 and ACL2(r) books of
  `ACL2-ACmotormodel-check` by Pablo O. Cayuela: vectorial model of the symmetric
  three-phase AC machine.

  Reading this file coming from ACL2
  ----------------------------------
  * The pairs `(re . im)` become Mathlib's complex numbers `ℂ`.
  * `cosine` and `sine`, introduced by `encapsulate`, are `Real.cos`, `Real.sin`.
  * `s3` with the hypothesis `s3² = 3` is simply `√3`, so no hypothesis is left
    that could be impossible to satisfy.
  * The cross product follows the convention of the paper, `A × B = Im(A·B*)`,
    that is `bc - ad`, the opposite of the one in physics textbooks.

  Contents (equation numbers of the appendix `appendix-full-derivation.pdf`)
  --------------------------------------------------------------------------
  Part 0  Dot and cross products, eqs. (6)-(9)                    (book 00)
  Part 1  Euler, eqs. (10)-(12)                                   (book 01)
  Part 2  Cube roots of unity, eqs. (19) and (34e)                (book 02)
  Part 3  Current space vector and angle ζ, eqs. (16)-(28)        (book 03 and new)
  Part 4  Collapse lemma, eqs. (34a)-(34h)                        (books 04 and 06)
  Part 5  Air-gap integral and inductances, eqs. (29)-(32)        (book 10 and new)
  Part 6  Flux vector, eq. (35), and voltages, eq. (44)           (new)
  Part 7  Torque and the sign of ε, eqs. (40)-(46)                (book 05 and new)
  Part 8  Axioms used
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real intervalIntegral ComplexConjugate

namespace AcMachine

/-! ## Part 0. Dot and cross products -/

/-- Dot product of two complex numbers seen as vectors (`dotp`). -/
noncomputable def dotp (A B : ℂ) : ℝ := (A * conj B).re

/-- Cross product, with the convention of the paper (`crossp`). -/
noncomputable def crossp (A B : ℂ) : ℝ := (A * conj B).im

/-- In coordinates: `A • B = ac + bd`. This is the definition of the book. -/
theorem dotp_coord (A B : ℂ) : dotp A B = A.re * B.re + A.im * B.im := by
  simp [dotp]

/-- In coordinates: `A × B = bc - ad`. This is the definition of the book. -/
theorem crossp_coord (A B : ℂ) : crossp A B = A.im * B.re - A.re * B.im := by
  simp [crossp]; ring

/-- **Eqs. (6)-(7):** `AB* + A*B = 2 (A • B)`. -/
theorem eq6_dot_product (A B : ℂ) :
    A * conj B + conj A * B = ((2 * dotp A B : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [dotp_coord] <;> ring

/-- **Eqs. (8)-(9):** `AB* - A*B = j 2 (A × B)`. -/
theorem eq8_9_cross_product (A B : ℂ) :
    A * conj B - conj A * B = Complex.I * ((2 * crossp A B : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [crossp_coord]
  ring

/-- `Im(AB*) = A × B` (`eq9-im-ab-star-is-crossp`). -/
theorem eq9_im_ab_star_is_crossp (A B : ℂ) : (A * conj B).im = crossp A B := rfl

theorem dotp_smul (r : ℝ) (A B : ℂ) : dotp (r * A) B = r * dotp A B := by
  simp [dotp_coord]; ring

/-! ## Part 1. Euler's identities -/

/-- `e^{jθ}` (`eiz`), now with the actual complex exponential. -/
noncomputable def eiz (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

@[simp] theorem eiz_re (t : ℝ) : (eiz t).re = cos t := by
  simp [eiz, Complex.exp_ofReal_mul_I_re]

@[simp] theorem eiz_im (t : ℝ) : (eiz t).im = sin t := by
  simp [eiz, Complex.exp_ofReal_mul_I_im]

theorem eiz_zero : eiz 0 = 1 := by simp [eiz]

theorem eiz_add (s t : ℝ) : eiz (s + t) = eiz s * eiz t := by
  simp [eiz, add_mul, Complex.exp_add]

theorem conj_eiz (t : ℝ) : conj (eiz t) = eiz (-t) := by
  apply Complex.ext <;> simp

/-- **Eq. (10):** `cos δ = (e^{jδ} + e^{-jδ})/2`. -/
theorem eq10_euler_cosine (d : ℝ) : ((cos d : ℝ) : ℂ) = (eiz d + eiz (-d)) / 2 := by
  apply Complex.ext <;> simp [Complex.cos_ofReal_re]

/-- **Eq. (12):** `cos(δ - γ) = e^{jδ} • e^{jγ}`. -/
theorem eq12_cosine_difference_is_dotp (d g : ℝ) :
    dotp (eiz d) (eiz g) = cos (d - g) := by
  rw [dotp_coord, cos_sub]; simp

/-! ## Part 2. Cube roots of unity -/

/-- **Eq. (1):** spacing between coils, `γ = 2π/3`. -/
noncomputable def gam : ℝ := 2 * π / 3

theorem cos_gam : cos gam = -1 / 2 := by
  rw [gam, show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring

theorem sin_gam : sin gam = √3 / 2 := by
  rw [gam, show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

theorem cos_2gam : cos (2 * gam) = -1 / 2 := by
  rw [cos_two_mul, cos_gam]; norm_num

theorem sin_2gam : sin (2 * gam) = -(√3 / 2) := by
  rw [sin_two_mul, cos_gam, sin_gam]; ring

theorem sqrt3_sq : √3 * √3 = 3 := mul_self_sqrt (by norm_num)

/-- **Eq. (19).** Cartesian form of the two complex roots. -/
theorem eq19_e1 : eiz gam = ⟨-1 / 2, √3 / 2⟩ := by
  apply Complex.ext <;> simp [cos_gam, sin_gam]

theorem eq19_e2 : eiz (2 * gam) = ⟨-1 / 2, -(√3 / 2)⟩ := by
  apply Complex.ext <;> simp only [eiz_re, eiz_im, cos_2gam, sin_2gam]

/-- `1 + e^{jγ} + e^{j2γ} = 0` (`eq-roots-of-unity-sum-zero`). -/
theorem eq_roots_of_unity_sum_zero : 1 + eiz gam + eiz (2 * gam) = 0 := by
  rw [eq19_e1, eq19_e2]
  apply Complex.ext <;> simp
  norm_num

/-- **Eq. (34e):** with the doubled angle the sum is also zero. -/
theorem eq_roots_of_unity_double_angle_sum_zero :
    1 + eiz (2 * gam) + eiz (4 * gam) = 0 := by
  have h : eiz (4 * gam) = eiz gam := by
    rw [show 4 * gam = gam + 2 * π by rw [gam]; ring]
    apply Complex.ext <;> simp
  rw [h, add_right_comm]
  exact eq_roots_of_unity_sum_zero

/-! ## Part 3. Current space vector -/

/-- **Eq. (16):** `i⃗ = Σ_n i_n e^{jnγ}`, for the three phases `n = 0, 1, 2`. -/
noncomputable def vec (i : Fin 3 → ℝ) : ℂ := ∑ n : Fin 3, (i n : ℂ) * eiz ((n : ℕ) * gam)

theorem vec_three (i : Fin 3 → ℝ) :
    vec i = i 0 + i 1 * eiz gam + i 2 * eiz (2 * gam) := by
  simp [vec, Fin.sum_univ_three, eiz_zero]

/-- **Eq. (20).** -/
theorem vec_re (i : Fin 3 → ℝ) : (vec i).re = i 0 - i 1 / 2 - i 2 / 2 := by
  rw [vec_three, eq19_e1, eq19_e2]; simp; ring

/-- **Eq. (21)** (`eq16-28-imz-ik`). -/
theorem eq16_28_im_ik (i : Fin 3 → ℝ) : (vec i).im = √3 / 2 * (i 1 - i 2) := by
  rw [vec_three, eq19_e1, eq19_e2]; simp; ring

/-- **Eq. (13):** balanced currents. -/
def Balanced (i : Fin 3 → ℝ) : Prop := i 0 + i 1 + i 2 = 0

/-- **Eq. (23)** (`eq16-28-re-ik-balanced`). -/
theorem eq16_28_re_ik_balanced (i : Fin 3 → ℝ) (h : Balanced i) :
    (vec i).re = 3 / 2 * i 0 := by
  rw [vec_re]; unfold Balanced at h; linarith

/-- Squared magnitude (`eq-ik-magnitude-squared`). -/
theorem eq_ik_magnitude_squared (i : Fin 3 → ℝ) (h : Balanced i) :
    Complex.normSq (vec i) = 9 / 4 * (i 0 ^ 2 + 1 / 3 * (i 1 - i 2) ^ 2) := by
  rw [Complex.normSq_apply, eq16_28_re_ik_balanced i h, eq16_28_im_ik]
  linear_combination ((i 1 - i 2) ^ 2 / 4) * sqrt3_sq

/-- **Eq. (27).** Magnitude of the space vector, square root included. -/
theorem eq27_magnitude (i : Fin 3 → ℝ) (h : Balanced i) :
    ‖vec i‖ = 3 / 2 * √(i 0 ^ 2 + 1 / 3 * (i 1 - i 2) ^ 2) := by
  rw [← sqrt_sq (norm_nonneg (vec i)), ← Complex.normSq_eq_norm_sq,
    eq_ik_magnitude_squared i h, sqrt_mul (by norm_num),
    show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- **Eq. (26).** The angle `ζ`: `Complex.arg` is `atan2(Im, Re)`. It was not
    mechanized in ACL2. -/
noncomputable def zeta (i : Fin 3 → ℝ) : ℝ := Complex.arg (vec i)

/-- **Eq. (17):** `i⃗ = |i⃗| e^{jζ}`. -/
theorem eq17_polar_form (i : Fin 3 → ℝ) : vec i = ‖vec i‖ * eiz (zeta i) :=
  (Complex.norm_mul_exp_arg_mul_I (vec i)).symm

/-- **Eq. (25).** Components of the polar form. -/
theorem eq25_components (i : Fin 3 → ℝ) (h : Balanced i) :
    ‖vec i‖ * cos (zeta i) = 3 / 2 * i 0 ∧
    ‖vec i‖ * sin (zeta i) = √3 / 2 * (i 1 - i 2) := by
  have hr := congrArg Complex.re (eq17_polar_form i)
  have hi := congrArg Complex.im (eq17_polar_form i)
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, eiz_re, eiz_im] at hr hi
  exact ⟨by rw [← hr, eq16_28_re_ik_balanced i h], by rw [← hi, eq16_28_im_ik]⟩

/-- `i⃗ • e^{jθ} = Σ_m i_m cos(mγ - θ)`. Gathers steps (28d)-(28g) and (30a). -/
theorem dotp_vec_eiz (i : Fin 3 → ℝ) (t : ℝ) :
    dotp (vec i) (eiz t) = ∑ m : Fin 3, i m * cos ((m : ℕ) * gam - t) := by
  simp only [vec, Fin.sum_univ_three, dotp_coord, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, eiz_re, eiz_im, cos_sub]
  ring

/-- **Eq. (28d).** Magnetomotive force of the winding, sinusoidally distributed. -/
noncomputable def mmf (N : ℝ) (i : Fin 3 → ℝ) (d : ℝ) : ℝ :=
  N * ∑ n : Fin 3, i n * cos (d - (n : ℕ) * gam)

/-- **Eq. (28g):** `Θ = N (i⃗ • e^{jδ})`. -/
theorem eq28g_mmf_vector_form (N : ℝ) (i : Fin 3 → ℝ) (d : ℝ) :
    mmf N i d = N * dotp (vec i) (eiz d) := by
  rw [mmf, dotp_vec_eiz]
  simp only [Fin.sum_univ_three, cos_sub]
  ring

/-- **Eq. (28h):** `Θ = N |i⃗| cos(ζ - δ)`, the traveling wave. -/
theorem eq28h_traveling_wave (N : ℝ) (i : Fin 3 → ℝ) (d : ℝ) :
    mmf N i d = N * ‖vec i‖ * cos (zeta i - d) := by
  have h : dotp (vec i) (eiz d) = ‖vec i‖ * dotp (eiz (zeta i)) (eiz d) := by
    rw [← dotp_smul, ← eq17_polar_form]
  rw [eq28g_mmf_vector_form, h, eq12_cosine_difference_is_dotp, mul_assoc]

/-- **Eq. (28).** The crest of the wave is at `δ = ζ`: there it equals `N |i⃗|`, and
    at no other angle is it larger. A vanishing derivative is not enough to prove
    this, since it also vanishes at `δ = ζ + π`, which is the minimum. -/
theorem eq28_crest_at_zeta (N : ℝ) (hN : 0 ≤ N) (i : Fin 3 → ℝ) :
    mmf N i (zeta i) = N * ‖vec i‖ ∧ ∀ d, mmf N i d ≤ mmf N i (zeta i) := by
  have h : mmf N i (zeta i) = N * ‖vec i‖ := by rw [eq28h_traveling_wave]; simp
  refine ⟨h, fun d => ?_⟩
  rw [h, eq28h_traveling_wave]
  exact mul_le_of_le_one_right (by positivity) (cos_le_one _)

/-! ## Part 4. Collapse lemma -/

/-- **General collapse lemma.** For `q` phases, with `w^q = 1` and `w² ≠ 1`:
    `Σ_n (2/q)(A • w^n) w^n = A`. The three-phase case is `q = 3`; book 06 had it
    for `ω² + ω + 1 = 0`. -/
theorem collapse_q_phases (q : ℕ) (hq : q ≠ 0) (w : ℂ) (hw : w ^ q = 1) (hw2 : w ^ 2 ≠ 1)
    (A : ℂ) :
    ∑ n ∈ Finset.range q, ((2 / q * dotp A (w ^ n) : ℝ) : ℂ) * w ^ n = A := by
  have hnorm : ‖w‖ = 1 := by
    have h := congrArg norm hw
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hq).1 h
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  -- Step (34c): each term is `(A + A* w^{2n})/q`.
  have term : ∀ n, ((2 / q * dotp A (w ^ n) : ℝ) : ℂ) * w ^ n
      = A / q + conj A / q * (w ^ 2) ^ n := by
    intro n
    have h1 : conj (w ^ n) * w ^ n = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hnorm]
      simp
    have h2 := eq6_dot_product A (w ^ n)
    push_cast at h2 ⊢
    have h3 : (w ^ 2) ^ n = w ^ n * w ^ n := by rw [← pow_mul, two_mul, pow_add]
    rw [h3]
    field_simp
    linear_combination (-(w ^ n)) * h2 + A * h1
  -- Steps (34d)-(34e): the sum of `w^{2n}` vanishes.
  have hs : ∑ n ∈ Finset.range q, (w ^ 2) ^ n = 0 := by
    rw [geom_sum_eq hw2, ← pow_mul, mul_comm, pow_mul, hw]
    simp
  simp only [term]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  simp
  field_simp

/-- **Eq. (34a)** (`eq33-35-three-phase-collapse-lemma`): three-phase case with the
    concrete roots and no hypotheses. -/
theorem eq33_35_three_phase_collapse_lemma (A : ℂ) :
    ∑ n : Fin 3, ((2 / 3 * dotp A (eiz ((n : ℕ) * gam)) : ℝ) : ℂ) * eiz ((n : ℕ) * gam)
      = A := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, eiz_zero, eq19_e1, eq19_e2, dotp_coord]
  have h := sqrt3_sq
  apply Complex.ext
  · simp; ring
  · simp; linear_combination (A.im / 3) * h

/-- **Eq. (34g)** (`eq-mutual-phase-shift`): `B • e^{j(x-φ)} = (B e^{jφ}) • e^{jx}`. -/
theorem eq_mutual_phase_shift (B : ℂ) (x p : ℝ) :
    dotp B (eiz (x - p)) = dotp (B * eiz p) (eiz x) := by
  simp only [dotp_coord, eiz_re, eiz_im, Complex.mul_re, Complex.mul_im, cos_sub, sin_sub]
  ring

/-! ## Part 5. Inductances

ACL2(r) proves the integral (29e). Here the whole chain is followed, from the
magnetic induction in the air gap to the self and mutual inductances. -/

/-- **Eq. (29e)** (`inductance-integral-value`), for any two angles. -/
theorem inductance_integral_value (a b : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), cos (x - a) * cos (x - b) = π * cos (a - b) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x => cos (a - b) / 2 * x + sin (2 * x - (a + b)) / 4)
        (cos (x - a) * cos (x - b)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x - (a + b)) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const (a + b)
    have h2 : HasDerivAt (fun x => cos (a - b) / 2 * x + sin (2 * x - (a + b)) / 4)
        (cos (a - b) / 2 * 1 + cos (2 * x - (a + b)) * 2 / 4) x :=
      ((hasDerivAt_id x).const_mul (cos (a - b) / 2)).add (h1.sin.div_const 4)
    refine h2.congr_deriv ?_
    have e1 : a - b = (x - b) - (x - a) := by ring
    have e2 : 2 * x - (a + b) = (x - b) + (x - a) := by ring
    rw [e1, e2, cos_sub, cos_add]
    ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ =>
      cos (x - a) * cos (x - b)).intervalIntegrable _ _)]
  have hp : sin (2 * (2 * π) - (a + b)) = sin (2 * 0 - (a + b)) := by
    have : 2 * (2 * π) - (a + b) = (2 * 0 - (a + b)) + 2 * π + 2 * π := by ring
    rw [this, sin_add_two_pi, sin_add_two_pi]
  rw [hp]
  ring

theorem continuous_mmf (N : ℝ) (i : Fin 3 → ℝ) : Continuous (mmf N i) := by
  unfold mmf
  fun_prop

/-- Integral of an mmf wave, rotated by an angle `p`, against the coil at `t`. -/
theorem integral_mmf (N : ℝ) (i : Fin 3 → ℝ) (p t : ℝ) :
    ∫ d in (0 : ℝ)..(2 * π), mmf N i (d - p) * cos (d - t)
      = N * π * dotp (vec i) (eiz (t - p)) := by
  have h : ∀ d, mmf N i (d - p) * cos (d - t)
      = ∑ m : Fin 3, N * i m * (cos (d - (p + (m : ℕ) * gam)) * cos (d - t)) := by
    intro d
    simp only [mmf, Fin.sum_univ_three, sub_sub]
    ring
  simp only [h]
  rw [integral_finsetSum fun m _ => by
    apply Continuous.intervalIntegrable; fun_prop]
  simp only [integral_const_mul, inductance_integral_value, dotp_vec_eiz,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show p + (m : ℕ) * gam - t = (m : ℕ) * gam - (t - p) by ring]
  ring

/-- Machine data seen from member `k` (stator or rotor). -/
structure Machine where
  /-- Turns of member `k`. -/
  N : ℝ
  /-- Turns of the other member. -/
  N' : ℝ
  /-- Leakage `σ_k`. -/
  s : ℝ
  /-- Vacuum permeability. -/
  mu0 : ℝ
  /-- Air-gap thickness. -/
  h : ℝ
  /-- Radius. -/
  r : ℝ
  /-- Axial length. -/
  l : ℝ

/-- **Eq. (29).** Magnetic induction in the air gap; `p = (-1)^k ε`. -/
noncomputable def airGapField (m : Machine) (i i' : Fin 3 → ℝ) (p d : ℝ) : ℝ :=
  m.mu0 / (2 * m.h) * ((1 + m.s) * mmf m.N i d + mmf m.N' i' (d - p))

/-- **Eq. (29d).** Flux linked by the coil located at angle `t`. -/
noncomputable def fluxLinkage (m : Machine) (i i' : Fin 3 → ℝ) (p t : ℝ) : ℝ :=
  m.N / 2 * m.r * m.l * ∫ d in (0 : ℝ)..(2 * π), airGapField m i i' p d * cos (d - t)

/-- **Eq. (30).** Self inductance. -/
noncomputable def Lk (m : Machine) : ℝ :=
  3 * ((1 + m.s) * m.N ^ 2 * m.l * m.r * π * m.mu0 / (8 * m.h))

/-- **Eq. (31).** Mutual inductance. -/
noncomputable def Mm (m : Machine) : ℝ :=
  3 * (m.N * m.N' * m.l * m.r * π * m.mu0 / (8 * m.h))

/-- **Eq. (32), derived from the induction.** With the inductances (30) and (31):
    `ψ_n = (2/3){L i⃗ • e^{jnγ} + M i⃗' • e^{j(nγ-p)}}`.
    The currents need not be balanced. -/
theorem eq32_flux_linkage (m : Machine) (i i' : Fin 3 → ℝ) (p t : ℝ) :
    fluxLinkage m i i' p t
      = 2 / 3 * (Lk m * dotp (vec i) (eiz t) + Mm m * dotp (vec i') (eiz (t - p))) := by
  have hI : ∫ d in (0 : ℝ)..(2 * π), airGapField m i i' p d * cos (d - t)
      = m.mu0 / (2 * m.h) * ((1 + m.s) * (m.N * π * dotp (vec i) (eiz t))
          + m.N' * π * dotp (vec i') (eiz (t - p))) := by
    have e : ∀ d, airGapField m i i' p d * cos (d - t)
        = m.mu0 / (2 * m.h) * ((1 + m.s) * (mmf m.N i (d - 0) * cos (d - t))
            + mmf m.N' i' (d - p) * cos (d - t)) := by
      intro d; rw [airGapField, sub_zero]; ring
    have c1 := continuous_mmf m.N i
    have c2 := continuous_mmf m.N' i'
    simp only [e]
    rw [integral_const_mul, integral_add
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      integral_const_mul, integral_mmf, integral_mmf, sub_zero]
  rw [fluxLinkage, hI, Lk, Mm]
  ring

/-- **Eq. (29f):** with balanced currents, `i⃗ • e^{jnγ} = (3/2) i_n`, so the self
    term of (32) is simply `L i_n`. -/
theorem eq29f_balanced (i : Fin 3 → ℝ) (h : Balanced i) (n : Fin 3) :
    dotp (vec i) (eiz ((n : ℕ) * gam)) = 3 / 2 * i n := by
  unfold Balanced at h
  have hr := vec_re i
  have hi := eq16_28_im_ik i
  have h3 := sqrt3_sq
  rw [dotp_coord, hr, hi]
  fin_cases n
  · simp; linarith
  · simp only [Fin.mk_one, Nat.cast_one, one_mul, eq19_e1]
    linear_combination ((i 1 - i 2) / 4) * h3 - h / 2
  · simp only [Fin.reduceFinMk, Nat.cast_ofNat, eq19_e2]
    linear_combination (-(i 1 - i 2) / 4) * h3 - h / 2

/-- Relation with Leonhard's classical result:
    `L_k/M = (1 + σ_k) N_k/N_{k+1}`. -/
theorem inductance_ratio (m : Machine) (hN : m.N ≠ 0) (hN' : m.N' ≠ 0)
    (hh : m.h ≠ 0) (hr : m.r ≠ 0) (hl : m.l ≠ 0) (hmu : m.mu0 ≠ 0) :
    Lk m / Mm m = (1 + m.s) * m.N / m.N' := by
  have hpi := pi_ne_zero
  rw [Lk, Mm]
  field_simp

/-! ## Part 6. Flux vector and voltage equation -/

/-- **Eq. (35), derived from the magnetic induction:** `ψ⃗ = L i⃗ + M i⃗' e^{jp}`,
    with `p = (-1)^k ε`. It joins the air-gap integral, the mutual phase shift and
    the collapse lemma, which were separate results in ACL2. -/
theorem eq35_flux_vector (m : Machine) (i i' : Fin 3 → ℝ) (p : ℝ) :
    vec (fun n => fluxLinkage m i i' p ((n : ℕ) * gam))
      = Lk m * vec i + Mm m * (vec i' * eiz p) := by
  have h := eq33_35_three_phase_collapse_lemma (Lk m * vec i + Mm m * (vec i' * eiz p))
  rw [← h, vec]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2
  rw [eq32_flux_linkage, eq_mutual_phase_shift]
  simp only [dotp_coord, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

/-- **Eqs. (38), (39) and (44).** If each phase satisfies `u_n = R i_n + dψ_n/dt`,
    the space vectors satisfy `u⃗ = R i⃗ + dψ⃗/dt`. -/
theorem eq44_voltages (R t : ℝ) (i psi' u : Fin 3 → ℝ) (psi : ℝ → Fin 3 → ℝ)
    (hpsi : ∀ n, HasDerivAt (fun s => psi s n) (psi' n) t)
    (hu : ∀ n, u n = R * i n + psi' n) :
    HasDerivAt (fun s => vec (psi s)) (vec psi') t ∧
    vec u = R * vec i + vec psi' := by
  constructor
  · unfold vec
    exact HasDerivAt.fun_sum fun n _ => (hpsi n).ofReal_comp.mul_const _
  · simp only [vec, hu, Fin.sum_univ_three]
    push_cast
    ring

/-! ## Part 7. Torque -/

/-- `W = i_S (i_R e^{jε})*` (`torque-W`). -/
noncomputable def torqueW (iS iR : ℂ) (e : ℝ) : ℂ := iS * conj (iR * eiz e)

/-- **Eq. (41a):** `W = i_S i_R* e^{-jε}`. -/
theorem eq41a_W (iS iR : ℂ) (e : ℝ) : torqueW iS iR e = iS * conj iR * eiz (-e) := by
  rw [torqueW, map_mul, conj_eiz, mul_assoc]

/-- `W* = i_S* i_R e^{+jε}` (`eq-W-conjugate`). -/
theorem eq_W_conjugate (iS iR : ℂ) (e : ℝ) :
    conj (torqueW iS iR e) = conj iS * (iR * eiz e) := by
  simp [torqueW]

/-- **Eq. (41b):** `(W - W*)/(2j) = Im W`. -/
theorem eq_w_minus_wconj_is_2j_im (W : ℂ) :
    (W - conj W) / (2 * Complex.I) = (W.im : ℂ) := by
  rw [Complex.sub_conj]
  push_cast
  field_simp

/-- **Eqs. (40)-(43), the full chain.** From Leonhard's eq. (40), with its integral,
    the torque is `(2/3) M [i_S × i_R e^{+jε}]`. -/
theorem eq40_43_torque (M : ℝ) (iS iR : ℂ) (e : ℝ) :
    (M / (3 * π) : ℂ) * ∫ _b in (0 : ℝ)..(2 * π),
        (iS * conj iR * eiz (-e) - conj iS * iR * eiz e) / (2 * Complex.I)
      = ((2 / 3 * M * crossp iS (iR * eiz e) : ℝ) : ℂ) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [← eq41a_W, mul_assoc (conj iS), ← eq_W_conjugate, eq_w_minus_wconj_is_2j_im,
    integral_const]
  simp only [crossp, torqueW, sub_zero, Complex.real_smul]
  push_cast
  field_simp

/-- The argument of the cross product is `i_R` rotated by `+ε`
    (`torque-exponent-sign-is-plus`). -/
theorem torque_exponent_sign_is_plus (iS iR : ℂ) (e : ℝ) :
    (torqueW iS iR e).im = crossp iS (iR * eiz e) := rfl

/-- Effect of rotating the rotor current on the cross product. -/
theorem crossp_rotated (A B : ℂ) (e : ℝ) :
    crossp A (B * eiz e) = cos e * crossp A B - sin e * dotp A B := by
  simp only [crossp_coord, dotp_coord, Complex.mul_re, Complex.mul_im, eiz_re, eiz_im]
  ring

/-- **When the sign matters.** The two versions of the torque agree only if
    `sin ε = 0` or the currents are perpendicular. ACL2 had a counterexample; this
    describes every case. -/
theorem sign_irrelevant_iff (A B : ℂ) (e : ℝ) :
    crossp A (B * eiz e) = crossp A (B * eiz (-e)) ↔ sin e = 0 ∨ dotp A B = 0 := by
  rw [crossp_rotated, crossp_rotated, cos_neg, sin_neg, ← mul_eq_zero]
  constructor <;> intro h <;> linarith

/-- The counterexample of book 05: `i_S = 1 + j`, `i_R = 1`, `ε = γ`
    (`sign-matters-nonvacuous`). -/
theorem sign_matters_nonvacuous :
    crossp ⟨1, 1⟩ (1 * eiz gam) ≠ crossp ⟨1, 1⟩ (1 * eiz (-gam)) := by
  rw [Ne, sign_irrelevant_iff, sin_gam, dotp_coord]
  simp

/-- Mutual coenergy: stator currents times the flux they link from the rotor,
    according to eq. (32). -/
noncomputable def mutualCoenergy (M : ℝ) (iS iR : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  ∑ n : Fin 3, iS n * (2 / 3 * (M * dotp (vec iR) (eiz ((n : ℕ) * gam - e))))

/-- In vector form: `W'(ε) = (2/3) M (i_S • i_R e^{jε})`. -/
theorem coenergy_vector_form (M : ℝ) (iS iR : Fin 3 → ℝ) (e : ℝ) :
    mutualCoenergy M iS iR e = 2 / 3 * M * dotp (vec iS) (vec iR * eiz e) := by
  simp only [mutualCoenergy, eq_mutual_phase_shift]
  generalize vec iR * eiz e = B
  simp only [vec, Fin.sum_univ_three, dotp_coord, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- **Independent confirmation of the sign.** The torque is also the derivative of
    the coenergy with respect to the angle at constant currents. That route uses
    only eq. (32), not Leonhard's eq. (40), and gives the same result,
    `(2/3) M [i_S × i_R e^{+jε}]`, sign and coefficient included. -/
theorem torque_from_coenergy (M : ℝ) (iS iR : Fin 3 → ℝ) (e : ℝ) :
    HasDerivAt (mutualCoenergy M iS iR)
      (2 / 3 * M * crossp (vec iS) (vec iR * eiz e)) e := by
  have h : mutualCoenergy M iS iR = fun x => 2 / 3 * M *
      (cos x * dotp (vec iS) (vec iR) + sin x * crossp (vec iS) (vec iR)) := by
    funext x
    rw [coenergy_vector_form]
    simp only [crossp_coord, dotp_coord, Complex.mul_re, Complex.mul_im, eiz_re, eiz_im]
    ring
  rw [h]
  refine ((((hasDerivAt_cos e).mul_const _).add
    ((hasDerivAt_sin e).mul_const _)).const_mul _).congr_deriv ?_
  rw [crossp_rotated]
  ring

/-! ## Part 8. Axioms used

Only `propext`, `Classical.choice` and `Quot.sound` should appear. An unproved step
would show up as `sorryAx`. -/

#print axioms eq6_dot_product
#print axioms eq8_9_cross_product
#print axioms eq10_euler_cosine
#print axioms eq12_cosine_difference_is_dotp
#print axioms eq_roots_of_unity_sum_zero
#print axioms eq_roots_of_unity_double_angle_sum_zero
#print axioms eq16_28_re_ik_balanced
#print axioms eq16_28_im_ik
#print axioms eq_ik_magnitude_squared
#print axioms eq27_magnitude
#print axioms eq25_components
#print axioms eq28h_traveling_wave
#print axioms eq28_crest_at_zeta
#print axioms collapse_q_phases
#print axioms eq33_35_three_phase_collapse_lemma
#print axioms eq_mutual_phase_shift
#print axioms inductance_integral_value
#print axioms eq32_flux_linkage
#print axioms eq29f_balanced
#print axioms inductance_ratio
#print axioms eq35_flux_vector
#print axioms eq44_voltages
#print axioms eq40_43_torque
#print axioms torque_exponent_sign_is_plus
#print axioms sign_irrelevant_iff
#print axioms sign_matters_nonvacuous
#print axioms torque_from_coenergy

end AcMachine
