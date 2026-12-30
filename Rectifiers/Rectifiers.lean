/-
  Rectifiers.lean
  ===============
  Lean 4 (Mathlib) version of the ACL2(r) books of `ACL2-rectifiers-check` by
  Pablo O. Cayuela: voltage equations of q-pulse rectifiers.

  Reading this file coming from ACL2(r)
  -------------------------------------
  * Each theorem keeps the name of the `defthm`, with `_` for `-` and `/`.
  * `α` and `T` are arbitrary real variables. In ACL2(r) they were encapsulated
    standard constants (`alpha0`, `t0`).
  * The integral is Mathlib's, so there is no need to instantiate `ftc-2`.
  * The values of `Sa` are given solved (`Sa (π/3) = 3√3/(2π)`); in ACL2(r) the
    denominators were cleared.

  Contents
  --------
  Part 0  The sampling function Sa and its exact values         (book 00)
  Part 1  Master equations from the pulse integral              (book 03)
  Part 2  Topologies and the inconsistencies found              (book 01)
  Part 3  Three-phase semi-converter for every α                (book 02 and new)
  Part 4  The twelve-pulse row                                  (new)
  Part 5  Axioms used

  Equation numbers are those of the books. In the workshop paper, (7)-(8) are
  (2)-(3) and (14)-(16) are (10)-(12). The books write `VCC` for `V_DC`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Real intervalIntegral

namespace Rectifiers

/-! ## Part 0. The sampling function -/

/-- `Sa(x) = sin(x)/x`, with `Sa(0) = 1` (`sa`). -/
noncomputable def Sa (x : ℝ) : ℝ := if x = 0 then 1 else sin x / x

/-- It is Mathlib's `sinc` function. -/
theorem Sa_eq_sinc (x : ℝ) : Sa x = sinc x := by simp [Sa, sinc]

theorem Sa_of_ne_zero {x : ℝ} (h : x ≠ 0) : Sa x = sin x / x := by simp [Sa, h]

theorem sine_2pi_3 : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

theorem cosine_2pi_3 : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring

theorem sa_pi_6 : Sa (π / 6) = 3 / π := by
  rw [Sa_of_ne_zero (by positivity), sin_pi_div_six]; field_simp; norm_num

theorem sa_pi_3 : Sa (π / 3) = 3 * √3 / (2 * π) := by
  rw [Sa_of_ne_zero (by positivity), sin_pi_div_three]; field_simp

theorem sa_2pi_3 : Sa (2 * π / 3) = 3 * √3 / (4 * π) := by
  rw [Sa_of_ne_zero (by positivity), sine_2pi_3]; field_simp; norm_num

theorem sa_pi_2 : Sa (π / 2) = 2 / π := by
  rw [Sa_of_ne_zero (by positivity), sin_pi_div_two]; field_simp

theorem sa_pi_val : Sa π = 0 := by
  rw [Sa_of_ne_zero pi_ne_zero, sin_pi, zero_div]

/-! ## Part 1. Master equations

The output voltage is a function `v` of the angle. Its mean and RMS values are
defined by the integral over one pulse of width `T`, on the conduction window
`[α - T/2, α + T/2]`, as in the paper. -/

/-- Mean value over one pulse. -/
noncomputable def VCC (v : ℝ → ℝ) (T a : ℝ) : ℝ :=
  1 / T * ∫ x in (a - T / 2)..(a + T / 2), v x

/-- RMS value over one pulse. -/
noncomputable def VRMS (v : ℝ → ℝ) (T a : ℝ) : ℝ :=
  √(1 / T * ∫ x in (a - T / 2)..(a + T / 2), v x ^ 2)

/-- Cosine segment of amplitude `Vm`. -/
noncomputable def pulse (Vm : ℝ) (x : ℝ) : ℝ := Vm * cos x

/-- Integral of a shifted cosine segment. -/
theorem integral_cosine (k d l u : ℝ) :
    ∫ x in l..u, k * cos (x + d) = k * (sin (u + d) - sin (l + d)) := by
  rw [integral_const_mul, integral_comp_add_right (fun x => cos x), integral_cos]

/-- Integral of the square of a shifted cosine segment. -/
theorem integral_cosine_sq (k d l u : ℝ) :
    ∫ x in l..u, (k * cos (x + d)) ^ 2
      = k ^ 2 * ((u - l) / 2 + (sin (2 * (u + d)) - sin (2 * (l + d))) / 4) := by
  simp only [mul_pow]
  rw [integral_const_mul, integral_comp_add_right (fun x => cos x ^ 2),
    integral_cos_sq, sin_two_mul, sin_two_mul]
  ring

/-- **Eq. (7)** (`vcc-master-theorem`): `VCC = Vm · Sa(T/2) · cos α`. -/
theorem vcc_master_theorem (Vm T a : ℝ) (hT : T ≠ 0) :
    VCC (pulse Vm) T a = Vm * Sa (T / 2) * cos a := by
  have hT2 : T / 2 ≠ 0 := div_ne_zero hT two_ne_zero
  have h := integral_cosine Vm 0 (a - T / 2) (a + T / 2)
  simp only [add_zero] at h
  rw [VCC, Sa_of_ne_zero hT2]
  simp only [pulse]
  rw [h, sin_add, sin_sub]
  field_simp
  ring

/-- **Eq. (8)** (`vrms-master-theorem`), square root included:
    `VRMS = (Vm/√2) · √(1 + Sa(T) · cos 2α)`. In ACL2(r) it is stated squared. -/
theorem vrms_master_theorem (Vm T a : ℝ) (hV : 0 ≤ Vm) (hT : T ≠ 0) :
    VRMS (pulse Vm) T a = Vm / √2 * √(1 + Sa T * cos (2 * a)) := by
  have h := integral_cosine_sq Vm 0 (a - T / 2) (a + T / 2)
  simp only [add_zero] at h
  have e : 1 / T * ∫ x in (a - T / 2)..(a + T / 2), pulse Vm x ^ 2
      = Vm ^ 2 / 2 * (1 + Sa T * cos (2 * a)) := by
    simp only [pulse]
    rw [h, Sa_of_ne_zero hT, show 2 * (a + T / 2) = 2 * a + T by ring,
      show 2 * (a - T / 2) = 2 * a - T by ring, sin_add, sin_sub]
    field_simp
    ring
  rw [VRMS, e, sqrt_mul (by positivity), sqrt_div (by positivity), sqrt_sq hV]

/-- The window used by book 03, `[-T/2, T/2]` with integrand `cos(θ + α)`, gives
    the same integral as the window of the paper. -/
theorem window_shift (f : ℝ → ℝ) (T a : ℝ) :
    ∫ x in (-(T / 2))..(T / 2), f (x + a) = ∫ x in (a - T / 2)..(a + T / 2), f x := by
  rw [integral_comp_add_right f]
  congr 1 <;> ring

/-- The mean value of a periodic pulse train is that of a single pulse, whatever
    the instant `t` at which the measurement starts. In ACL2(r) this was left as
    a hypothesis of the model. -/
theorem average_over_period (v : ℝ → ℝ) (T a t : ℝ) (hv : Function.Periodic v T) :
    1 / T * ∫ x in t..(t + T), v x = VCC v T a := by
  rw [VCC, hv.intervalIntegral_add_eq t (a - T / 2),
    show a - T / 2 + T = a + T / 2 by ring]

/-! ## Part 2. Topologies -/

/-- Difference of two phases of a three-phase system: this is why the
    line-to-line voltage has peak `√3·Vmax`. In ACL2(r) it was a given. -/
theorem line_voltage_ab (x : ℝ) :
    cos x - cos (x - 2 * π / 3) = √3 * cos (x + π / 6) := by
  rw [cos_sub, cos_add, cosine_2pi_3, sine_2pi_3, cos_pi_div_six, sin_pi_div_six]
  have h : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  linear_combination (-(cos x) / 2) * h

theorem line_voltage_ac (x : ℝ) :
    cos x - cos (x + 2 * π / 3) = √3 * cos (x - π / 6) := by
  rw [cos_sub, cos_add, cosine_2pi_3, sine_2pi_3, cos_pi_div_six, sin_pi_div_six]
  have h : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  linear_combination (-(cos x) / 2) * h

/-- Three-phase midpoint, mean value: `T = 2π/3`, `Vm = Vmax`. -/
theorem vcc_midpoint_3ph (Vmax a : ℝ) :
    VCC (pulse Vmax) (2 * π / 3) a = 3 * √3 / (2 * π) * Vmax * cos a := by
  rw [vcc_master_theorem _ _ _ (by positivity),
    show 2 * π / 3 / 2 = π / 3 by ring, sa_pi_3]
  ring

/-- Three-phase midpoint, RMS value. -/
theorem vrms_midpoint_3ph (Vmax a : ℝ) (hV : 0 ≤ Vmax) :
    VRMS (pulse Vmax) (2 * π / 3) a
      = Vmax / √2 * √(1 + 3 * √3 / (4 * π) * cos (2 * a)) := by
  rw [vrms_master_theorem _ _ _ hV (by positivity), sa_2pi_3]

/-- **Eq. (12)** (`eq12-VCC-bridge-3ph-coefficient`). Three-phase bridge, mean
    value: `T = π/3`, `Vm = √3·Vmax`. -/
theorem eq12_VCC_bridge_3ph (Vmax a : ℝ) :
    VCC (pulse (√3 * Vmax)) (π / 3) a = 3 * √3 / π * Vmax * cos a := by
  rw [vcc_master_theorem _ _ _ (by positivity),
    show π / 3 / 2 = π / 6 by ring, sa_pi_6]
  ring

/-- **Eq. (13).** Three-phase bridge, RMS value, with the correct coefficient. -/
theorem eq13_VRMS_bridge_3ph (Vmax a : ℝ) (hV : 0 ≤ Vmax) :
    VRMS (pulse (√3 * Vmax)) (π / 3) a
      = √3 * Vmax / √2 * √(1 + 3 * √3 / (2 * π) * cos (2 * a)) := by
  rw [vrms_master_theorem _ _ _ (by positivity) (by positivity), sa_pi_3]

/-- The RMS coefficients of the bridge and of the midpoint rectifier differ. -/
theorem bridge_vs_midpoint_Sa_differ : Sa (π / 3) ≠ Sa (2 * π / 3) := by
  rw [sa_pi_3, sa_2pi_3]
  have h : 3 * √3 / (2 * π) = 2 * (3 * √3 / (4 * π)) := by field_simp; norm_num
  have hp : 0 < 3 * √3 / (4 * π) := by positivity
  rw [h]
  linarith

/-- Single-phase full-wave (bridge, `q = 1`) and two-phase midpoint (`q = 2`) have
    the same pulse width. -/
theorem bifasico_T_coincides : π / 1 = 2 * π / 2 := by ring

/-- Single-phase full-wave, mean value: `T = π`. -/
theorem vcc_single_phase (Vmax a : ℝ) :
    VCC (pulse Vmax) π a = 2 / π * Vmax * cos a := by
  rw [vcc_master_theorem _ _ _ pi_ne_zero, sa_pi_2]; ring

/-- Single-phase full-wave, RMS value: it is `Vmax/√2` for **every** firing angle.
    ACL2(r) showed that the original table row could not be right; here the
    corrected row is proved directly. -/
theorem vrms_single_phase_constant (Vmax a : ℝ) (hV : 0 ≤ Vmax) :
    VRMS (pulse Vmax) π a = Vmax / √2 := by
  rw [vrms_master_theorem _ _ _ hV pi_ne_zero, sa_pi_val]; simp

/-- The original row, `√(1 + cos 2α)`, is not 1 at `α = π/3`
    (`q1-table-VRMS-row-inconsistent-with-master-eq`). -/
theorem q1_table_VRMS_row_inconsistent_with_master_eq :
    Sa π = 0 ∧ √(1 + cos (2 * π / 3)) ≠ 1 := by
  refine ⟨sa_pi_val, fun h => ?_⟩
  rw [cosine_2pi_3, sqrt_eq_one] at h
  norm_num at h

/-! ## Part 3. Three-phase semi-converter

ACL2(r) checked the formulas at three angles. Here the starting point is the
circuit: while the thyristor of phase `a` conducts, the diode group connects the
phase of lowest voltage, so the output is `va - min(va, vb, vc)`. This includes
the free-wheeling diode: when `va` is the lowest phase, the output is 0.

The thyristor conducts on `[α - π/3, α + π/3]` and the output repeats every
`2π/3`, so `VCC` and `VRMS` are used with `T = 2π/3`. -/

/-- Output voltage while the thyristor of phase `a` conducts. -/
noncomputable def semiWave (Vmax x : ℝ) : ℝ :=
  Vmax * (cos x - min (cos x) (min (cos (x - 2 * π / 3)) (cos (x + 2 * π / 3))))

theorem continuous_semiWave (Vmax : ℝ) : Continuous (semiWave Vmax) := by
  unfold semiWave
  fun_prop

theorem difference_bc (x : ℝ) :
    cos (x + 2 * π / 3) - cos (x - 2 * π / 3) = -(√3 * sin x) := by
  rw [cos_sub, cos_add, sine_2pi_3]; ring

/-- Between `-π/3` and `0` the diode of phase `b` conducts. -/
theorem wave_segment_b (Vmax x : ℝ) (h1 : -(π / 3) ≤ x) (h2 : x ≤ 0) :
    semiWave Vmax x = √3 * Vmax * cos (x + π / 6) := by
  have hpi := pi_pos
  have hab := line_voltage_ab x
  have hbc := difference_bc x
  have hc : 0 ≤ cos (x + π / 6) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hs : sin x ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le h2 (by linarith)
  have p1 : 0 ≤ √3 * cos (x + π / 6) := by positivity
  have p2 : 0 ≤ √3 * -sin x := mul_nonneg (sqrt_nonneg _) (by linarith)
  rw [semiWave, min_eq_left (show cos (x - 2 * π / 3) ≤ cos (x + 2 * π / 3) by linarith),
    min_eq_right (show cos (x - 2 * π / 3) ≤ cos x by linarith), hab]
  ring

/-- Between `0` and `2π/3` the diode of phase `c` conducts. -/
theorem wave_segment_c (Vmax x : ℝ) (h1 : 0 ≤ x) (h2 : x ≤ 2 * π / 3) :
    semiWave Vmax x = √3 * Vmax * cos (x + -(π / 6)) := by
  have hpi := pi_pos
  have hac := line_voltage_ac x
  have hbc := difference_bc x
  have hc : 0 ≤ cos (x - π / 6) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
  have p1 : 0 ≤ √3 * cos (x - π / 6) := by positivity
  have p2 : 0 ≤ √3 * sin x := by positivity
  rw [semiWave, min_eq_right (show cos (x + 2 * π / 3) ≤ cos (x - 2 * π / 3) by linarith),
    min_eq_right (show cos (x + 2 * π / 3) ≤ cos x by linarith), hac, ← sub_eq_add_neg]
  ring

/-- Between `2π/3` and `4π/3` the output is zero (free-wheeling). -/
theorem wave_segment_zero (Vmax x : ℝ) (h1 : 2 * π / 3 ≤ x) (h2 : x ≤ 4 * π / 3) :
    semiWave Vmax x = 0 := by
  have hpi := pi_pos
  have hab := line_voltage_ab x
  have hac := line_voltage_ac x
  have hb : cos (x + π / 6) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hc : cos (x - π / 6) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have p1 := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg 3) hb
  have p2 := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg 3) hc
  rw [semiWave, min_eq_left (le_min (by linarith) (by linarith))]
  ring

/-- General rule: if the wave equals `f` on `[l, m]` and `g` on `[m, u]`, the
    integral of `F(wave)` splits in two. -/
theorem integral_split (Vmax l m u : ℝ) (F f g : ℝ → ℝ) (hF : Continuous F)
    (hlm : l ≤ m) (hmu : m ≤ u)
    (hf : ∀ x, l ≤ x → x ≤ m → semiWave Vmax x = f x)
    (hg : ∀ x, m ≤ x → x ≤ u → semiWave Vmax x = g x) :
    ∫ x in l..u, F (semiWave Vmax x)
      = (∫ x in l..m, F (f x)) + ∫ x in m..u, F (g x) := by
  have hc : Continuous fun x => F (semiWave Vmax x) := hF.comp (continuous_semiWave Vmax)
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable l m)
    (hc.intervalIntegrable m u)]
  congr 1
  · refine integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hlm] at hx
    simp only [hf x hx.1 hx.2]
  · refine integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hmu] at hx
    simp only [hg x hx.1 hx.2]

/-- **Eq. (14).** Mean value of the semi-converter, for every `α` between 0 and π:
    `VCC = (3√3/2π)·Vmax·(1 + cos α)`. -/
theorem semiconv_VCC (Vmax a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ π) :
    VCC (semiWave Vmax) (2 * π / 3) a = 3 * √3 / (2 * π) * Vmax * (1 + cos a) := by
  have hpi := pi_pos
  have key : ∫ x in (a - 2 * π / 3 / 2)..(a + 2 * π / 3 / 2), semiWave Vmax x
      = √3 * Vmax * (1 + cos a) := by
    rcases le_total a (π / 3) with h | h
    · -- First regime: the window splits at 0.
      have hp := integral_split Vmax (a - 2 * π / 3 / 2) 0 (a + 2 * π / 3 / 2) (fun y => y) _ _
        continuous_id (by linarith) (by linarith)
        (fun x hx hx' => wave_segment_b Vmax x (by linarith) hx')
        (fun x hx hx' => wave_segment_c Vmax x hx (by linarith))
      rw [hp, integral_cosine, integral_cosine, zero_add, zero_add, sin_neg,
        show a - 2 * π / 3 / 2 + π / 6 = a - π / 6 by ring,
        show a + 2 * π / 3 / 2 + -(π / 6) = a + π / 6 by ring,
        sin_add, sin_sub, sin_pi_div_six]
      ring
    · -- Second regime: the window splits at 2π/3, followed by free-wheeling.
      have hp := integral_split Vmax (a - 2 * π / 3 / 2) (2 * π / 3) (a + 2 * π / 3 / 2)
        (fun y => y) _ (fun _ => 0) continuous_id (by linarith) (by linarith)
        (fun x hx hx' => wave_segment_c Vmax x (by linarith) hx')
        (fun x hx hx' => wave_segment_zero Vmax x hx (by linarith))
      rw [hp, integral_cosine, integral_zero,
        show 2 * π / 3 + -(π / 6) = π / 2 by ring,
        show a - 2 * π / 3 / 2 + -(π / 6) = a - π / 2 by ring,
        sin_pi_div_two, sin_sub_pi_div_two]
      ring
  rw [VCC, key]
  field_simp

/-- **Eq. (15).** RMS value of the semi-converter for `0 ≤ α ≤ π/3`. -/
theorem semiconv_VRMS_1 (Vmax a : ℝ) (hV : 0 ≤ Vmax) (h0 : 0 ≤ a) (h1 : a ≤ π / 3) :
    VRMS (semiWave Vmax) (2 * π / 3) a
      = √3 * Vmax * √(3 / (4 * π) * (2 * π / 3 + √3 * cos a ^ 2)) := by
  have hpi := pi_pos
  have key : ∫ x in (a - 2 * π / 3 / 2)..(a + 2 * π / 3 / 2), semiWave Vmax x ^ 2
      = (√3 * Vmax) ^ 2 * ((2 * π / 3 + √3 * cos a ^ 2) / 2) := by
    have hp := integral_split Vmax (a - 2 * π / 3 / 2) 0 (a + 2 * π / 3 / 2) (fun y => y ^ 2) _ _
      (by fun_prop) (by linarith) (by linarith)
      (fun x hx hx' => wave_segment_b Vmax x (by linarith) hx')
      (fun x hx hx' => wave_segment_c Vmax x hx (by linarith))
    rw [hp, integral_cosine_sq, integral_cosine_sq,
      show 2 * (0 + π / 6) = π / 3 by ring,
      show 2 * (0 + -(π / 6)) = -(π / 3) by ring,
      show 2 * (a - 2 * π / 3 / 2 + π / 6) = 2 * a - π / 3 by ring,
      show 2 * (a + 2 * π / 3 / 2 + -(π / 6)) = 2 * a + π / 3 by ring,
      sin_neg, sin_add, sin_sub, sin_pi_div_three, cos_pi_div_three, cos_two_mul]
    ring
  rw [VRMS, key, show 1 / (2 * π / 3) *
      ((√3 * Vmax) ^ 2 * ((2 * π / 3 + √3 * cos a ^ 2) / 2))
      = (√3 * Vmax) ^ 2 * (3 / (4 * π) * (2 * π / 3 + √3 * cos a ^ 2)) by
        field_simp; ring,
    sqrt_mul (by positivity), sqrt_sq (by positivity)]

/-- **Eq. (16).** RMS value of the semi-converter for `π/3 ≤ α ≤ π`. -/
theorem semiconv_VRMS_2 (Vmax a : ℝ) (hV : 0 ≤ Vmax) (h0 : π / 3 ≤ a) (h1 : a ≤ π) :
    VRMS (semiWave Vmax) (2 * π / 3) a
      = √3 * Vmax * √(3 / (4 * π) * (π - a + 1 / 2 * sin (2 * a))) := by
  have hpi := pi_pos
  have key : ∫ x in (a - 2 * π / 3 / 2)..(a + 2 * π / 3 / 2), semiWave Vmax x ^ 2
      = (√3 * Vmax) ^ 2 * ((π - a + 1 / 2 * sin (2 * a)) / 2) := by
    have hp := integral_split Vmax (a - 2 * π / 3 / 2) (2 * π / 3) (a + 2 * π / 3 / 2)
      (fun y => y ^ 2) _ (fun _ => 0) (by fun_prop) (by linarith) (by linarith)
      (fun x hx hx' => wave_segment_c Vmax x (by linarith) hx')
      (fun x hx hx' => wave_segment_zero Vmax x hx (by linarith))
    rw [hp, integral_cosine_sq,
      show 2 * (2 * π / 3 + -(π / 6)) = π by ring,
      show 2 * (a - 2 * π / 3 / 2 + -(π / 6)) = 2 * a - π by ring,
      sin_pi, sin_sub_pi]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    ring
  rw [VRMS, key, show 1 / (2 * π / 3) *
      ((√3 * Vmax) ^ 2 * ((π - a + 1 / 2 * sin (2 * a)) / 2))
      = (√3 * Vmax) ^ 2 * (3 / (4 * π) * (π - a + 1 / 2 * sin (2 * a))) by
        field_simp; ring,
    sqrt_mul (by positivity), sqrt_sq (by positivity)]

/-! The three checks of book 02. -/

/-- (i) The two branches agree at `α = π/3`. -/
theorem semiconv_continuity_at_pi_3 :
    √3 * cos (π / 3) ^ 2 = 1 / 2 * sin (2 * π / 3) := by
  rw [cos_pi_div_three, sine_2pi_3]; ring

/-- (ii) At `α = 0` the uncontrolled three-phase bridge, eq. (13), is recovered. -/
theorem semiconv_alpha_0_matches_bridge (Vmax : ℝ) (hV : 0 ≤ Vmax) :
    VRMS (semiWave Vmax) (2 * π / 3) 0 = VRMS (pulse (√3 * Vmax)) (π / 3) 0 := by
  have hpi := pi_pos
  rw [semiconv_VRMS_1 _ _ hV le_rfl (by positivity), eq13_VRMS_bridge_3ph _ _ hV,
    mul_zero, cos_zero]
  have e : 3 / (4 * π) * (2 * π / 3 + √3 * 1 ^ 2) = (1 + 3 * √3 / (2 * π) * 1) / 2 := by
    field_simp
    ring
  rw [e, sqrt_div (by positivity)]
  ring

/-- (iii) At `α = π` the output vanishes: `VRMS = 0` and `VCC = 0`. -/
theorem semiconv_alpha_pi_zero (Vmax : ℝ) (hV : 0 ≤ Vmax) :
    VRMS (semiWave Vmax) (2 * π / 3) π = 0 ∧ VCC (semiWave Vmax) (2 * π / 3) π = 0 := by
  have hpi := pi_pos
  constructor
  · rw [semiconv_VRMS_2 _ _ hV (by linarith) le_rfl, sin_two_pi]; simp
  · rw [semiconv_VCC _ _ hpi.le le_rfl, cos_pi]; ring

/-! ## Part 4. The twelve-pulse row

The table of the paper gives `VCC = (6/π)·sin(π/12)·√3·Vmax·cos α` and does not
say how the two bridges are combined; the paper states that this row was not
mechanized. With `T = π/6`, the mean value is computed here for the series and
the parallel connections and for the direct substitution `Vm = √3·Vmax`. The
printed row matches none of them: it is half of the direct substitution. -/

/-- Two bridges shifted by 30° (±15° from the pulse centre), in series. -/
noncomputable def twelvePulseSeries (Vmax x : ℝ) : ℝ :=
  √3 * Vmax * cos (x + π / 12) + √3 * Vmax * cos (x - π / 12)

/-- The two bridges in parallel through an interphase reactor: their average. -/
noncomputable def twelvePulseParallel (Vmax x : ℝ) : ℝ := twelvePulseSeries Vmax x / 2

/-- The sum is again a cosine pulse, with peak `2√3·cos(π/12)·Vmax`. -/
theorem twelve_pulse_series_is_pulse (Vmax : ℝ) :
    twelvePulseSeries Vmax = pulse (2 * √3 * cos (π / 12) * Vmax) := by
  funext x
  simp only [twelvePulseSeries, pulse, cos_add, cos_sub]
  ring

theorem twelve_pulse_parallel_is_pulse (Vmax : ℝ) :
    twelvePulseParallel Vmax = pulse (√3 * cos (π / 12) * Vmax) := by
  funext x
  simp only [twelvePulseParallel, twelve_pulse_series_is_pulse, pulse]
  ring

theorem Sa_pi_12 : Sa (π / 12) = 12 / π * sin (π / 12) := by
  rw [Sa_of_ne_zero (by positivity)]; field_simp

theorem sin_cos_pi_12 : sin (π / 12) * cos (π / 12) = 1 / 4 := by
  have h := sin_two_mul (π / 12)
  rw [show 2 * (π / 12) = π / 6 by ring, sin_pi_div_six] at h
  linarith

/-- In series: `VCC = (6√3/π)·Vmax·cos α`, twice that of one bridge. -/
theorem vcc_twelve_pulse_series (Vmax a : ℝ) :
    VCC (twelvePulseSeries Vmax) (π / 6) a = 6 * √3 / π * Vmax * cos a := by
  rw [twelve_pulse_series_is_pulse, vcc_master_theorem _ _ _ (by positivity),
    show π / 6 / 2 = π / 12 by ring, Sa_pi_12]
  linear_combination (24 * √3 / π * Vmax * cos a) * sin_cos_pi_12

/-- In parallel: `VCC = (3√3/π)·Vmax·cos α`, the same as one bridge. -/
theorem vcc_twelve_pulse_parallel (Vmax a : ℝ) :
    VCC (twelvePulseParallel Vmax) (π / 6) a = 3 * √3 / π * Vmax * cos a := by
  rw [twelve_pulse_parallel_is_pulse, vcc_master_theorem _ _ _ (by positivity),
    show π / 6 / 2 = π / 12 by ring, Sa_pi_12]
  linear_combination (12 * √3 / π * Vmax * cos a) * sin_cos_pi_12

/-- Direct substitution in eq. (7), with `Vm = √3·Vmax`: the factor is `12/π`. -/
theorem vcc_twelve_pulse_direct (Vmax a : ℝ) :
    VCC (pulse (√3 * Vmax)) (π / 6) a
      = 12 / π * sin (π / 12) * √3 * Vmax * cos a := by
  rw [vcc_master_theorem _ _ _ (by positivity),
    show π / 6 / 2 = π / 12 by ring, Sa_pi_12]
  ring

/-- The value printed in the table. -/
noncomputable def twelvePulseRow (Vmax a : ℝ) : ℝ :=
  6 / π * sin (π / 12) * √3 * Vmax * cos a

theorem twelve_pulse_row_is_half (Vmax a : ℝ) :
    twelvePulseRow Vmax a = VCC (pulse (√3 * Vmax)) (π / 6) a / 2 := by
  rw [vcc_twelve_pulse_direct, twelvePulseRow]; ring

/-- For `Vmax > 0` and `0 ≤ α < π/2`, the printed row lies below the mean value of
    a single bridge, so it cannot be either connection of two bridges. -/
theorem twelve_pulse_row_lt_one_bridge (Vmax a : ℝ) (hV : 0 < Vmax)
    (h0 : 0 ≤ a) (h1 : a < π / 2) :
    twelvePulseRow Vmax a < VCC (pulse (√3 * Vmax)) (π / 3) a := by
  have hpi := pi_pos
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : sin (π / 12) < 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [eq12_VCC_bridge_3ph, twelvePulseRow]
  have hk : 0 < 6 / π * √3 * Vmax * cos a := by positivity
  have e1 : 6 / π * sin (π / 12) * √3 * Vmax * cos a
      = 6 / π * √3 * Vmax * cos a * sin (π / 12) := by ring
  have e2 : 3 * √3 / π * Vmax * cos a = 6 / π * √3 * Vmax * cos a * (1 / 2) := by ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left hs hk

/-- The ratio `VRMS/(Vm/√2)` of the row, `√(1 + Sa(π/6)·cos 2α)`, is correct, with
    `Vm` the actual peak of the pulse. -/
theorem vrms_twelve_pulse (Vm a : ℝ) (hV : 0 ≤ Vm) :
    VRMS (pulse Vm) (π / 6) a = Vm / √2 * √(1 + 3 / π * cos (2 * a)) := by
  rw [vrms_master_theorem _ _ _ hV (by positivity), sa_pi_6]

/-! ## Part 5. Axioms used

Only `propext`, `Classical.choice` and `Quot.sound` should appear. An unproved step
would show up as `sorryAx`. -/

#print axioms vcc_master_theorem
#print axioms vrms_master_theorem
#print axioms average_over_period
#print axioms vcc_midpoint_3ph
#print axioms vrms_midpoint_3ph
#print axioms eq12_VCC_bridge_3ph
#print axioms eq13_VRMS_bridge_3ph
#print axioms bridge_vs_midpoint_Sa_differ
#print axioms vrms_single_phase_constant
#print axioms q1_table_VRMS_row_inconsistent_with_master_eq
#print axioms semiconv_VCC
#print axioms semiconv_VRMS_1
#print axioms semiconv_VRMS_2
#print axioms semiconv_continuity_at_pi_3
#print axioms semiconv_alpha_0_matches_bridge
#print axioms semiconv_alpha_pi_zero
#print axioms vcc_twelve_pulse_series
#print axioms vcc_twelve_pulse_parallel
#print axioms twelve_pulse_row_is_half
#print axioms twelve_pulse_row_lt_one_bridge

end Rectifiers
