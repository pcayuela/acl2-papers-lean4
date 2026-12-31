# acl2-papers-lean4

Lean 4 (Mathlib) versions of the ACL2 and ACL2(r) books behind three works by
Pablo Oscar Cayuela, presented at the ACL2 2026 Workshop.

| Folder | Work | ACL2 books |
|---|---|---|
| [`AcMachine/`](AcMachine/AcMachine.lean) | *Mechanized Verification of Complex-to-Vector Derivations in a Three-Phase AC Machine Model*, [arXiv:2612.05752](https://arxiv.org/abs/2612.05752) | [ACL2-ACmotormodel-check](https://github.com/pcayuela/ACL2-ACmotormodel-check) |
| [`Rectifiers/`](Rectifiers/Rectifiers.lean) | *Mechanized Verification of q-Pulse Rectifier Voltage Equations in ACL2(r): Certified Results and a Refined Roadmap*, [arXiv:2612.05753](https://arxiv.org/abs/2612.05753) | [ACL2-rectifiers-check](https://github.com/pcayuela/ACL2-rectifiers-check) |
| [`PolyRoots/`](PolyRoots/PolyRoots.lean) | Polynomial coefficients from roots, rump session | [acl2-poly-roots-coeffs](https://github.com/pcayuela/acl2-poly-roots-coeffs), [acl2-rump-poly-roots](https://github.com/pcayuela/acl2-rump-poly-roots) |

The ACL2 books remain the reference for the papers. This is a separate, later
development: it restates the theorems in Lean, keeps the names of the original
`defthm` forms where there is one, and proves some results that the ACL2 books
leave out.

## What is proved beyond the ACL2 books

**AC machine**

- The trigonometric functions, the complex exponential and √3 are Mathlib's, so
  no theorem depends on assumed properties of them.
- The flux linkage (eq. 32), the self and mutual inductances (eqs. 30 and 31) and
  the flux space vector (eq. 35) are derived from the magnetic induction in the
  air gap.
- The angle ζ is defined with `Complex.arg` (atan2), and the crest of the mmf wave
  is located at ζ.
- The collapse lemma is proved for q phases, not only three.
- The torque is derived from eq. (40), and again, independently, as the derivative
  of the mutual coenergy. Both give the exponent `+jε`.

**Rectifiers**

- The master equations hold for every real firing angle and pulse width, and the
  RMS one includes the square root.
- The three-phase semi-converter formulas, eqs. (10)-(12) of the paper, are derived
  from the ideal output waveform for every firing angle between 0 and π.
- The RMS value of the single-phase full-wave rectifier is proved constant.

**Polynomials**

- Everything holds over any commutative ring; the results on power sums need a
  field of characteristic zero.
- The table is proved to build Mathlib's polynomial `∏ (X - a_i)`, and `elemSym` to
  agree with `Multiset.esymm`.
- Over an integral domain, the zeros are exactly the given roots.
- The characteristic polynomial is computed from the traces of the powers for any
  square matrix over a field of characteristic zero; the ACL2 books cover
  upper-triangular matrices (`char_poly_from_traces_general`).
- Every symmetric polynomial is, in a unique way, a polynomial in the elementary ones
  (`fundamental_theorem_symmetric`). The proof is Mathlib's.

## A correction to the rectifier table

In the generalized table of the rectifier paper, the mean value of the
twelve-pulse row reads `(6/π) sin(π/12) √3 Vmax cos α`. The paper states that this
row was not mechanized. It does not match any connection of the two bridges:

| Case | Mean value |
|---|---|
| Printed row | `0.856 Vmax cos α` |
| Two bridges in parallel, interphase reactor | `(3√3/π) Vmax cos α ≈ 1.654 Vmax cos α` |
| Two bridges in series | `(6√3/π) Vmax cos α ≈ 3.308 Vmax cos α` |
| Master equation with `Vm = √3 Vmax`, `T = π/6` | `(12/π) sin(π/12) √3 Vmax cos α ≈ 1.713 Vmax cos α` |

The printed value is half of the last one (`twelve_pulse_row_is_half`) and is below
the mean value of a single bridge (`twelve_pulse_row_lt_one_bridge`). The RMS ratio
of the same row is correct.

## Limits

- Lean checks the proofs, not that the statements describe a real machine or
  converter. The models are the ideal ones of the papers: sinusoidal distribution
  and infinite iron permeability; ideal devices, continuous conduction and no
  commutation overlap.
- Eq. (40) of the AC machine is taken from Leonhard's book. The coenergy derivation
  does not use it, but takes as its starting point that the torque is the
  derivative of the coenergy at constant currents.
- The six-phase row of the rectifier table has no theorem of its own: with the
  `Vmax` of the equivalent bridge, as the paper defines it, it is the bridge row.

## Building

Lean 4.37.1 and Mathlib v4.37.1 are pinned.

```sh
git clone https://github.com/pcayuela/acl2-papers-lean4.git
cd acl2-papers-lean4
lake exe cache get
lake build
```

There is no `sorry` and no added axiom. Each file ends with `#print axioms` for its
main theorems; only `propext`, `Classical.choice` and `Quot.sound` appear.

## AI disclosure

The Lean files and this README were written by Claude, an AI model by Anthropic, at
the author's request and from his papers and ACL2 books. Only Lean's checking counts
as validation of the theorems.

## License

BSD 3-Clause, see [LICENSE](LICENSE).
