"""Tests of the partial trace, port conditioning and analyzer equivalence."""
from fractions import Fraction
from functools import reduce
from itertools import product
from math import prod

import numpy as np


def check_rational_branches():
    # Each clock's two midpoint-basis branch vectors are (p,+q) and (p,-q).
    F = Fraction
    coefficients = [(F(12, 13), F(5, 13)), (F(4, 5), F(3, 5)), (F(24, 25), F(7, 25))]
    previous_marginals = {}
    for count in (1, 2, 3):
        sites = coefficients[:count]
        strings = tuple(product((0, 1), repeat=count))
        overlaps = [p*p - q*q for p, q in sites]

        def amplitude(branch, bits):
            """Clock-branch coefficient with rational midpoint-basis entries."""
            return prod(sites[j][bit] * (-1)**(branch * bit) for j, bit in enumerate(bits))

        visibility = sum(amplitude(0, bits)*amplitude(1, bits) for bits in strings)
        assert visibility == prod(overlaps)
        joint_total = 0
        dark_total = 0
        print(f"{count} clocks, tagged dark = {sites[0][1]**2}, visibility = {visibility}")
        for port in (1, -1):
            from_amplitudes = {}
            for bits in strings:
                probability = (amplitude(0, bits) + port*amplitude(1, bits))**2 / 4
                assert probability == (amplitude(0, bits)**2 if port == (-1)**sum(bits) else 0)
                from_amplitudes[bits] = probability
            port_probability = sum(from_amplitudes.values())
            joint_dark = sum(value for bits, value in from_amplitudes.items() if bits[0])
            assert port_probability == (1 + port*visibility)/2
            assert joint_dark == (1-overlaps[0])*(1-port*prod(overlaps[1:]))/4
            joint_total += port_probability
            dark_total += joint_dark
            print(f"  port {port:+}: probability {port_probability}, dark | port {joint_dark/port_probability}")
        assert joint_total == 1 and dark_total == sites[0][1]**2

        for kept in range(1, min(2, count) + 1):
            local_strings = tuple(product((0, 1), repeat=kept))
            traced_strings = tuple(product((0, 1), repeat=count-kept))
            marginal = tuple(tuple(
                sum(amplitude(b, x+rest)*amplitude(b, y+rest)/2
                    for b in (0, 1) for rest in traced_strings)
                for y in local_strings) for x in local_strings)
            assert previous_marginals.setdefault(kept, marginal) == marginal


def kron(factors):
    return reduce(np.kron, factors)


def trace_outer(ket, bra, dimensions, kept):
    """Partial trace of |ket><bra| over the tensor factors outside kept."""
    order = list(kept) + [j for j in range(len(dimensions)) if j not in kept]
    size = prod(dimensions[j] for j in kept)
    left = ket.reshape(dimensions).transpose(order).reshape(size, -1)
    right = bra.reshape(dimensions).transpose(order).reshape(size, -1)
    return left @ right.conj().T


def check_local_motion():
    rng = np.random.default_rng(5114)

    def motional_ket():
        ket = rng.normal(size=2) + 1j*rng.normal(size=2)
        return ket / np.linalg.norm(ket)

    sites = [[np.concatenate((motional_ket(), motional_ket()))/np.sqrt(2)
              for _ in range(3)] for _ in range(2)]
    branches = [kron(branch) for branch in sites]
    psi = np.concatenate(branches)/np.sqrt(2)
    overlaps = [np.vdot(right, left) for left, right in zip(*sites)]
    visibility = prod(overlaps)
    np.testing.assert_allclose(trace_outer(psi, psi, [2]*7, [0]),
                               np.array([[1, visibility], [visibility.conjugate(), 1]])/2,
                               atol=2e-14, rtol=0)
    for addressed in ([0], [0, 2]):
        indices = [2*j+1 for j in addressed]

        def local_block(left, right):
            return kron([trace_outer(sites[left][j], sites[right][j], [2, 2], [0])
                         for j in addressed])

        marginal = (local_block(0, 0) + local_block(1, 1))/2
        cross = local_block(0, 1) * prod(overlaps[j] for j in range(3) if j not in addressed)
        np.testing.assert_allclose(trace_outer(psi, psi, [2]*7, indices), marginal, atol=2e-14, rtol=0)
        for phi in (0, .71, 2.11):
            combined = np.zeros_like(marginal)
            for port in (1, -1):
                projected = (branches[0] + port*np.exp(-1j*phi)*branches[1])/2
                direct = trace_outer(projected, projected, [2]*6, [j-1 for j in indices])
                coherent = np.exp(1j*phi)*cross
                predicted = marginal/2 + port*(coherent+coherent.conj().T)/4
                probability = (1 + port*(np.exp(1j*phi)*visibility).real)/2
                np.testing.assert_allclose(direct, predicted, atol=2e-14, rtol=0)
                np.testing.assert_allclose(np.trace(direct), probability, atol=2e-14, rtol=0)
                assert np.linalg.eigvalsh(direct/probability).min() > -2e-14
                combined += direct
            np.testing.assert_allclose(combined, marginal, atol=2e-14, rtol=0)
    print("Complex local-motion wavefunctions: source, one-/two-clock traces and both ports passed.")


def check_equatorial_equivalence():
    rng = np.random.default_rng(37199)
    identity = np.eye(2)
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])

    def effect(angle, outcome):
        return (identity + outcome*(np.cos(angle)*x+np.sin(angle)*y))/2

    def spinor(angle):
        return np.exp(.5j*angle*np.array([-1, 1]))/np.sqrt(2)

    count = 0
    maximum_error = 0
    for tags in (1, 2, 3):
        for _ in range(16):
            phases = rng.uniform(-np.pi, np.pi, tags)
            left = kron([spinor(theta) for theta in phases])
            right = kron([spinor(-theta) for theta in phases])
            psi = np.concatenate([left, right])/np.sqrt(2)
            state = np.outer(psi, psi.conj())
            dephased = np.zeros_like(state)
            for port in (1, -1):
                projector = np.kron(effect(0, port), np.eye(2**tags))
                dephased += projector @ state @ projector
            assert np.linalg.eigvalsh(dephased).min() > -2e-14
            for phi in (0, np.pi/2, *rng.uniform(-np.pi, np.pi, 3)):
                analyzers = rng.uniform(-np.pi, np.pi, tags)
                for bits in product((1, -1), repeat=tags):
                    measurement = kron([effect(beta, bit) for beta, bit in zip(analyzers, bits)])
                    cross = np.vdot(right, measurement @ left)
                    closed_form = prod((np.cos(a)+bit*np.cos(beta))/2
                                       for a, bit, beta in zip(phases, bits, analyzers))
                    np.testing.assert_allclose(cross, closed_form, atol=2e-14, rtol=0)
                    for port in (1, -1):
                        joint = np.kron(effect(phi, port), measurement)
                        maximum_error = max(maximum_error, abs(np.trace(joint @ (state-dephased))))
                        count += 1
    assert maximum_error < 2e-14
    print(f"Equatorial analyzer equivalence: {count} joint cells; max error {maximum_error:.3g}.")


def run():
    check_rational_branches()
    check_local_motion()
    check_equatorial_equivalence()


if __name__ == "__main__":
    run()
