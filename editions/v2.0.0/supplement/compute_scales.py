"""Reproduce the Comment's figures in SI units and bound the discrete array."""
import math

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss

PARAMETERS = {
    "G": "6.67430e-11",
    "c": "299792458",
    "mass": "2.18e-8",
    "omega_clock": "1.82e19",
    "distance": "450e-6",
    "displacement": "1e-7",
    "density": "4e28",
    "hold": "5e6",
    "lifetime": "0.46",
}
SITE_COUNT = 10**23
ARRAY_SHAPE = (50_000_000, 50_000_000, 40_000_000)


def phase_per_inverse_metre(values):
    return values["G"] * values["mass"] * values["omega_clock"] / (2 * values["c"]**2)


def on_axis_rate(values):
    distance, shift = values["distance"], values["displacement"]
    return phase_per_inverse_metre(values) * shift / (distance * (distance+shift))


def integrate_cube(values, seconds, order):
    """Gauss-Legendre tensor quadrature for continuum log overlap and dark count."""
    side = (SITE_COUNT / values["density"])**(1/3)
    distance, shift = values["distance"], values["displacement"]
    node, weights = leggauss(order)
    transverse = side*(node+1)/4
    transverse_weights = side*weights/4
    radius_squared = transverse[:, None]**2 + transverse[None, :]**2
    plane_weight = 4*transverse_weights[:, None]*transverse_weights[None, :]
    normal = distance + side*(node+1)/2
    normal_weights = side*weights/2
    phase_coefficient = seconds * phase_per_inverse_metre(values)
    log_visibility = mean_dark = 0.
    for z, weight in zip(normal, normal_weights):
        left = np.sqrt(radius_squared + z*z)
        right = np.sqrt(radius_squared + (z+shift)**2)
        # Stable rationalized 1/left - 1/right for the close source paths.
        inverse_distance_difference = shift*(2*z+shift) / (left*right*(left+right))
        dark = np.sin(phase_coefficient*inverse_distance_difference/2)**2
        log_visibility += values["density"]*weight*np.sum(plane_weight*np.log1p(-2*dark))
        mean_dark += values["density"]*weight*np.sum(plane_weight*dark)
    return float(log_visibility), float(mean_dark)


def lattice_enclosure():
    """Enclose the overlap on exactly 10^23 simple-cubic sites without enumeration."""
    with mp.workdps(85):
        values = {name: mp.mpf(value) for name, value in PARAMETERS.items()}
        distance, shift, density = (values[key] for key in ("distance", "displacement", "density"))
        pitch = density**(-mp.mpf(1)/3)
        width, _, depth = (size*pitch for size in ARRAY_SHAPE)
        assert math.prod(ARRAY_SHAPE) == SITE_COUNT
        front = distance - pitch/2
        edge_error = 4*mp.sqrt(3)*pitch/front
        shift_ratio = 1 + shift/distance
        phase_difference_factor = values["hold"] * phase_per_inverse_metre(values) * shift

        def disk_integral(radius):
            return mp.pi/2 * (
                axial_primitive(front+depth, radius) - axial_primitive(front, radius)
            )

        radius_in = width/2 - pitch
        radius_out = mp.sqrt(2)*(width/2 + pitch)
        prefactor = density * phase_difference_factor**2
        phase_sq_lower = prefactor * disk_integral(radius_in) * shift_ratio**-4 * mp.exp(-edge_error)
        phase_sq_upper = prefactor * disk_integral(radius_out) * shift_ratio**2 * mp.exp(edge_error)
        maximum_angle = values["hold"]*on_axis_rate(values)*shift_ratio
        visibility_lower = mp.exp(-phase_sq_upper/(2*mp.cos(maximum_angle)**2))
        visibility_upper = mp.exp(-phase_sq_lower/2)
        assert mp.mpf("0.6963") < visibility_lower < visibility_upper < mp.mpf("0.6994")
        return visibility_lower, visibility_upper


def axial_primitive(z, radius):
    return -1/z - mp.atan(z/radius)/(2*radius) + z/(2*(z*z+radius*radius))


def require_rounding(measured, printed, tolerance):
    assert abs(measured - printed) <= tolerance, (measured, printed, tolerance)


def run():
    v = {name: float(value) for name, value in PARAMETERS.items()}
    a_rate = on_axis_rate(v)
    a = v["hold"]*a_rate
    dark = math.sin(a/2)**2
    contrast_loss = 2*dark
    time_to_half = math.acos(.5)/a_rate
    length_mm = 1000*(SITE_COUNT/v["density"])**(1/3)
    coarse = integrate_cube(v, v["hold"], 48)
    log_visibility, count = integrate_cube(v, v["hold"], 80)
    assert max(abs(x-y) for x, y in zip(coarse, (log_visibility, count))) < 3e-10
    visibility = math.exp(log_visibility)
    spectators = visibility/(1-2*dark)

    require_rounding(a_rate, 7.27345e-17, 5e-23)
    require_rounding(contrast_loss, 6.61e-20, 5e-23)
    require_rounding(dark, 3.31e-20, 5e-23)
    require_rounding(time_to_half, 1.44e16, 5e13)
    require_rounding(time_to_half/v["hold"], 2.88e9, 5e6)
    require_rounding(length_mm, 13.5721, 5e-5)
    require_rounding(visibility, .698309, 5e-7)
    require_rounding(count, .17955, 5e-6)

    print(f"Face half-differential angular rate: {a_rate:.12g} rad/s")
    print(f"Face loss at the quoted hold: {contrast_loss:.12g}")
    print(f"Face dark probability: {dark:.12g}")
    print(f"Formal first half contrast: {time_to_half:.12g} s")
    print(f"Ratio to the quoted hold: {time_to_half/v['hold']:.12g}")
    print(f"Cube side: {length_mm:.12g} mm")
    print(f"Continuum cube visibility: {visibility:.12g}")
    print(f"Continuum cube mean dark count: {count:.12g}")

    weighted_total = 0.
    reference_ports = ((1, .849154, 5.87e-21, 5e-24), (-1, .150846, 1.86e-19, 5e-22))
    for port, printed_p, printed_conditional, rounding_tol in reference_ports:
        probability = (1+port*visibility)/2
        joint_dark = dark*(1-port*spectators)/2
        conditional_dark = joint_dark/probability
        weighted_total += joint_dark
        require_rounding(probability, printed_p, 5e-7)
        require_rounding(conditional_dark, printed_conditional, rounding_tol)
        print(f"Port {port:+}: P = {probability:.12g}, "
              f"P(dark, port) = {joint_dark:.12g}, P(dark | port) = {conditional_dark:.12g}")
    assert math.isclose(weighted_total, dark, rel_tol=2e-15)
    print(f"Port-weighted tagged dark probability: {weighted_total:.12g}")

    lattice_lower, lattice_upper = lattice_enclosure()
    bounds = " to ".join(mp.nstr(value, 12) for value in (lattice_lower, lattice_upper))
    print(f"Finite rectangular array visibility enclosure: {bounds}")

    _, short_count = integrate_cube(v, v["lifetime"], 80)
    trial_lower_bound = math.log(.05)/math.log1p(-short_count)
    damping_factor = math.exp(-.5)
    background_dark = (1-damping_factor)/2
    require_rounding(short_count, 1.52e-15, 5e-18)
    require_rounding(trial_lower_bound, 1.97e15, 5e12)
    require_rounding(damping_factor, .607, 5e-4)
    require_rounding(background_dark, .197, 5e-4)
    print(f"At one lifetime, lossless cube mean count: {short_count:.12g}")
    print(f"Independent preparations for a 95% chance of at least one count, "
          f"ideal lower bound: {trial_lower_bound:.12g}")
    print(f"At one lifetime, lifetime-only coherence: {damping_factor:.12g}, "
          f"zero-gravity dark background per nucleus: {background_dark:.12g}")


if __name__ == "__main__":
    run()
