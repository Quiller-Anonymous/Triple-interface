#!/usr/bin/env python3
"""Compare oriented four-point terms for the same target and roster boxes."""

import argparse
import json
from pathlib import Path
from statistics import median
from unittest.mock import patch

import exp_stage4_fixed_target_four_point_atlas as atlas


def cubic_cutoff(t: float) -> float:
    # Cubing chi preserves its endpoint values and the telescoping partition.
    def chi(y: float) -> float:
        return 1.0 - atlas.smooth_step(y - 1.0)

    return max(0.0, chi(t) ** 3 - chi(2.0 * t) ** 3)


def summarize(scale: dict) -> dict:
    def signed(block: dict) -> float:
        return block["generic_over_log3_threshold"]

    right_prime = left_prime = both_prime = transpose_positive = 0
    peaks, transposed_ratios, paired_peaks, envelopes = [], [], [], []
    for target in scale["targets"]:
        boxes = {
            (b["left_j"], b["right_j"], b["left_r_box"], b["right_r_box"]): b
            for b in target["blocks"]
        }
        if not boxes:
            continue
        j, k, r, s = max(boxes, key=lambda key: signed(boxes[key]))
        chosen = boxes[j, k, r, s]
        peak = signed(chosen)
        if peak <= 0:
            continue
        transpose = signed(boxes[k, j, s, r])
        right_prime += s == 1
        left_prime += r == 1
        both_prime += r == s == 1
        transpose_positive += transpose > 0
        transposed_ratios.append(transpose / peak)
        peaks.append(peak)
        envelopes.append(chosen["absolute_over_log3_threshold"])
        paired_peaks.append(max(
            min(signed(b), signed(boxes[k, j, s, r]))
            for (j, k, r, s), b in boxes.items() if b["record_count"]
        ))
    return {
        "X": scale["X"],
        "targets": len(scale["targets"]),
        "positive_peak_targets": len(peaks),
        "peak_right_cofactor_one": right_prime,
        "peak_left_cofactor_one": left_prime,
        "peak_both_cofactors_one": both_prime,
        "peak_transpose_positive": transpose_positive,
        "median_transpose_over_peak": median(transposed_ratios) if peaks else None,
        "max_peak_over_T3": max(peaks, default=None),
        "max_paired_min_over_T3": max(paired_peaks, default=None),
        "median_peak_envelope_over_T3": median(envelopes) if peaks else None,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-json", type=Path, help="summarize existing atlas output")
    parser.add_argument("--x", type=int, default=262144)
    parser.add_argument("--target-count", type=int, default=31)
    parser.add_argument("--seed", type=int, default=20261103)
    args = parser.parse_args()
    if args.atlas_json:
        result = {"baseline": [
            summarize(scale) for scale in json.loads(args.atlas_json.read_text())["scales"]
        ]}
    else:
        result = {}
        for name, cutoff in (("baseline", atlas.dyadic_cutoff), ("chi_cubed", cubic_cutoff)):
            with patch.object(atlas, "dyadic_cutoff", cutoff):
                if atlas.validate_dyadic_partition() > 1e-12:
                    raise RuntimeError(f"partition check failed: {name}")
                result[name] = summarize(atlas.analyze_scale(
                    args.x, target_count=args.target_count, target_mode="random",
                    target_seed=args.seed, central_factor=2.0, brute_limit=0,
                ))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
