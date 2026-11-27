"""Run the numerical and proof checks from a local release checkout."""
import check_probabilities
import compute_scales


def main():
    if not __debug__:
        raise RuntimeError("Run without Python's -O option so the checks are enabled.")
    print("Born probabilities and partial traces")
    check_probabilities.run()
    print("\nScandium scales")
    compute_scales.run()


if __name__ == "__main__":
    main()
