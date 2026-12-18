"""Run the finite checks with the Python standard library."""

from coefficients import check_coefficients
from five import check_five
from orders import check_orders
from seeds import check_seeds
from seven import check_seven


def main():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE. The checks use assertions.")
    check_five()
    check_seeds()
    check_seven()
    check_coefficients()
    check_orders()


if __name__ == "__main__":
    main()
