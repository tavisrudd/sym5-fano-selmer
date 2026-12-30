"""Return ordered ASCII rows of prime and elliptic trace, separated by one space."""
import os
import subprocess

CURVE = "0,-1,0,-77,289"


def trace_block(path, primes):
    binary = os.environ.get("ERGODIS_TOOLS")
    if binary:
        return subprocess.check_output([
            binary, "symmetric-power-l", "ap", "--curve", CURVE,
            "--primes", path, "--verify",
        ])

    # The public fallback uses PARI's own prime enumeration and trace routine.
    # Each caller checks every prime against a separate sieve.
    script = (
        f"E=ellinit([{CURVE}]);\n"
        f'forprime(p={primes[0]},{primes[-1]},'
        'if(p!=11 && p!=29,print(p," ",ellap(E,p))))\n'
    )
    proc = subprocess.run(["gp", "-fq"], input=script.encode("ascii"),
                          capture_output=True, check=True)
    if proc.stderr:
        raise RuntimeError(proc.stderr.decode())
    return proc.stdout
