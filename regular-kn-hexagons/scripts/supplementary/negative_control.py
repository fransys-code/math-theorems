"""Negative control for certify_B2.py: the same certificate, rerun on (0, (355/113)/N] for N = 47, 46, 40,
must FAIL (B2 is not a face for n = 41..47). Shows that the procedure does not accept everything."""
import sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify_B2 as C
for N in (47, 46, 40):
    C.XB = C.PI_UP / N
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            C.main()
        print("N=%d : ACCEPTED (abnormal)" % N)
    except Exception as e:
        print("N=%d : rejected (%s: %s)" % (N, type(e).__name__, e))
