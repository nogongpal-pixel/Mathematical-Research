# Supplementary algebra check for the Shalev proof

This is optional and separate from the Lean proof. Obtain the [arXiv v1
source of Shalev](https://arxiv.org/src/2610.04770v1) as a tar.gz file.
Pass the file to the Python script with SymPy installed.

```sh
python3 verify_from_source.py shalevsrc.tar.gz
```

The exact archive used for the recorded run is identified in checked.log.
The script reads the relevant TeX entries as restricted polynomial data,
including all 40 entries of Table 4. It checks the specialized polynomial,
the first terms, the leading factorial reduction, the rational telescoping
identity and the two endpoint constants. The analytic use of the circle
and the input theorem are explained in the paper. They are outside the
scope of this auxiliary script.
