# Entropy-Efficient Exact Sampling on Integer Fibers

Ayu Tukimiya · English manuscript

Open [main.pdf](main.pdf) to read the paper. Build from this directory with `tectonic main.tex`. The bibliography is part of the source. Chapter 5 specifies the sampler, Chapters 8–14 prove the main bounds and Chapter 15 treats acceptance refinement.

Run `python3 verify.py` to reproduce the finite checks of Chapter 7 using the Python standard library. The driver works in a temporary directory and compares all recorded results except environment metadata and timings. The archived measurements are retained alongside the programs. The one-dimensional experiment uses a fixed pseudorandom seed.

The experiments test particular finite kernels and a one-dimensional prototype. They do not implement the full certified sampler. See Appendix B for inputs and limitations.
