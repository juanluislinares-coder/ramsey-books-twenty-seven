# Twenty-seven off-diagonal book Ramsey numbers

Juan Luis Linares O. · ORCID 0009-0007-6510-8409 · work done with the S1N system · 28 December 2026

R(B_{n-3}, B_n) = 4n-5 for n = 25, 31, 32, 34, 35, 36, 38, 39, 40, 41, 43, 44 and 45.
R(B_{n-4}, B_n) = 4n-7 for every even n from 18 to 44.

| File | Content |
|---|---|
| note.pdf, note_es.pdf (and .tex) | the note, in English and Spanish |
| witness_gapD_nN.txt | the 27 colorings (sets A and B), D = 3 or 4 |
| GapBooks.lean | both bounds for the 27 values |
| verify.py, verificar.s1n | independent checks of every edge (Python; S1N-PROG) |

## Check

    shasum -a 256 -c SHA256SUMS.txt
    python3 verify.py

Lean 4.29.1 with Mathlib revision 5e932f97dd25: `lake env lean GapBooks.lean`.

The upper bounds are due to D. Ardila. The two-block criterion is due to D. Ardila and A. Henriksson
(doi:10.5281/zenodo.25566059). Fourteen neighboring values were published before by 9vhwud-max
(github.com/9vhwud-max/book-ramsey-certificates, 17 December 2026) and are not claimed here; see the note.
AI assistance came from Claude and OpenAI Codex. License: CC BY 4.0.
