# Veintisiete números de Ramsey de libros fuera de la diagonal

Juan Luis Linares O. · ORCID 0009-0007-6510-8409 · trabajo hecho con el sistema S1N · 28 de diciembre de 2026

R(B_{n-3}, B_n) = 4n-5 para n = 25, 31, 32, 34, 35, 36, 38, 39, 40, 41, 43, 44 y 45.
R(B_{n-4}, B_n) = 4n-7 para todo n par de 18 a 44.

| Archivo | Contenido |
|---|---|
| note.pdf, note_es.pdf (y .tex) | la nota, en inglés y español |
| witness_gapD_nN.txt | las 27 coloraciones (conjuntos A y B), D = 3 o 4 |
| GapBooks.lean | las dos cotas de los 27 valores |
| verify.py, verificar.s1n | comprobaciones independientes de cada arista (Python; S1N-PROG) |

## Comprobar

    shasum -a 256 -c SHA256SUMS.txt
    python3 verify.py

Lean 4.29.1 con la revisión 5e932f97dd25 de Mathlib: `lake env lean GapBooks.lean`.

Las cotas superiores son de D. Ardila. El criterio de los dos bloques es de D. Ardila y A. Henriksson
(doi:10.5281/zenodo.25566059). Catorce valores vecinos los publicó antes 9vhwud-max
(github.com/9vhwud-max/book-ramsey-certificates, 17 de diciembre de 2026) y no se reclaman aquí; ver la nota.

**Corrección (versión 2).** Quince de los 27 valores los publicó antes latenights054 (20 de diciembre de 2026,
doi:10.5281/zenodo.25462864): n = 25, 31, 32, 34, 36, 38 en la primera serie y todo n par de 18 a 34 en la segunda.
A la versión 1 se le pasó ese depósito. No los reclamamos. De los otros doce no hallamos publicación anterior.

Hubo asistencia de IA: Claude y OpenAI Codex. Licencia: CC BY 4.0.
