# Progress

## Programs

| Version | Program | Functions | Matched | Code | .data | .rodata |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 7.1 | as0 | 152 | 145 | 89.23% | 100.00% | 100.00% |
| 7.1 | as1 | 523 | 110 | 22.16% | 3.35% | 28.99% |
| 7.1 | cc | 64 | 64 | 100.00% | 100.00% | 100.00% |
| 7.1 | cfe | 431 | 110 | 29.71% | 79.24% | 47.98% |
| 7.1 | ugen | 466 | 466 | 100.00% | 100.00% | 100.00% |
| 7.1 | umerge | 66 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | uopt | 521 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | **subtotal** | 2223 | 895 | 39.78% | 59.80% | 57.83% |
| 5.3 | as0 | 151 | 150 | 96.85% | 100.00% | 100.00% |
| 5.3 | cc | 59 | 23 | 6.49% | 77.76% | 26.24% |
| 5.3 | cfe | 432 | 108 | 26.85% | 79.40% | 48.60% |
| 5.3 | ugen | 470 | 460 | 76.26% | 100.00% | 98.19% |
| 5.3 | **subtotal** | 1112 | 741 | 42.44% | 88.86% | 59.69% |
| **all** | **all programs** | 3335 | 1636 | 40.72% | 71.37% | 58.56% |

## Libraries

| Version | Library | Functions | Matched | Code | .data | .rodata |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 7.1 | libc | 1 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | libelf | 182 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | libfe | 12 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | libmdebug | 21 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | libmisc | 13 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | libmld | 709 | 7 | 0.13% | 0.00% | 0.00% |
| 7.1 | libp | 149 | 28 | 9.44% | 0.00% | 8.25% |
| 7.1 | libu | 78 | 74 | 98.58% | 98.12% | 99.77% |
| 7.1 | libxmalloc | 50 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | **subtotal** | 1215 | 109 | 16.00% | 1.80% | 6.85% |
| 5.3 | libc | 1 | 0 | 0.00% | 0.00% | 0.00% |
| 5.3 | libfe | 12 | 0 | 0.00% | 0.00% | 0.00% |
| 5.3 | libmdebug | 7 | 0 | 0.00% | 0.00% | 0.00% |
| 5.3 | libmld | 355 | 4 | 0.13% | 0.00% | 0.00% |
| 5.3 | libp | 43 | 7 | 8.17% | 0.00% | 6.44% |
| 5.3 | libu | 32 | 30 | 98.01% | 98.12% | 99.80% |
| 5.3 | libxmalloc | 24 | 0 | 0.00% | 0.00% | 0.00% |
| 5.3 | **subtotal** | 474 | 41 | 14.86% | 2.20% | 5.75% |
| **all** | **all libraries** | 1689 | 150 | 15.69% | 1.91% | 6.52% |

## Total

| Scope | Functions | Matched | Code | .data | .rodata |
| --- | ---: | ---: | ---: | ---: | ---: |
| Programs | 3335 | 1636 | 40.72% | 71.37% | 58.56% |
| Libraries | 1689 | 150 | 15.69% | 1.91% | 6.52% |
| **All** | 5024 | 1786 | 35.05% | 62.21% | 50.31% |

Percentages are matched byte percentages.

Only programs with a generated disassembly (`.disasm` stamp) are included. Library rows are statically linked library code found in target objects. They are counted separately from the program that embeds them; library splits are named `library/member`.
