# Progress

## Programs

| Version | Program | Functions | Matched | Code | .data | .rodata |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 7.1 | as0 | 152 | 145 | 89.23% | 100.00% | 100.00% |
| 7.1 | as1 | 523 | 110 | 22.16% | 3.35% | 28.99% |
| 7.1 | cc | 64 | 64 | 100.00% | 100.00% | 100.00% |
| 7.1 | cfe | 431 | 108 | 29.26% | 79.35% | 48.02% |
| 7.1 | ugen | 466 | 466 | 100.00% | 100.00% | 100.00% |
| 7.1 | umerge | 66 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | uopt | 521 | 0 | 0.00% | 0.00% | 0.00% |
| 7.1 | **subtotal** | 2223 | 893 | 39.69% | 59.84% | 57.84% |
| 5.3 | as0 | 151 | 150 | 96.85% | 100.00% | 100.00% |
| 5.3 | cc | 59 | 1 | 0.01% | 72.09% | 23.73% |
| 5.3 | cfe | 432 | 0 | 0.00% | 0.00% | 0.00% |
| 5.3 | ugen | 470 | 460 | 76.26% | 100.00% | 98.19% |
| 5.3 | **subtotal** | 1112 | 611 | 29.92% | 47.65% | 36.99% |
| **all** | **all programs** | 3335 | 1504 | 36.26% | 54.99% | 49.66% |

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
| 5.3 | libmld | 355 | 0 | 0.00% | 0.00% | 0.00% |
| 5.3 | libp | 43 | 0 | 0.00% | 0.00% | 6.44% |
| 5.3 | libu | 32 | 4 | 0.36% | 98.12% | 99.80% |
| 5.3 | libxmalloc | 24 | 0 | 0.00% | 0.00% | 0.00% |
| 5.3 | **subtotal** | 474 | 4 | 0.05% | 2.20% | 5.75% |
| **all** | **all libraries** | 1689 | 113 | 11.59% | 1.91% | 6.52% |

## Total

| Scope | Functions | Matched | Code | .data | .rodata |
| --- | ---: | ---: | ---: | ---: | ---: |
| Programs | 3335 | 1504 | 36.26% | 54.99% | 49.66% |
| Libraries | 1689 | 113 | 11.59% | 1.91% | 6.52% |
| **All** | 5024 | 1617 | 30.67% | 47.99% | 42.82% |

Percentages are matched byte percentages.

Only programs with a generated disassembly (`.disasm` stamp) are included. Library rows are statically linked library code found in target objects. They are counted separately from the program that embeds them; library splits are named `library/member`.
