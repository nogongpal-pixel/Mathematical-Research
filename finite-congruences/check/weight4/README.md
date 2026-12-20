# Weight-four identities at level four

This directory contains the exact finite calculation in the section
“Three weight-four relations at level four”. It uses Python 3.9 or newer
and only the standard library. From this directory run

```sh
python3 -B check.py
python3 -B combinations.py > w4cert.json
python3 -B samples.py
```

Keep assertions enabled. The recorded output of the first command is in
[checked.txt](checked.txt).

## Exact check

[relations.py](relations.py) builds integer rows from reversal, products,
partial fractions, doubling and the six components of the change-of-variable
identity. A residue label is always −pj modulo 4. This makes the same rows
valid when p is 1 or 3 modulo 4. Pairs of integers represent Gaussian
integers. The operator letters in `evaluate` are powers of the fourth root
ζ, recorded by exponents. The letter `None` represents the operator K.

[check.py](check.py) uses exact rational row additions. For each row, it
starts at the largest column under `priority` and eliminates previously
selected pivots. Multiplying the unscaled pivots gives a signed minor of the
integer input. The script checks the following absolute values.

| System | Rank | Absolute minor |
| --- | ---: | --- |
| Weight two | 16 | 180 |
| Ordinary rows | 361 | 2⁶³ · 3⁷ |
| With the six components | 365 | 2⁷⁹ · 3¹¹ |
| Ordinary rows, projected | 235 | 2⁴² · 3 |
| With the six components, projected | 238 | 2⁵³ · 3⁴ |
| Ordinary rows and the three displayed conclusions, projected | 238 | 2⁴⁶ · 3⁷ |

The projection keeps the 240 columns for doubles and triples of weight four.
The check reduces each displayed conclusion to zero in the enlarged system
and separately verifies that adjoining just these three conclusions to the
ordinary rows adds three independent projected relations.

Every listed minor is a unit for every prime greater than five. Intermediate
rational divisions are used to identify the solution over the rationals.
The integer minor guarantees that the final expressions for pivot columns
in terms of nonpivot columns reduce modulo each prime in the theorem.

## Integer certificates

[combinations.py](combinations.py) writes a JSON object to standard output.
All indices are zero based.

| Key | Content |
| --- | --- |
| `columns` | 373 column names in descending pivot priority |
| `rows` | 1,138 sparse integer input rows, including the zero rows |
| `targets` | Three sparse integer rows in theorem order, left minus right |
| `combinations` | One list of input row multipliers for each target |
| `scales` | Positive target multipliers 64, 3456, 432 |

Each sparse row lists `[column_index, coefficient]` pairs. Each combination
lists `[row_index, coefficient]` pairs. Before emitting the JSON, the script
decodes it and checks each of the 373 coordinates using integers alone.
For every target index `k` the equality is

```text
sum(a * rows[i] for [i,a] in combinations[k]) = scales[k] * targets[k].
```

The three combinations contain 218, 257 and 257 nonzero multipliers.
The scales have only the prime factors 2 and 3.

## Scope

[samples.py](samples.py) independently evaluates the increasing sums and
checks each of the 1,138 rows and each displayed conclusion at the 92 primes
from 7 through 500. This checks signs and indexing on a finite range.
The general proof uses the polynomial identity and the integer calculation.

The ranks concern the stated matrices. The calculation does not test
independence of the unreduced sums as functions of the prime or identify
the particular numerical rows omitted from Jha’s preprint.
