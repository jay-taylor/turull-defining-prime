# Turull's conjecture for ²G₂(3) and G₂(3) at p = 3

GAP code accompanying the paper

> A. Farmar and J. Taylor, *Turull's Conjecture for Finite Reductive Groups at the Defining Prime*.

It carries out the computer calculations used in Section 11 for the groups
G = ²G₂(3) and G = G₂(3) at the prime p = 3.

This code was written with Claude (Anthropic) and checked by the authors.

## Files

- `turull-tables.g`: the GAP script
- `turull-tables.log`: its output

## Usage

    gap -q turull-tables.g < /dev/null

The script needs the primitive groups library (package `primgrp`), which is
included in the standard GAP distribution. The log was produced with GAP 4.15.1.
The output does not depend on the order in which GAP lists the characters.

## What is checked

Let U be a Sylow 3-subgroup of G and B = N_G(U). The script constructs G, U and
B as permutation groups, computes their character tables, and checks that:

1. B/U is an elementary abelian 2-group.
2. U/[U,U] is elementary abelian, so every linear character λ of U satisfies
   λ³ = 1.
3. For each irreducible character χ of G or B of degree prime to 3 there is a
   linear character λ of U that occurs with multiplicity 1 in the restriction
   of χ to U and satisfies one of the following:
   - (W1) ℚ(λ) ⊆ ℚ(χ), which is condition (i) in the paper,
   - (W2) λ ≠ 1 and λ is B-conjugate to λ⁻¹, which is condition (ii).
4. The character fields over ℚ₃ of the irreducible characters of degree prime
   to 3 of G and of B agree as multisets.

The paper explains why this proves Turull's conjecture for these groups. The
script stops with an error if any check fails.

## Licence

Released under the MIT License, see `LICENSE`.
