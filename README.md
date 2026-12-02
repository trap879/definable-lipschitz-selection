# DefinableSelector

A Lean 4 / Mathlib formalization of two results on definable Lipschitz selection for convex-valued maps:

1. **An answer to a question of Aschenbrenner and Thamrongthanyalak** (*Whitney's extension problem in o-minimal structures*, Rev. Mat. Iberoam. 35 (2019), remark after Corollary 4.4). Every definable map that is Lipschitz for the Hausdorff metric, into the nonempty closed bounded convex definable subsets of R^m, has a definable Lipschitz selection. The selector is an explicit recursion through central coordinate sections, with constant at most 5·7^(m−1) for the maximum norm when θ = 2/3. Its membership and Lipschitz properties are proved over an arbitrary ordered field, for any class of sets satisfying two axioms (attained coordinate extrema, closure under projected coordinate sections). These axioms are proved for the closed bounded convex definable sets of every definably complete expansion of an ordered field, so the result holds there and in particular in every o-minimal expansion.
2. **A definable selector with polynomial constant** at most 10^19·m^21. It is definable in every expansion of the real field. It transfers, with constant 10^19·m^22 for the maximum norm, to semialgebraic families indexed by all of R^p over every real closed field.

The development also contains a formal proof of Tarski's quantifier elimination for real closed fields.

## How this was made

The mathematics, the Lean code and the accompanying papers were produced by AI systems: Claude (Anthropic), GPT models (OpenAI) and Gemini (Google). They worked under the direction of Dilan Pocesta, who is not a specialist in this area. Lean checks the theorems. A human expert has not reviewed whether the formal statements match the intended mathematics. Corrections and comments are welcome as issues.

## Build and check

Toolchain `leanprover/lean4:v4.16.0`, Mathlib `v4.16.0`. The development has 98 files and about 49,000 lines.

```sh
lake exe cache get
lake build
lake env lean DefinableSelector/VerifyAxioms.lean       # prints the axioms of 536 declarations
lake env lean DefinableSelector/VerifySteinerFree.lean  # the polynomial selector uses no integral
```

Every audited declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. No declaration uses `sorry`. The audit includes every theorem cited in the two papers.

## Conventions in the statements

- All names below are in the namespace `DefinableSelector`.
- Hausdorff bounds are relations, not numbers: `OMinimal.HausdorffLeR S T δ` says that every point of `S` lies within `δ` of a point of `T` and conversely. Over a general ordered field the Hausdorff distance need not exist as an element of the field.
- Distances over a general ordered field use the maximum norm (`OMinimal.infDistR`). Closedness (`OMinimal.DefComplete.IsClosedR`) and boundedness (`OMinimal.DefComplete.IsBddR`) are stated coordinatewise for the order topology.
- The family theorems (`OMinimal.DefComplete.theorem_2_1_definablyComplete`, `…theorem_2_1_oMinimal`, `…theorem_2_1_rcf`) take families indexed by all of R^p, with the hypothesis `HausdorffLeR (K x) (K y) (Lc * ρ x y)` for an arbitrary function `ρ ≥ 0`. A family on a definable subset X is covered by setting the fibres to {0} outside X and choosing `ρ` suitably off X × X.
- These three theorems state that a selection exists. Their proofs use the explicit selector `OMinimal.selectorR`, and `RealDefinability.theorem_2_1_field_definable` states the result for `selectorR` itself.
- In the class `OMinimal.DefinableSectionCompactness`, the admissible predicate must hold for every projected coordinate section, empty or not. The closed bounded convex definable sets of a definably complete structure, and the compact convex subsets of ℝ^m, satisfy this.
- The transfer theorem `QselTransfer.qsel_rcf` is stated for families indexed by all of R^p. The version for families on a semialgebraic domain follows by the same argument but is not formalized.

## Main declarations

| Statement | Declaration |
|---|---|
| Membership and Lipschitz bound over an arbitrary ordered field, for a class satisfying the two axioms | `OMinimal.selectorR_mem`, `OMinimal.selectorR_lipschitz`, class `OMinimal.DefinableSectionCompactness` |
| Parts (i)–(iii) for the explicit selector along definable families, over an arbitrary ordered field | `RealDefinability.theorem_2_1_field_definable` |
| The selector selects a point, over ℝ^m | `selector_mem` |
| Lipschitz bound `C_m(θ)` | `selector_lipschitz` |
| `C_m(2/3) ≤ 5·7^(m−1)`, `C_m(1/2) ≤ 3·9^(m−1)` | `C_rec_twothirds_le`, `C_rec_half_le` |
| Euclidean constant `√m·C_m(θ)` | `selector_euclidean_lipschitz` |
| Definability in every expansion of the real field | `RealDefinability.theorem_2_1_real_definable`, `RealDefinability.selector_graph_definable` |
| The two axioms in definably complete expansions of ordered fields | `OMinimal.DefComplete.dcSectionCompactness` |
| Every definably complete expansion of an ordered field | `OMinimal.DefComplete.theorem_2_1_definablyComplete` |
| Every o-minimal expansion of an ordered field | `OMinimal.DefComplete.theorem_2_1_oMinimal` |
| Tarski's quantifier elimination; real closed fields are o-minimal | `Tarski.tarski_qe`, `Tarski.isOMinimal_rcf` |
| Semialgebraic families over every real closed field | `OMinimal.DefComplete.theorem_2_1_rcf` |
| Polynomial selector, constant ≤ 10^19·m^21 | `DesignSelector.steinerFree_selector`, `DesignSelector.Cpoly_le` |
| The polynomial selector is definable | `QselDefinable.steinerFree_selector_definable` |
| Polynomial selector over every real closed field | `QselTransfer.qsel_rcf` |

## Names left over from working drafts

The proofs are published exactly as they were checked, so some comments and names refer to working drafts:

- `DEFINABLE_HAUSDORFF_LIPSCHITZ_SELECTION_r02.md`, "the `r02` selector" and `r02_…` names mean the coordinate-section selector of result 1.
- "Theorem 2.1" is the main theorem of result 1.
- "The program note" and its numbered sections and appendices mean the working notes behind result 2.
- `Finite_Definable_Convex_Selectors_r03.pdf` is an unreleased draft.

The following side results are not used by either main result:

- `Obstructions.lean` and `Phase3Obstructions.lean`: lower bounds and counterexamples.
- `PlanarAndDeep.lean`: a planar selector with constant tending to 4/π.
- The frame-aligned modules (`FrameAlignedSetup`, `FrameAlignedTheorem4`): a selector with constant 27√m + 6 on bodies aligned with a fixed frame.

## License

Apache License 2.0, the same license as Mathlib.
