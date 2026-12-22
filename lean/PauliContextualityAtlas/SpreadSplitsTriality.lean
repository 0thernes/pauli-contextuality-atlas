-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PauliContextualityAtlas.SpreadSplitsBase
import PauliContextualityAtlas.SpreadSplitsLatin
import PauliContextualityAtlas.SpreadSplitsGreek

/-!
# Complete `960 + 960` Spread Balanced `2 + 2` Split Taxonomy & `D₄`-Triality Preservation (`SpreadSplitsTriality`)

Zero-Mathlib, zero-`Classical.choice`, zero-`native_decide` pure-kernel resolution of **Open Problem `PRB-03`**
(and **Blindspot `BLD-07` / Bridge `BRG-04`**), combining the parallel 5-chunk Latin and Greek
exhaustive kernel certificates (`SpreadSplitsBase`, `SpreadSplitsLatin`, `SpreadSplitsGreek`) into
`spreads_960_plus_960_triality_taxonomy` strictly in `[propext]` only.
-/

namespace PauliContextualityAtlas.SpreadSplitsTriality

/-- **Theorem 4B (`PRB-03` Complete `960 + 960` Spread Balanced `2 + 2` Split Taxonomy & `D₄`-Triality Preservation):**
    Proves inside Lean 4's kernel (zero Mathlib, zero `Classical.choice`, zero `native_decide`) that
    BOTH all `960` Latin spreads AND all `960` Greek spreads of `Q⁺(7,2)` obey:
    - Exact Affine Law `(2p, 9 - 3p, p)` (`p ∈ {0,1,2,3}`, `0` exceptions) in `72 : 216 : 648 : 1944 = 1 : 3 : 9 : 27`;
    - Exact `D₄`-Triality Preservation of the Zero-Two Gap **`[760, 192, 0, 8]`**;
    - Exact `8`-class triple-sorted signature distribution `(8, 192, 272, 288, 120, 48, 8, 24)`. -/
theorem spreads_960_plus_960_triality_taxonomy :
    summarizeFamily latinSolids = expectedTrialityTaxonomy ∧
    summarizeFamily greekSolids = expectedTrialityTaxonomy :=
  ⟨latin_spreads_960_triality_taxonomy, greek_spreads_960_triality_taxonomy⟩

end PauliContextualityAtlas.SpreadSplitsTriality
