-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PauliContextualityAtlas.SpreadSplitsBase

/-!
# Exhaustive Kernel Taxonomy of All `960` Latin Spreads of `Q⁺(7,2)` (`SpreadSplitsLatin`)

Verifies all `960` Latin spreads in 5 independent 3-solid chunks (`192` spreads per chunk, low peak
memory for cloud CI) strictly in `[propext]`, then composes them algebraically via
`summarizeFamily_split5` to prove `summarizeFamily latinSolids = expectedTrialityTaxonomy`.
-/

namespace PauliContextualityAtlas.SpreadSplitsTriality

theorem latin_chunk0 :
    let t := familyIncTree latinSolids
    listSum (topBranchEval t) ((t.get 0).take 3) =
      4494119051569876364012863925426700710882215018660032 := by
  decide +kernel

theorem latin_chunk1 :
    let t := familyIncTree latinSolids
    listSum (topBranchEval t) (((t.get 0).drop 3).take 3) =
      12268200255322595287604001454780830648598723929428951232 := by
  decide +kernel

theorem latin_chunk2 :
    let t := familyIncTree latinSolids
    listSum (topBranchEval t) (((t.get 0).drop 6).take 3) =
      154278621787022119875276611395270651607194848432957391320023232 := by
  decide +kernel

theorem latin_chunk3 :
    let t := familyIncTree latinSolids
    listSum (topBranchEval t) (((t.get 0).drop 9).take 3) =
      154278627917753302704945788894085418523195331219776025445662912 := by
  decide +kernel

theorem latin_chunk4 :
    let t := familyIncTree latinSolids
    listSum (topBranchEval t) ((t.get 0).drop 12) =
      308557237436575167257627112685354615349559531054009487336734912 := by
  decide +kernel

/-- **Theorem 4B-Latin (`PRB-03`):** Exhaustive kernel taxonomy across all `960` Latin spreads of `Q⁺(7,2)`. -/
theorem latin_spreads_960_triality_taxonomy :
    summarizeFamily latinSolids = expectedTrialityTaxonomy := by
  rw [summarizeFamily_split5]
  dsimp only
  rw [latin_chunk0, latin_chunk1, latin_chunk2, latin_chunk3, latin_chunk4]
  decide +kernel

end PauliContextualityAtlas.SpreadSplitsTriality
