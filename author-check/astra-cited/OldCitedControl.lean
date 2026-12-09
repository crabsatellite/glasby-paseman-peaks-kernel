import ManuscriptGlasbyLiteralGaussian
import Lean.Util.FoldConsts
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for n in [`PoweredBinomialRatios.sourcePeakX_last_negative,
    `PoweredBinomialRatios.square_unit_falls_at_source_peak] do
    let some val := env.find? n >>= (·.value? true) | throwError m!"missing {n}"
    let cs := val.getUsedConstants
    let old := `PoweredBinomialRatios.square_prefix_strict_descent
    unless cs.contains old do throwError m!"negative control did not find old direct proof: {n}"
    logInfo m!"BASELINE {n} directly uses {old}"
