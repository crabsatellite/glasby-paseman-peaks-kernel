import PeakLocalization
import Lean.Util.FoldConsts
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let name := `PoweredBinomialRatios.peaks_eventually_localized
  let some body := env.find? name >>= (·.value? true) | throwError "no localization proof body"
  let uses := body.getUsedConstants
  for dep in [`ManuscriptGlasby.check_unshifted_competitor,
      `ManuscriptGlasby.check_unshifted_nearest_exists,
      `PoweredBinomialRatios.paper_ratio_global_off_peak,
      `PoweredBinomialRatios.ratio_polynomial_competitor] do
    logInfo m!"{name} => {dep}: {uses.contains dep}"
