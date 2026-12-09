import ManuscriptGlasbyLiteralGaussian
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for n in [
    `PoweredBinomialRatios.sourcePeakX,
    `PoweredBinomialRatios.sourcePeakY,
    `PoweredBinomialRatios.sourcePeakY_positive,
    `PoweredBinomialRatios.square_source_descent_recurrence,
    `PoweredBinomialRatios.square_source_descent_at_last,
    `PoweredBinomialRatios.sourcePeakX_last_negative,
    `PoweredBinomialRatios.square_unit_rises_at_source_peak,
    `PoweredBinomialRatios.square_unit_falls_at_source_peak,
    `PoweredBinomialRatios.square_unit_exact_peak,
    `ManuscriptGlasby.check_square_unit,
    `ManuscriptGlasby.check_square_unit_all_row_argmax] do
    let some c := env.find? n | throwError m!"Missing frozen declaration {n}"
    logInfo m!"{n} {repr c.levelParams} {repr c.type}"
