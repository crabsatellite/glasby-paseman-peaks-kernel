import ManuscriptGlasbyWeakLaw
import ManuscriptGlasbyLiteralPeakConsequences
import Lean.Util.FoldConsts

/- A regression checker, not a theorem or an axiom. Every edge here must be
   DIRECT in the compiled parent value. Neither imports nor mere reachability
   from some other maximum-theorem conjunct suffice. -/
open Lean Elab Command
private def p (s : String) := Name.str `PoweredBinomialRatios s
private def m (s : String) := Name.str `ManuscriptGlasby s
private def edge (env : Environment) (root dep : Name) : CommandElabM Unit := do
  let some body := env.find? root >>= (·.value? true) | throwError m!"Missing proof body: {root}"
  unless body.getUsedConstants.contains dep do throwError m!"Missing DIRECT edge: {root} => {dep}"
  logInfo m!"DIRECT {root} => {dep}"

run_cmd do
  let env ← getEnv
  if (env.find? (p "ratio_polynomial_competitor")).isSome then throwError "obsolete competitor is available"
  for (r, ds) in [
    (m "check_cited_maximum", [p "paperMaximum_leading", p "all_peak_half_grid"]),
    (m "check_all_maximizing_sequences", [p "peaks_eventually_localized"]),
    (p "paperMaximum_leading", [p "global_peak_leading_expansion", p "paperMaximum_at_peak"]),
    (p "paperMaximum_lattice", [p "global_peak_lattice_expansion", p "paperMaximum_at_peak"]),
    (p "global_peak_leading_expansion", [p "global_peak_lattice_expansion"]),
    (p "global_peak_lattice_expansion", [p "all_peak_shifts_bounded", p "peak_and_neighbors_local", p "peak_grid_competitor"]),
    (p "all_peak_half_grid", [p "all_peak_shifts_bounded",p "local_adjacent_bounded_shift"]),
    (p "all_peak_shifts_bounded", [p "peak_and_neighbors_local",p "adjacent_log_expansion"]),
    (p "peak_and_neighbors_local", [p "peaks_eventually_localized"]),
    (p "peaks_eventually_localized", [m "check_unshifted_nearest_exists",p "peakRound_half",m "check_unshifted_competitor",p "paper_ratio_global_off_peak"]),
    (m "check_unshifted_nearest_exists",[p "peakRound_min"]),
    (m "check_unshifted_competitor", [p "bounded_shift_value"]),
    (p "bounded_shift_value", [p "bounded_shift_log_value"]),
    (p "bounded_shift_log_value", [p "log_master_expansion"]),
    (p "log_master_expansion",[p "master_ratio_expansion"]),
    (p "paper_ratio_global_off_peak", [p "paper_ratio_global_bound",p "paperRate_below_gap",p "paperRate_ge_cutoff"]),
    (p "paperRate_below_gap", [p "paperRate_le_cutoff"]),
    (m "check_closed_off_peak_total", [m "check_closed_off_peak"]),
    (m "check_closed_off_peak", [p "paper_ratio_global_off_peak"])
    ] do
    for d in ds do edge env r d
