import ManuscriptGlasbyLiteralGaussian
import Lean.Util.FoldConsts
open Lean Elab Command
private def p (s : String) := Name.str `PoweredBinomialRatios s
private def m (s : String) := Name.str `ManuscriptGlasby s
private def deps (env : Environment) (n : Name) : List Name :=
  ((env.find? n >>= (·.value? true)).map (fun v => v.getUsedConstants.toList)).getD []
private def relevant (n : Name) : Bool :=
  (`PoweredBinomialRatios).isPrefixOf n || (`ManuscriptGlasby).isPrefixOf n ||
  n.toString.startsWith "_private."
private partial def visits (env : Environment) (needle : Name)
    (todo : List Name) (visited : NameSet) : Bool :=
  match todo with
  | [] => false
  | n :: ns =>
    if n == needle then true
    else if visited.contains n then visits env needle ns visited
    else visits env needle ((deps env n).filter relevant ++ ns) (visited.insert n)
private def check (env : Environment) (isEdge : Bool) (r target : Name)
    (value : Bool) : CommandElabM Unit := do
  let found := if isEdge then (deps env r).contains target else visits env target [r] {}
  if found != value then throwError m!"Wrong dependency answer ({isEdge} direct, expected {value}): {r} -> {target}"
  logInfo m!"{r} -> {target}: {found} (direct: {isEdge})"
run_cmd do
  let env ← getEnv
  for (r, ds) in [
    (m "check_square_unit_all_row_argmax", [m "check_square_unit"]),
    (m "check_square_unit", [p "square_unit_exact_peak"]),
    (p "square_unit_exact_peak", [p "square_unit_rises_at_source_peak", p "square_unit_falls_at_source_peak"]),
    (p "square_unit_falls_at_source_peak", [p "sourcePeakX_last_negative", p "square_source_descent_at_last",
      p "square_source_row_step", p "square_unit_adjacent_falls_iff"]),
    (p "square_source_row_step", [p "square_source_row_choose"]),
    (p "square_source_descent_at_last", [p "square_source_descent_recurrence", p "sourcePeakY_positive"]),
    (p "sourcePeakX_last_negative", [p "sourcePeakX_eval_charge", p "sourcePeakA_top_gt_q", p "sourcePeakA_nonneg"]),
    (p "sourcePeakA_top_gt_q", [p "sourcePeakA_top"]),
    (p "sourcePeakA_nonneg", [p "sourcePeakA_dominates"])] do
      for d in ds do check env true r d true
  for d in [p "sourcePeakA_succ", p "sourcePeakB_succ", p "sourcePeakA_top", p "sourcePeakA_top_next"] do
    check env false (p "sourcePeakA_dominates") d true
  for r in [m "check_square_unit_all_row_argmax", m "check_square_unit",
    p "square_unit_exact_peak", p "square_unit_falls_at_source_peak", p "sourcePeakX_last_negative"] do
      check env false r (p "square_prefix_strict_descent") false
#print axioms ManuscriptGlasby.check_square_unit
#print axioms ManuscriptGlasby.check_square_unit_all_row_argmax
