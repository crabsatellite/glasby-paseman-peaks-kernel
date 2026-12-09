import ManuscriptGlasbyComparison
import ManuscriptGlasbyWeakLaw
import Lean.Util.FoldConsts

/- This command inspects compiled theorem *values* (not imports or statement
types) for exact named proof paths. It supplies evidence only: none of the
paper declarations imports this file. -/
open Lean Elab Command

private def inProject (n : Name) : Bool :=
  (`PoweredBinomialRatios).isPrefixOf n || (`ManuscriptGlasby).isPrefixOf n

private partial def inspectProofPath (env : Environment) (target : Name)
    (todo : List (Name × List Name)) (seen : NameSet) : Option (List Name) :=
  match todo with
  | [] => none
  | (current, parents) :: rest =>
    if current == target then some (current :: parents).reverse
    else if seen.contains current then inspectProofPath env target rest seen
    else
      let direct := ((env.find? current >>= (·.value? true)).map
        (fun v => v.getUsedConstants.toList.filter inProject)).getD []
      inspectProofPath env target
        (rest ++ direct.map (fun n => (n, current :: parents))) (seen.insert current)

private def requirePath (env : Environment) (root target : Name) : CommandElabM (List Name) := do
  unless (env.find? root).isSome do throwError m!"Missing root: {root}"
  let some names := inspectProofPath env target [(root, [])] {} |
    throwError m!"Missing proof path: {root} -> {target}"
  return names

private def printPath (names : List Name) : CommandElabM Unit :=
  logInfo (String.intercalate " -> " (names.map toString))

run_cmd do
  let env ← getEnv
  if (env.find? `PoweredBinomialRatios.ratio_polynomial_competitor).isSome then
    throwError "Obsolete competitor remains in the proof environment."
  let roots := [
    `PoweredBinomialRatios.peaks_eventually_localized,
    `PoweredBinomialRatios.paperMaximum_leading,
    `PoweredBinomialRatios.paperMaximum_lattice,
    `PoweredBinomialRatios.all_peak_half_grid,
    `ManuscriptGlasby.check_cited_maximum,
    `ManuscriptGlasby.check_all_maximizing_sequences]
  for root in roots do
    for endpoint in [
      `ManuscriptGlasby.check_unshifted_nearest_exists,
      `ManuscriptGlasby.check_unshifted_competitor,
      `PoweredBinomialRatios.paper_ratio_global_bound] do
      printPath (← requirePath env root endpoint)
    let locality := `PoweredBinomialRatios.peaks_eventually_localized
    let nearest := `ManuscriptGlasby.check_unshifted_competitor
    let master := `PoweredBinomialRatios.master_ratio_expansion
    let p ← requirePath env root locality
    let q ← requirePath env locality nearest
    let r ← requirePath env nearest master
    printPath (p ++ q.drop 1 ++ r.drop 1)
