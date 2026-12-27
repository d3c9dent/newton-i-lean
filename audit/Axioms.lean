import NewtonI
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check all three libraries, including auxiliary declarations and private lemmas.
The test uses the owning module, so it does not depend on namespace conventions. -/

open Lean Elab Command

private def owned (m : Name) : Bool :=
  [`NewtonI, `CoulombR3, `ColdMeanField].any fun r => r.isPrefixOf m

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut axioms : NameSet := {}
  let mut skipped := 0
  let mut count := 0
  let mut theorems := 0
  let modules := env.allImportedModuleNames.filter owned
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[i.toNat]!
    unless owned m do continue
    count := count + 1
    declarations := declarations.insert n ci
    if ci matches .axiomInfo _ then throwError "local axiom {n}"
    if ci matches .thmInfo _ then theorems := theorems + 1
    if ci.isUnsafe || ci.isPartial then
      unless (ci.isPartial && n.toString.endsWith "._unsafe_rec") ||
          (ci.isUnsafe && n.toString.endsWith ".ctorIdx._impl") do
        throwError "unrecognized execution helper {n}"
      skipped := skipped + 1
      if ci matches .thmInfo _ then throwError "non-replayable theorem {n}"
      logInfo m!"HELPER {m} {n} unsafe={ci.isUnsafe} partial={ci.isPartial}"
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do throwError "{n} in {m} uses {ax}"
      axioms := axioms.insert ax
  for n in modules.qsort Name.lt do logInfo m!"MODULE {n}"
  logInfo m!"AUDIT modules={modules.size} declarations={count} theorems={theorems} helpers={skipped}"
  logInfo m!"AXIOMS {axioms.toArray.qsort Name.lt}"
  -- Only the two statement modules may contribute to the revised targets.
  let common := [`NewtonI.Specification.vectorField, `NewtonI.Specification.FiniteObservables,
    `NewtonI.Specification.timeTV, `NewtonI.Specification.observed,
    `NewtonI.Specification.productLaw]
  let revised := [`NewtonI.Specification.Review.FixedLimits, `NewtonI.Specification.paths]
  let specs := [
    ("SPEC", `NewtonI.Specification.TheoremA,
      [`NewtonI.Specification.wCost, `NewtonI.Specification.trajectories]),
    ("REVISED_SPEC", `NewtonI.Specification.Review.TheoremA_revised,
      [`NewtonI.Specification.wCost, `NewtonI.Specification.Review.maxPeak,
       `NewtonI.Specification.Review.FixedLabels] ++ revised),
    ("TV_SPEC", `NewtonI.Specification.Review.PropositionTV,
      [`NewtonI.Specification.Review.TVConclusion] ++ revised)]
  for (label, root, needed) in specs do
    let mut specNames : NameSet := {}
    let mut pending := #[root]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if specNames.contains n then continue
      let some ci := declarations[n]? | continue
      let some i := env.getModuleIdxFor? n | throwError "missing module for {n}"
      let m := env.allImportedModuleNames[i.toNat]!
      unless m == `NewtonI.Specification || (label != "SPEC" && m == `NewtonI.RevisedStatement) do
        throwError "Target {root} uses project code outside its statement modules at {n}"
      specNames := specNames.insert n
      for k in ci.getUsedConstantsAsSet do
        if !specNames.contains k then pending := pending.push k
    for n in common ++ needed do
      unless specNames.contains n do throwError "Incomplete target {root}, missing {n}"
    if label != "SPEC" then
      for n in [`NewtonI.Specification.trajectories, `NewtonI.Specification.probabilityOfError] do
        if specNames.contains n then throwError "Unexpected padded sequence in {root}"
    logInfo m!"{label} declarations={specNames.toArray.size} other_local_modules=0"
  for (target, arity) in [(`NewtonI.theorem_A, 7), (`NewtonI.independent_physical_phases, 5),
      (`NewtonI.Specification.verified, 0), (`NewtonI.Specification.Review.theorem_A_revised, 0),
      (`NewtonI.Specification.Review.p_tv_revised, 0)] do
    let some (.thmInfo th) := declarations[target]? | throwError "expected theorem {target}"
    unless th.type.getForallArity == arity do
      throwError "{target} has unexpected arity {th.type.getForallArity}"
    let mut visited : NameSet := {}
    let mut ownerMods : NameSet := {}
    let mut queue := #[target]
    while !queue.isEmpty do
      let n := queue.back!
      queue := queue.pop
      if visited.contains n then continue
      let some ci := declarations[n]? | continue
      if ci.isUnsafe || ci.isPartial then throwError "non-replayable reference {n} from {target}"
      visited := visited.insert n
      let some i := env.getModuleIdxFor? n | throwError "missing module for {n}"
      ownerMods := ownerMods.insert env.allImportedModuleNames[i.toNat]!
      for k in ci.getUsedConstantsAsSet do
        if !visited.contains k then queue := queue.push k
    logInfo m!"TRACE {target} declarations={visited.toArray.size} modules={ownerMods.toArray.size} skipped=0"
    if target == `NewtonI.Specification.Review.p_tv_revised then
      unless th.type.isConstOf `NewtonI.Specification.Review.PropositionTV do
        throwError "Unexpected statement of the total variation proposition"
      for n in [`NewtonI.Rates.label_rate, `NewtonI.VP.Picard.Initial.proposition_tv,
          `NewtonI.Specification.Review.p_tv_of_label_rate, `NewtonI.Specification.Review.recover,
          `NewtonI.Statement.fixed, `NewtonI.Specification.fixed_paths,
          `NewtonI.Statement.timeTV_eq, `NewtonI.Specification.time_eq] do
        unless visited.contains n do throwError "Missing total variation dependency {n}"
      if visited.contains `NewtonI.theorem_A then throwError "Unexpected use of Theorem A"
      continue
    if target == `NewtonI.Specification.Review.theorem_A_revised then
      unless th.type.isConstOf `NewtonI.Specification.Review.TheoremA_revised do
        throwError "Unexpected statement of the revised theorem"
      for n in [`NewtonI.Specification.verified, `NewtonI.Specification.Review.statement_iff,
          `NewtonI.Specification.Review.fixedLabels_iff, `NewtonI.Specification.Review.counts,
          `NewtonI.Specification.Review.from_counts, `NewtonI.Specification.Review.maxPeak_eq] do
        unless visited.contains n do throwError "Missing revised theorem dependency {n}"
    let required := [
      `NewtonI.theorem_A,
      `NewtonI.Conclusion.both,
      `NewtonI.Run.success_iid,
      `NewtonI.Rates.p_rates,
      `NewtonI.Rates.label_rate,
      `NewtonI.Rates.limits_and_tv,
      `NewtonI.Extreme.estimates,
      `NewtonI.Extreme.p_extreme,
      `NewtonI.VP.Picard.Initial.proposition_tv,
      `NewtonI.VP.Picard.Initial.proposition_limits,
      `NewtonI.Physical.p_outside_selected_real_labels,
      `NewtonI.Physical.p_outside_deep_real_labels,
      `NewtonI.Physical.p_diag_selected_path,
      `NewtonI.Physical.p_diag_selected_joint,
      `NewtonI.Physical.p_diag_deep,
      `NewtonI.Physical.SyncPin.l_pinmoments,
      `NewtonI.Coordinates.p_coordinates_ordinary,
      `NewtonI.Descent.aggregate_bound,
      `NewtonI.Early.l_earlydepth,
      `NewtonI.Predict.l_hardpredict,
      `NewtonI.Plain.p_plain,
      `NewtonI.Run.p_singles_iid,
      `NewtonI.Seed.p_seedprob_on,
      `NewtonI.Speed.p_velocitytests,
      `NewtonI.Retry.p_repeatloc,
      `NewtonI.Lag.l_lag,
      `NewtonI.Spread.p_twolarge,
      `NewtonI.Anchor.Mount.l_anchoraccurate,
      `NewtonI.Anchor.Mount.l_anchorvolume,
      `NewtonI.Near.p_nearanglecycle,
      `NewtonI.Interval.p_interval,
      `NewtonI.TwoChords.Residence.l_pairkernel,
      `NewtonI.Duo.l_intlow,
      `NewtonI.Duo.l_inthigh,
      `NewtonI.Duo.p_cycles,
      `NewtonI.Physical.pin_gap,
      `NewtonI.Physical.PinLedger.build_plan,
      `NewtonI.Physical.PinLedger.record,
      `NewtonI.Physical.PinLedger.book_exists,
      `NewtonI.Physical.PinLedger.plan_moves,
      `NewtonI.Physical.PinLedger.plan_windows,
      `NewtonI.Physical.PinLedger.books_eventual,
      `NewtonI.Physical.SyncPin.read_mid,
      `NewtonI.Physical.SyncPin.read_time,
      `NewtonI.Physical.SyncPin.read_traverse]
    for n in required do
      unless visited.contains n do throwError "missing dependency {n} of {target}"
    if target == `NewtonI.Specification.verified then
      unless th.type.isConstOf `NewtonI.Specification.TheoremA do
        throwError "Unexpected specification"
      for n in [`NewtonI.independent_physical_phases, `NewtonI.Specification.physical,
          `NewtonI.Specification.cost_eq, `NewtonI.Specification.fixed_paths, `NewtonI.tail_events] do
        unless visited.contains n do throwError "missing specification link {n}"
    if target == `NewtonI.independent_physical_phases then
      for n in [`NewtonI.Statement.continuum, `NewtonI.Statement.finite_observables,
          `NewtonI.Statement.fixed,
          `NewtonI.Statement.on_event, `NewtonI.Statement.infCost_eq,
          `NewtonI.Statement.potential_limit, `NewtonI.Statement.continues] do
        unless visited.contains n do throwError "missing link to the equations or observables {n}"
      for n in required do logInfo m!"REFERENCE {n}"
