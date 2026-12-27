import NewtonI
import Lean.Util.FoldConsts

/-!
Compute a shortest path of direct local references from each revised proof
to each reachable named checkpoint. A reference can occur in a type or
a body. A checkpoint reported as OTHER is checked separately. Each path
is verified against the constants in the imported Lean environment.
-/

open Lean Elab Command

private def owned (m : Name) : Bool :=
  [`NewtonI, `CoulombR3, `ColdMeanField].any fun r => r.isPrefixOf m

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let probes := [
    `NewtonI.Specification.Review.counts,
    `NewtonI.Specification.Review.recover,
    `NewtonI.Specification.Review.from_counts,
    `NewtonI.Specification.Review.fixedLabels_iff,
    `NewtonI.Specification.Review.all_labels_iff,
    `NewtonI.Specification.Review.maxPeak_eq,
    `NewtonI.Specification.Review.statement_iff,
    `NewtonI.Specification.Review.theorem_A_revised,
    `NewtonI.Specification.Review.fixed_label_statement,
    `NewtonI.Specification.Review.p_tv_of_label_rate,
    `NewtonI.Specification.Review.p_tv_revised,
    `NewtonI.Statement.finite_observables,
    `NewtonI.theorem_A,
    `NewtonI.independent_physical_phases,
    `NewtonI.tail_events,
    `NewtonI.Statement.on_event,
    `NewtonI.Statement.fixed,
    `NewtonI.Statement.field,
    `NewtonI.Statement.continues,
    `NewtonI.Statement.potential_limit,
    `NewtonI.Statement.infCost_eq,
    `NewtonI.Conclusion.both,
    `NewtonI.Extreme.p_extreme,
    `NewtonI.Rates.p_rates,
    `NewtonI.Rates.limits_and_tv,
    `NewtonI.Run.success_iid,
    `NewtonI.Physical.SyncPin.times_and_moments,
    `NewtonI.Descent.p_aggregate,
    `NewtonI.Duo.p_cycles,
    `NewtonI.VP.Picard.Initial.lemma_window,
    `NewtonI.VP.Picard.Initial.proposition_binarytransfer,
    `NewtonI.VP.Picard.Initial.lemma_binarytube,
    `NewtonI.Graphs.theorem_B,
    `NewtonI.Graphs.theorem_C,
    `NewtonI.Physical.p_outside_closed,
    `NewtonI.Physical.p_diag_uniform_closed,
    `NewtonI.Physical.l_goodtimes,
    `NewtonI.Coordinates.p_coordinates_ordinary,
    `NewtonI.Coordinates.p_deep,
    `NewtonI.Early.l_earlydepth,
    `NewtonI.Tree.p_vol,
    `NewtonI.Predict.l_hardpredict,
    `NewtonI.Coarse.Single.p_singlechord,
    `NewtonI.Start.p_start,
    `NewtonI.Run.p_plain_iid,
    `NewtonI.Run.p_singles_iid,
    `NewtonI.Seed.p_seedprob,
    `NewtonI.Speed.p_velocitytests,
    `NewtonI.Retry.p_repeatloc,
    `NewtonI.Lag.l_lag,
    `NewtonI.Spread.p_twolarge,
    `NewtonI.Anchor.Mount.l_anchoraccurate,
    `NewtonI.Anchor.Mount.l_anchorvolume,
    `NewtonI.Near.p_nearanglecycle,
    `NewtonI.Interval.p_interval,
    `NewtonI.TwoChords.Residence.l_pairkernel,
    `NewtonI.TwoChords.Paper.lower_total,
    `NewtonI.TwoChords.Paper.upper_total,
    `NewtonI.Duo.l_intlow,
    `NewtonI.Duo.l_inthigh,
    `NewtonI.Warm.full_window,
    `NewtonI.Warm.mass,
    `NewtonI.Warm.no_axis,
    `NewtonI.Warm.variance_pos,
    `NewtonI.Warm.space_covariance,
    `NewtonI.Warm.conditional_mean,
    `NewtonI.Warm.conditional_covariance,
    `NewtonI.Warm.varying,
    `NewtonI.TwoChords.Residence.Fixed.l_pairkernel_uniform,
    `NewtonI.TwoChords.Residence.Fixed.l_pairkernel_graph,
    `NewtonI.TwoChords.lemma_3_28_improvedtwo,
    `NewtonI.VP.Picard.Tower.proposition_classical,
    `NewtonI.VP.Picard.Initial.lemma_binaryvolume,
    `NewtonI.Passage.Arc.lemma_pulse,
    `NewtonI.Physical.Trial.proposition_local,
    `NewtonI.Occupation.Curve.proposition_occupation,
    `NewtonI.Physical.Trial.lemma_weight,
    `NewtonI.Physical.Trial.lemma_secant,
    `NewtonI.Physical.Trial.lemma_mixedpulse,
    `NewtonI.Physical.Trial.lemma_repeat,
    `NewtonI.Net.Joint.lemma_poly_coarse,
    `NewtonI.Net.Selection.fine,
    `NewtonI.Net.Selection.prebulk_fine,
    `NewtonI.Probe.proposition_test,
    `NewtonI.Physical.Trial.proposition_bulk,
    `NewtonI.NewtonExtended.two_time_lintegral_le,
    `NewtonI.NewtonExtended.lemma_2_2_Wone,
    `NewtonI.NewtonExtended.lemma_2_2_WB2,
    `NewtonI.NewtonExtended.lemma_2_2_WW,
    `NewtonI.NewtonExtended.lemma_2_2_mixed,
    `NewtonI.NewtonExtended.lemma_2_3_path,
    `NewtonI.NewtonExtended.lemma_2_3_path_ge_three,
    `NewtonI.Fan.proposition_fan,
    `CoulombR3.Section2.lemma_2_8_join,
    `CoulombR3.Section2.tails_eventually,
    `NewtonI.Physical.Trial.proposition_terminal,
    `NewtonI.Physical.Trial.proposition_selection,
    `NewtonI.Physical.Trial.lemma_span,
    `NewtonI.Physical.Trial.lemma_lags,
    `NewtonI.Physical.Trial.lemma_grow,
    `NewtonI.Forest.proposition_reduce,
    `NewtonI.Physical.Trial.lemma_dressed,
    `NewtonI.Words.Route.lemma_walkshape,
    `NewtonI.Physical.Trial.lemma_walkintegral,
    `NewtonI.Physical.SyncPin.l_pinmoments,
    `NewtonI.Coordinates.coordinates_and_deep,
    `NewtonI.Slow.l_slowtransfer,
    `NewtonI.Restore.p_restore,
    `NewtonI.Restore.p_restore_uniform,
    `NewtonI.Rough.l_pack,
    `NewtonI.Rough.p_rough,
    `NewtonI.Coarse.p_usecoarse,
    `NewtonI.Count.l_treesum,
    `NewtonI.Count.l_chordfactor,
    `NewtonI.Plain.p_plain,
    `NewtonI.Singles.p_singles,
    `NewtonI.Chord.l_onechord,
    `NewtonI.VP.Picard.Initial.proposition_limits,
    `NewtonI.VP.Picard.Initial.proposition_tv,
    `NewtonI.Specification.verified,
    `NewtonI.Rates.label_rate,
    `NewtonI.Extreme.estimates,
    `NewtonI.Physical.p_outside_selected_real_labels,
    `NewtonI.Physical.p_outside_deep_real_labels,
    `NewtonI.Physical.p_diag_selected_path,
    `NewtonI.Physical.p_diag_selected_joint,
    `NewtonI.Physical.p_diag_deep,
    `NewtonI.Descent.aggregate_bound,
    `NewtonI.Seed.p_seedprob_on,
    `NewtonI.Physical.pin_gap,
    `NewtonI.Physical.PinLedger.build_plan,
    `NewtonI.Physical.PinLedger.record,
    `NewtonI.Physical.PinLedger.book_exists,
    `NewtonI.Physical.PinLedger.plan_moves,
    `NewtonI.Physical.PinLedger.plan_windows,
    `NewtonI.Physical.PinLedger.books_eventual,
    `NewtonI.Physical.SyncPin.read_mid,
    `NewtonI.Physical.SyncPin.read_time,
    `NewtonI.Physical.SyncPin.read_traverse,
    `NewtonI.Physical.PinLedger.l_goodtimes_list]
  for root in [`NewtonI.Specification.Review.theorem_A_revised,
      `NewtonI.Specification.Review.p_tv_revised] do
    let mut visited : NameSet := {}
    let mut prev : Std.HashMap Name Name := {}
    let mut queue := #[root]
    let mut index := 0
    while index < queue.size do
      let n := queue[index]!
      index := index + 1
      if visited.contains n then continue
      let some ci := env.find? n | continue
      let some i := env.getModuleIdxFor? n | continue
      unless owned env.allImportedModuleNames[i.toNat]! do continue
      visited := visited.insert n
      for k in ci.getUsedConstantsAsSet.toArray.qsort Name.lt do
        if !visited.contains k && !prev.contains k then
          queue := queue.push k
          prev := prev.insert k n
    for n in probes do
      let some (.thmInfo _) := env.find? n | throwError "not a theorem {n}"
      let some i := env.getModuleIdxFor? n | throwError "missing module {n}"
      let m := env.allImportedModuleNames[i.toNat]!
      if visited.contains n then
        let mut k := n
        let mut names := [n]
        while k != root do
          let some p := prev[k]? | throwError "missing predecessor {k}"
          let some ci := env.find? p | throwError "missing predecessor declaration {p}"
          unless ci.getUsedConstantsAsSet.contains k do throwError "bad edge {p} {k}"
          names := p :: names
          k := p
        let s := String.intercalate " → " (names.map toString)
        logInfo m!"ROUTE\t{root}\t{n}\t{m}\t{s}"
      else logInfo m!"OTHER\t{root}\t{n}\t{m}\t-"
    logInfo m!"TOTAL {root} {visited.toArray.size} {probes.length}"
