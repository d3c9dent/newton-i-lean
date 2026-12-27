import NewtonI

/-! Inspect the complete hypotheses and the quantitative definitions of all five
main entry points. Every named mathematical checkpoint below is axiom-checked.
The companion traversal reports which exact declarations occur in the
proof and distinguishes them from alternative formulations. -/

#check @NewtonI.theorem_A
#check @NewtonI.independent_physical_phases
#print NewtonI.VP.Picard.Initial
#print NewtonI.Statement.window
#print NewtonI.Statement.sample
#print NewtonI.Statement.Continuum
#print NewtonI.Statement.FiniteObservables
#check @NewtonI.Statement.finite_observables
#print axioms NewtonI.Statement.finite_observables
#print NewtonI.Statement.force
#print NewtonI.Statement.ρ
#print NewtonI.Statement.OneSample
#print NewtonI.Statement.motion
#print NewtonI.Statement.labelError
#print NewtonI.Statement.atoms
#print NewtonI.Statement.scale
#print NewtonI.Statement.quadratic
#print NewtonI.Statement.infCost
#print NewtonI.Transport.Joint
#print NewtonI.Statement.kinN
#print NewtonI.Statement.potN
#print NewtonI.Statement.kinLimit
#print NewtonI.Statement.potLimit
#print NewtonI.Extreme.gaps
#print NewtonI.Extreme.speeds
#print NewtonI.Extreme.pmin
#print NewtonI.Extreme.vmax
#print NewtonI.Statement.timeTV
#print NewtonI.tv
#print NewtonI.Statement.observed
#print NewtonI.Statement.liveProduct
#print NewtonI.Statement.FixedPaths
#print NewtonI.Statement.pathError
#print NewtonI.Particles.lifetime
#print NewtonI.Particles.domain
#print NewtonI.Particles.Regular
#print NewtonI.Particles.acc
#print CoulombR3.Section1.coulombK
#print NewtonI.SymmetricEvent

#print axioms NewtonI.theorem_A
#print axioms NewtonI.independent_physical_phases
#check @NewtonI.tail_events
#print axioms NewtonI.tail_events
#check @NewtonI.Statement.on_event
#print axioms NewtonI.Statement.on_event
#check @NewtonI.Statement.fixed
#print axioms NewtonI.Statement.fixed
#check @NewtonI.Statement.field
#print axioms NewtonI.Statement.field
#check @NewtonI.Statement.continues
#print axioms NewtonI.Statement.continues
#check @NewtonI.Statement.potential_limit
#print axioms NewtonI.Statement.potential_limit
#check @NewtonI.Statement.infCost_eq
#print axioms NewtonI.Statement.infCost_eq
#check @NewtonI.Conclusion.both
#print axioms NewtonI.Conclusion.both
#check @NewtonI.Extreme.p_extreme
#print axioms NewtonI.Extreme.p_extreme
#check @NewtonI.Rates.p_rates
#print axioms NewtonI.Rates.p_rates
#check @NewtonI.Rates.limits_and_tv
#print axioms NewtonI.Rates.limits_and_tv
#check @NewtonI.Run.success_iid
#print axioms NewtonI.Run.success_iid
#check @NewtonI.Physical.SyncPin.times_and_moments
#print axioms NewtonI.Physical.SyncPin.times_and_moments
#check @NewtonI.Descent.p_aggregate
#print axioms NewtonI.Descent.p_aggregate
#check @NewtonI.Duo.p_cycles
#print axioms NewtonI.Duo.p_cycles
#check @NewtonI.VP.Picard.Initial.lemma_window
#print axioms NewtonI.VP.Picard.Initial.lemma_window
#check @NewtonI.VP.Picard.Initial.proposition_binarytransfer
#print axioms NewtonI.VP.Picard.Initial.proposition_binarytransfer
#check @NewtonI.VP.Picard.Initial.lemma_binarytube
#print axioms NewtonI.VP.Picard.Initial.lemma_binarytube
#check @NewtonI.Graphs.theorem_B
#print axioms NewtonI.Graphs.theorem_B
#check @NewtonI.Graphs.theorem_C
#print axioms NewtonI.Graphs.theorem_C
#check @NewtonI.Physical.p_outside_closed
#print axioms NewtonI.Physical.p_outside_closed
#check @NewtonI.Physical.p_diag_uniform_closed
#print axioms NewtonI.Physical.p_diag_uniform_closed
#check @NewtonI.Physical.l_goodtimes
#print axioms NewtonI.Physical.l_goodtimes
#check @NewtonI.Coordinates.p_coordinates_ordinary
#print axioms NewtonI.Coordinates.p_coordinates_ordinary
#check @NewtonI.Coordinates.p_deep
#print axioms NewtonI.Coordinates.p_deep
#check @NewtonI.Early.l_earlydepth
#print axioms NewtonI.Early.l_earlydepth
#check @NewtonI.Tree.p_vol
#print axioms NewtonI.Tree.p_vol
#check @NewtonI.Predict.l_hardpredict
#print axioms NewtonI.Predict.l_hardpredict
#check @NewtonI.Coarse.Single.p_singlechord
#print axioms NewtonI.Coarse.Single.p_singlechord
#check @NewtonI.Start.p_start
#print axioms NewtonI.Start.p_start
#check @NewtonI.Run.p_plain_iid
#print axioms NewtonI.Run.p_plain_iid
#check @NewtonI.Run.p_singles_iid
#print axioms NewtonI.Run.p_singles_iid
#check @NewtonI.Seed.p_seedprob
#print axioms NewtonI.Seed.p_seedprob
#check @NewtonI.Speed.p_velocitytests
#print axioms NewtonI.Speed.p_velocitytests
#check @NewtonI.Retry.p_repeatloc
#print axioms NewtonI.Retry.p_repeatloc
#check @NewtonI.Lag.l_lag
#print axioms NewtonI.Lag.l_lag
#check @NewtonI.Spread.p_twolarge
#print axioms NewtonI.Spread.p_twolarge
#check @NewtonI.Anchor.Mount.l_anchoraccurate
#print axioms NewtonI.Anchor.Mount.l_anchoraccurate
#check @NewtonI.Anchor.Mount.l_anchorvolume
#print axioms NewtonI.Anchor.Mount.l_anchorvolume
#check @NewtonI.Near.p_nearanglecycle
#print axioms NewtonI.Near.p_nearanglecycle
#check @NewtonI.Interval.p_interval
#print axioms NewtonI.Interval.p_interval
#check @NewtonI.TwoChords.Residence.l_pairkernel
#print axioms NewtonI.TwoChords.Residence.l_pairkernel
#check @NewtonI.TwoChords.Paper.lower_total
#print axioms NewtonI.TwoChords.Paper.lower_total
#check @NewtonI.TwoChords.Paper.upper_total
#print axioms NewtonI.TwoChords.Paper.upper_total
#check @NewtonI.Duo.l_intlow
#print axioms NewtonI.Duo.l_intlow
#check @NewtonI.Duo.l_inthigh
#print axioms NewtonI.Duo.l_inthigh

#check @NewtonI.Warm.full_window
#print NewtonI.Warm.datum
#print NewtonI.Warm.space
#print NewtonI.Warm.velocity
#print NewtonI.Warm.flow
#check @NewtonI.Warm.flow_components
#check @NewtonI.Warm.profile
#check @NewtonI.Warm.conditional
#check @NewtonI.Warm.space_covariance
#check @NewtonI.Warm.conditional_covariance
#check @NewtonI.Warm.no_axis
#check @NewtonI.TwoChords.Residence.Fixed.l_pairkernel_graph
#print NewtonI.TwoChords.Residence.Fixed.Estimate
#print axioms NewtonI.Warm.full_window
#check @NewtonI.Warm.mass
#print axioms NewtonI.Warm.mass
#print axioms NewtonI.Warm.no_axis
#check @NewtonI.Warm.variance_pos
#print axioms NewtonI.Warm.variance_pos
#print axioms NewtonI.Warm.space_covariance
#check @NewtonI.Warm.conditional_mean
#print axioms NewtonI.Warm.conditional_mean
#print axioms NewtonI.Warm.conditional_covariance
#check @NewtonI.Warm.varying
#print axioms NewtonI.Warm.varying
#check @NewtonI.TwoChords.Residence.Fixed.l_pairkernel_uniform
#print axioms NewtonI.TwoChords.Residence.Fixed.l_pairkernel_uniform
#print axioms NewtonI.TwoChords.Residence.Fixed.l_pairkernel_graph
#check @NewtonI.TwoChords.lemma_3_28_improvedtwo
#print axioms NewtonI.TwoChords.lemma_3_28_improvedtwo

/- Companion results in the manuscript index. -/
#check @NewtonI.VP.Picard.Tower.proposition_classical
#print axioms NewtonI.VP.Picard.Tower.proposition_classical
#check @NewtonI.VP.Picard.Initial.lemma_binaryvolume
#print axioms NewtonI.VP.Picard.Initial.lemma_binaryvolume
#check @NewtonI.Passage.Arc.lemma_pulse
#print axioms NewtonI.Passage.Arc.lemma_pulse
#check @NewtonI.Physical.Trial.proposition_local
#print axioms NewtonI.Physical.Trial.proposition_local
#check @NewtonI.Occupation.Curve.proposition_occupation
#print axioms NewtonI.Occupation.Curve.proposition_occupation
#check @NewtonI.Physical.Trial.lemma_weight
#print axioms NewtonI.Physical.Trial.lemma_weight
#check @NewtonI.Physical.Trial.lemma_secant
#print axioms NewtonI.Physical.Trial.lemma_secant
#check @NewtonI.Physical.Trial.lemma_mixedpulse
#print axioms NewtonI.Physical.Trial.lemma_mixedpulse
#check @NewtonI.Physical.Trial.lemma_repeat
#print axioms NewtonI.Physical.Trial.lemma_repeat
#check @NewtonI.Net.Joint.lemma_poly_coarse
#print axioms NewtonI.Net.Joint.lemma_poly_coarse
#check @NewtonI.Net.Selection.fine
#print axioms NewtonI.Net.Selection.fine
#check @NewtonI.Net.Selection.prebulk_fine
#print axioms NewtonI.Net.Selection.prebulk_fine
#check @NewtonI.Probe.proposition_test
#print axioms NewtonI.Probe.proposition_test
#check @NewtonI.Physical.Trial.proposition_bulk
#print axioms NewtonI.Physical.Trial.proposition_bulk
#check @NewtonI.NewtonExtended.two_time_lintegral_le
#print axioms NewtonI.NewtonExtended.two_time_lintegral_le
#check @NewtonI.NewtonExtended.lemma_2_2_Wone
#print axioms NewtonI.NewtonExtended.lemma_2_2_Wone
#check @NewtonI.NewtonExtended.lemma_2_2_WB2
#print axioms NewtonI.NewtonExtended.lemma_2_2_WB2
#check @NewtonI.NewtonExtended.lemma_2_2_WW
#print axioms NewtonI.NewtonExtended.lemma_2_2_WW
#check @NewtonI.NewtonExtended.lemma_2_2_mixed
#print axioms NewtonI.NewtonExtended.lemma_2_2_mixed
#check @NewtonI.NewtonExtended.lemma_2_3_path
#print axioms NewtonI.NewtonExtended.lemma_2_3_path
#check @NewtonI.NewtonExtended.lemma_2_3_path_ge_three
#print axioms NewtonI.NewtonExtended.lemma_2_3_path_ge_three
#check @NewtonI.Fan.proposition_fan
#print axioms NewtonI.Fan.proposition_fan
#check @CoulombR3.Section2.lemma_2_8_join
#print axioms CoulombR3.Section2.lemma_2_8_join
#check @CoulombR3.Section2.tails_eventually
#print axioms CoulombR3.Section2.tails_eventually
#check @NewtonI.Physical.Trial.proposition_terminal
#print axioms NewtonI.Physical.Trial.proposition_terminal
#check @NewtonI.Physical.Trial.proposition_selection
#print axioms NewtonI.Physical.Trial.proposition_selection
#check @NewtonI.Physical.Trial.lemma_span
#print axioms NewtonI.Physical.Trial.lemma_span
#check @NewtonI.Physical.Trial.lemma_lags
#print axioms NewtonI.Physical.Trial.lemma_lags
#check @NewtonI.Physical.Trial.lemma_grow
#print axioms NewtonI.Physical.Trial.lemma_grow
#check @NewtonI.Forest.proposition_reduce
#print axioms NewtonI.Forest.proposition_reduce
#check @NewtonI.Physical.Trial.lemma_dressed
#print axioms NewtonI.Physical.Trial.lemma_dressed
#check @NewtonI.Words.Route.lemma_walkshape
#print axioms NewtonI.Words.Route.lemma_walkshape
#check @NewtonI.Physical.Trial.lemma_walkintegral
#print axioms NewtonI.Physical.Trial.lemma_walkintegral
#check @NewtonI.Physical.SyncPin.l_pinmoments
#print axioms NewtonI.Physical.SyncPin.l_pinmoments
#check @NewtonI.Coordinates.coordinates_and_deep
#print axioms NewtonI.Coordinates.coordinates_and_deep
#check @NewtonI.Slow.l_slowtransfer
#print axioms NewtonI.Slow.l_slowtransfer
#check @NewtonI.Restore.p_restore
#print axioms NewtonI.Restore.p_restore
#check @NewtonI.Restore.p_restore_uniform
#print axioms NewtonI.Restore.p_restore_uniform
#check @NewtonI.Rough.l_pack
#print axioms NewtonI.Rough.l_pack
#check @NewtonI.Rough.p_rough
#print axioms NewtonI.Rough.p_rough
#check @NewtonI.Coarse.p_usecoarse
#print axioms NewtonI.Coarse.p_usecoarse
#check @NewtonI.Count.l_treesum
#print axioms NewtonI.Count.l_treesum
#check @NewtonI.Count.l_chordfactor
#print axioms NewtonI.Count.l_chordfactor
#check @NewtonI.Plain.p_plain
#print axioms NewtonI.Plain.p_plain
#check @NewtonI.Singles.p_singles
#print axioms NewtonI.Singles.p_singles
#check @NewtonI.Chord.l_onechord
#print axioms NewtonI.Chord.l_onechord
#check @NewtonI.VP.Picard.Initial.proposition_limits
#print axioms NewtonI.VP.Picard.Initial.proposition_limits
#check @NewtonI.VP.Picard.Initial.proposition_tv
#print axioms NewtonI.VP.Picard.Initial.proposition_tv

/- The separate statement imports Mathlib only. -/
#check @NewtonI.Specification.verified
#print axioms NewtonI.Specification.verified
#check @NewtonI.Specification.physical
#check @NewtonI.Specification.cost_eq
#print NewtonI.Specification.TheoremA
#print NewtonI.Specification.PhysicalFlow
#print NewtonI.Specification.regular
#print NewtonI.Specification.vectorField
#print NewtonI.Specification.lifetime
#print NewtonI.Specification.atTime
#print NewtonI.Specification.paths
#print NewtonI.Specification.iid
#print NewtonI.Specification.density
#print NewtonI.Specification.window
#print NewtonI.Specification.Vlasov
#print NewtonI.Specification.FiniteObservables
#print NewtonI.Specification.field
#print NewtonI.Specification.simultaneous
#print NewtonI.Specification.labelError
#print NewtonI.Specification.twoSided
#print NewtonI.Specification.wCost
#print NewtonI.Specification.W₂
#print NewtonI.Specification.empirical
#print NewtonI.Specification.pmin
#print NewtonI.Specification.vmax
#print NewtonI.Specification.kin
#print NewtonI.Specification.pot
#print NewtonI.Specification.kinetic
#print NewtonI.Specification.potential
#print NewtonI.Specification.timeTV
#print NewtonI.Specification.tv
#print NewtonI.Specification.observed
#print NewtonI.Specification.productLaw
#print NewtonI.Specification.trajectories
#print NewtonI.Specification.probabilityOfError
#print NewtonI.Specification.failure
#print NewtonI.Specification.peakEvent

/- Extra branch theorems in the main argument and the list formulation of §6. -/
#check @NewtonI.Rates.label_rate
#print axioms NewtonI.Rates.label_rate
#check @NewtonI.Extreme.estimates
#print axioms NewtonI.Extreme.estimates
#check @NewtonI.Physical.p_outside_selected_real_labels
#print axioms NewtonI.Physical.p_outside_selected_real_labels
#check @NewtonI.Physical.p_outside_deep_real_labels
#print axioms NewtonI.Physical.p_outside_deep_real_labels
#check @NewtonI.Physical.p_diag_selected_path
#print axioms NewtonI.Physical.p_diag_selected_path
#check @NewtonI.Physical.p_diag_selected_joint
#print axioms NewtonI.Physical.p_diag_selected_joint
#check @NewtonI.Physical.p_diag_deep
#print axioms NewtonI.Physical.p_diag_deep
#check @NewtonI.Descent.aggregate_bound
#print axioms NewtonI.Descent.aggregate_bound
#check @NewtonI.Seed.p_seedprob_on
#print axioms NewtonI.Seed.p_seedprob_on
#check @NewtonI.Physical.pin_gap
#print axioms NewtonI.Physical.pin_gap
#check @NewtonI.Physical.PinLedger.build_plan
#print axioms NewtonI.Physical.PinLedger.build_plan
#check @NewtonI.Physical.PinLedger.record
#print axioms NewtonI.Physical.PinLedger.record
#check @NewtonI.Physical.PinLedger.book_exists
#print axioms NewtonI.Physical.PinLedger.book_exists
#check @NewtonI.Physical.PinLedger.plan_moves
#print axioms NewtonI.Physical.PinLedger.plan_moves
#check @NewtonI.Physical.PinLedger.plan_windows
#print axioms NewtonI.Physical.PinLedger.plan_windows
#check @NewtonI.Physical.PinLedger.books_eventual
#print axioms NewtonI.Physical.PinLedger.books_eventual
#check @NewtonI.Physical.SyncPin.read_mid
#print axioms NewtonI.Physical.SyncPin.read_mid
#check @NewtonI.Physical.SyncPin.read_time
#print axioms NewtonI.Physical.SyncPin.read_time
#check @NewtonI.Physical.SyncPin.read_traverse
#print axioms NewtonI.Physical.SyncPin.read_traverse
#check @NewtonI.Physical.PinLedger.l_goodtimes_list
#print axioms NewtonI.Physical.PinLedger.l_goodtimes_list

/-! Revised path quantifiers and tail event. -/
#print NewtonI.Specification.Review.FixedLimits
#print NewtonI.Specification.Review.FixedLabels
#print NewtonI.Specification.Review.maxPeak
#print NewtonI.Specification.Review.TheoremA_revised
#print NewtonI.Specification.Review.TVConclusion
#print NewtonI.Specification.Review.PropositionTV
#check @NewtonI.Specification.Review.counts
#print axioms NewtonI.Specification.Review.counts
#check @NewtonI.Specification.Review.recover
#print axioms NewtonI.Specification.Review.recover
#check @NewtonI.Specification.Review.from_counts
#print axioms NewtonI.Specification.Review.from_counts
#check @NewtonI.Specification.Review.fixedLabels_iff
#print axioms NewtonI.Specification.Review.fixedLabels_iff
#check @NewtonI.Specification.Review.all_labels_iff
#print axioms NewtonI.Specification.Review.all_labels_iff
#check @NewtonI.Specification.Review.maxPeak_eq
#print axioms NewtonI.Specification.Review.maxPeak_eq
#check @NewtonI.Specification.Review.statement_iff
#print axioms NewtonI.Specification.Review.statement_iff
#check @NewtonI.Specification.Review.theorem_A_revised
#print axioms NewtonI.Specification.Review.theorem_A_revised
#check @NewtonI.Specification.Review.fixed_label_statement
#print axioms NewtonI.Specification.Review.fixed_label_statement
#check @NewtonI.Specification.Review.p_tv_of_label_rate
#print axioms NewtonI.Specification.Review.p_tv_of_label_rate
#check @NewtonI.Specification.Review.p_tv_revised
#print axioms NewtonI.Specification.Review.p_tv_revised
