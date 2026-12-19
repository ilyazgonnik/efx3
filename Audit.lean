import EFX
import EFX.Jump

/-! Run with "lake env lean Audit.lean". No proof depends on the evaluation output. -/

#check EFX.exists_complete_efx
#print EFX.Requested
#print EFX.ThreeTypesWithZeros
#print EFX.Solvable
#print EFX.Fair
#print EFX.Complete
#print axioms EFX.exists_complete_efx
#print axioms EFX.three_types
#print axioms EFX.requested
#print axioms EFX.close_layers
#print axioms EFX.close_front
#print axioms EFX.front_iff
#print axioms EFX.closeLow
#print axioms EFX.Board.Narrow.finish
#print axioms EFX.Board.Phase.short_second
#print axioms EFX.Board.Phase.second_large
#print axioms EFX.Board.Phase.transfer_any
#print axioms EFX.Board.Phase.wide
#print axioms EFX.Board.Selection.direct
#print axioms EFX.Board.Selection.all_bid
#print axioms EFX.Board.Selection.Spread.solve
#print axioms EFX.Board.Selection.Transfer.promoted
#print axioms EFX.Board.Selection.Transfer.integer_cross
#print axioms EFX.Board.Selection.frontier
#print axioms EFX.Board.Ladder.solve
#print axioms EFX.Board.Ladder.after_end
#print axioms EFX.Board.Ladder.rounded
#print axioms EFX.Board.Ladder.shift_regular
#print axioms EFX.Board.Input.refine_grid
#print axioms EFX.Board.Event.active_account
#print axioms EFX.Quota.flag_choice_strong
#check EFX.entry_iff
#check EFX.requested_of_entry
#check EFX.Board.Event.enter
#check EFX.Board.Event.unit_room
#check EFX.Board.Event.unit_left
#check EFX.later_iff
#check EFX.requested_of_later
#check EFX.Board.Event.first
#check EFX.Board.Input.short
#check EFX.events_iff
#check EFX.requested_of_events
#check EFX.deep_solved
#check EFX.after_cut_iff
#check EFX.cut_solved
#check EFX.original_after_cut
#check EFX.canonical_iff
#check EFX.requested_of_canonical
#check EFX.frontier_iff
#check EFX.requested_of_frontier
#check EFX.common_minimum
#check EFX.Finite.solveTable_iff

#print axioms EFX.Board.Book.priced
#print axioms EFX.Board.Menu.high
#print axioms EFX.Board.Menu.partial_layer
#print axioms EFX.Board.Event.unit_large
#print axioms EFX.Board.Event.unit_room
#print axioms EFX.Board.Event.unit_left
#print axioms EFX.Board.Event.priced_room
#print axioms EFX.Board.Event.reserve
#print axioms EFX.Board.Event.g_high
#print axioms EFX.Board.Event.path
#print axioms EFX.Board.GSwitch.plan
#print axioms EFX.Board.Repriced.favorite_floor
#print axioms EFX.Board.Repriced.true_floor
#print axioms EFX.Board.Repriced.fair
#print axioms EFX.Board.Repriced.enough
#print axioms EFX.Board.Event.enter
#print axioms EFX.Board.BidFirst.first
#print axioms EFX.Board.Ladder.first_crossing
#print axioms EFX.Board.Ladder.first_regular
#print axioms EFX.Prices.finish
#print axioms EFX.entry_iff
#print axioms EFX.requested_of_entry
#print axioms EFX.surplus_cap
#print axioms EFX.surplus_groups
#print axioms EFX.Board.Event.auction
#print axioms EFX.Board.Event.post
#print axioms EFX.Board.Book.stop
#print axioms EFX.Board.Book.phantom
#print axioms EFX.Board.Move.close
#print axioms EFX.Board.Event.first
#print axioms EFX.Board.Input.short
#print axioms EFX.Board.Event.later
#print axioms EFX.events_of_later
#print axioms EFX.later_iff
#print axioms EFX.requested_of_later
#print axioms EFX.deep_solved
#print axioms EFX.events_iff
#print axioms EFX.requested_of_events
#print axioms EFX.Board.abundant
#print axioms EFX.Board.Plan.solvable
#print axioms EFX.Board.Plan.guides
#print axioms EFX.Last.balanced
#print axioms EFX.Board.solves
#print axioms EFX.Board.cross
#print axioms EFX.Board.sweep
#print axioms EFX.Board.Input.forced_jump
#print axioms EFX.sweep_iff
#print axioms EFX.Quota.interpolate
#print axioms EFX.Quota.surcharge
#print axioms EFX.Quota.neighboring
#print axioms EFX.Quota.back
#print axioms EFX.Board.Cut.ready
#print axioms EFX.Board.Ready.solvable
#print axioms EFX.cut_solved
#print axioms EFX.after_cut_iff
#print axioms EFX.original_after_cut
#print axioms EFX.Jump.straddle
#print axioms EFX.canonical_iff
#print axioms EFX.requested_of_canonical
#print axioms EFX.Normalize.common_scale
#print axioms EFX.Normalize.oriented
#print axioms EFX.Crossing.Bid.choose_layer
#print axioms EFX.sparse_groups
#print axioms EFX.frontier_iff
#print axioms EFX.requested_of_frontier
#print axioms EFX.counterexample_iff
#print axioms EFX.target_iff_no_counterexample
#print axioms EFX.general_iff_scarce
#print axioms EFX.restore
#print axioms EFX.few_types
#print axioms EFX.sparse_three
#print axioms EFX.abundant_groups
#print axioms EFX.Sweep.Hit.solvable
#print axioms EFX.common_order_named
#print axioms EFX.common_minimum
#print axioms EFX.Finite.solveTable_iff
#print axioms EFX.Finite.solve_sound
#print axioms EFX.Check.guide_solvable
#print axioms EFX.Check.guide_table
#print axioms EFX.Check.guide_jump
#print axioms EFX.Check.guide_skipped
#print axioms EFX.Finite.alternative_valid
#print axioms EFX.Crossing.Bid.Second.failed_bounds
#print axioms EFX.Crossing.Bid.premium_crossing
#print axioms EFX.Crossing.Return.Pending.finish_at_bid
#print axioms EFX.Crossing.Return.finish_solvable

#eval EFX.Check.accepts EFX.Check.guideValues EFX.Check.guideStock EFX.Check.guideAllocation
#eval EFX.Check.accepts EFX.Check.guideValues (EFX.Check.row 13 6 1) EFX.Check.guideAllocation
#eval EFX.Finite.solveTable EFX.Check.guideValues EFX.Check.guideStock
