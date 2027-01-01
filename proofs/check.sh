#!/bin/sh
# Check the proofs with Lean (installed through elan), and that they use no
# unproved assumption: only Lean's standard axioms.
cd "$(dirname "$0")" || exit 2
PATH="$HOME/.elan/bin:$PATH"
command -v lake > /dev/null || { echo "Lean is not installed (https://lean-lang.org)"; exit 2; }
lake build || exit 1
cat > .lake/axioms.lean <<'L'
import EdoxaProofs
open Edoxa
#print axioms Cps.ans_sound
#print axioms Cps.ans_complete
#print axioms Cps.cps_correct
#print axioms Cps.commit_correct
#print axioms Cps.dir_correct
#print axioms Trail.undo_restores
#print axioms Trail.undo_live
#print axioms Pi.step_sound
#print axioms Pi.deadlock
#print axioms Pi.progress
#print axioms Pattern.solution
#print axioms Pattern.unique
#print axioms Pattern.body_scope
#print axioms Pattern.no_solution
#print axioms Cps.ans_sound_of
#print axioms Assume.sld_iff
#print axioms Assume.assume_sound
#print axioms Assume.assume_complete
#print axioms Assume.machine_correct
#print axioms Assume.code_correct
#print axioms Scope.reach_scope
#print axioms Scope.bind_ok
#print axioms Scope.no_escape
#print axioms Scope.check_needed
#print axioms Cancel.one_waker
#print axioms Cancel.no_lost_wakeup
#print axioms Cancel.cancel_sound
#print axioms Cancel.deadlock_c
#print axioms Ball.round_sound
#print axioms Ball.add_sound
#print axioms Ball.sub_sound
#print axioms Ball.neg_sound
#print axioms Ball.abs_sound
#print axioms Ball.mul_sound
#print axioms Ball.div_sound
#print axioms Ball.below_sound
#print axioms Ball.rtest_sound
#print axioms Ball.lit_sound
#print axioms Ball.add_fits
#print axioms Ball.mul_fits
#print axioms Ball.div_fits
#print axioms Ball.min_sound
#print axioms Ball.max_sound
#print axioms Ball.sqrt_sound
#print axioms Ball.sqrt_fits
#print axioms Ball.limit_sound
#print axioms Ball.approx_sound
#print axioms Ball.approx_ends
#print axioms Ball.eval_sound
#print axioms Ball.known_sound
#print axioms Ball.reach_sound
#print axioms Ball.request_sound
#print axioms Ball.request_ends
#print axioms Ball.compare_sound
#print axioms Ball.split_spec
#print axioms Ball.series_near
#print axioms Ball.exp_sound
#print axioms Ball.expLong_sound
#print axioms Ball.table32
#print axioms Ball.table1024
#print axioms Ball.tableLog
#print axioms Ball.tableInverses
#print axioms Ball.high_near
#print axioms Ball.part_near
#print axioms Ball.zpow_near
#print axioms Ball.reduced_near
#print axioms Ball.middle_near
#print axioms Ball.quick_fits
#print axioms Ball.tables32
#print axioms Ball.tables1024
#print axioms Ball.tables32768
#print axioms Ball.tablesLog
#print axioms Ball.tablesInverses
#print axioms Ball.high256_near
#print axioms Ball.part256_near
#print axioms Ball.powers_near
#print axioms Ball.reduced256_near
#print axioms Ball.middle256_near
#print axioms Ball.fits256
#print axioms Ball.stepRight
#print axioms Ball.tabFLog
#print axioms Ball.tabF32768
#print axioms Ball.tabF1024
#print axioms Ball.tabF32
#print axioms Ball.chain_near
#print axioms Ball.turn_near
#print axioms Ball.loop_near
#print axioms Ball.series_exp
#print axioms Ball.partF_near
#print axioms Ball.reducedF_near
#print axioms Ball.middleF_near
#print axioms Ball.loop_fits
#print axioms Ball.turn_fits
#print axioms Ball.trigStepRight
#print axioms Ball.tabFTurn
#print axioms Ball.tabFTrig32768
#print axioms Ball.tabFTrig1024
#print axioms Ball.tabFTrig32
#print axioms Ball.trigUp_near
#print axioms Ball.half_near
#print axioms Ball.rest_moves
#print axioms Ball.series_sinc
#print axioms Ball.versineF_near
#print axioms Ball.tablesF_near
#print axioms Ball.trigPartF_near
#print axioms Ball.table_turnF
#print axioms Ball.quartersF_near
#print axioms Ball.trigF_near
#print axioms Ball.exp_ge
#print axioms Ball.log_step
#print axioms Ball.log_sound
#print axioms Ball.logLong_sound
#print axioms Ball.log_small
#print axioms Ball.log_errors
#print axioms Ball.guess_free
#print axioms Ball.log_near_quick
#print axioms Ball.square_near256
#print axioms Ball.log_errors256
#print axioms Ball.guess_free256
#print axioms Ball.log_near256
#print axioms Ball.sinc_near
#print axioms Ball.sin_sound
#print axioms Ball.trig32
#print axioms Ball.trig1024
#print axioms Ball.tableTurn
#print axioms Ball.sinSmall_near
#print axioms Ball.trigPart_near
#print axioms Ball.turns
#print axioms Ball.quarters_near
#print axioms Ball.trig_near
#print axioms Ball.sinCosLong_sound
#print axioms Ball.sinCos_sound
#print axioms Ball.trigs32
#print axioms Ball.trigs1024
#print axioms Ball.tableTurn256
#print axioms Ball.oddsRight
#print axioms Ball.alternate_fits
#print axioms Ball.alternate_near
#print axioms Ball.sin_series256
#print axioms Ball.sinSmall256_near
#print axioms Ball.trigPart256_near
#print axioms Ball.quarters256_near
#print axioms Ball.trig256_near
#print axioms Ball.trig_fits256
#print axioms Ball.trig_fits
#print axioms Ball.cos_sound
#print axioms Ball.arctan_step
#print axioms Ball.arctan_near
#print axioms Ball.arctanLong_sound
#print axioms Ball.arctan_odd
#print axioms Ball.turned_back
#print axioms Ball.quotient_near
#print axioms Ball.turn_free
#print axioms Ball.arctan_near_quick
#print axioms Ball.turned_back256
#print axioms Ball.quotient_near256
#print axioms Ball.turn_free256
#print axioms Ball.arctan_near256
#print axioms Ball.arctan_sound
#print axioms Ball.pi_sound
#print axioms Ball.pi_unique
#print axioms Gosper.value_between
#print axioms Gosper.output_right
#print axioms Gosper.combine_right
#print axioms Gosper.add_right
#print axioms Gosper.sub_right
#print axioms Gosper.mul_right
#print axioms Gosper.div_right
#print axioms Gosper.ratio_right
#print axioms Gosper.sqrt_right
#print axioms Gosper.enclose_sound
#print axioms Gosper.from_exact_sound
#print axioms Ball.exp_fits
#print axioms Ball.sin_fits
#print axioms Ball.cube_fits
#print axioms Ball.log_fits
#print axioms Ball.arctan_fits
#print axioms Ball.pi_fits
#print axioms Newton.seen_eq
#print axioms Newton.step_near
#print axioms Newton.error_seen
#print axioms Newton.inverse_near
#print axioms Newton.product_whole
#print axioms Newton.quotient_whole
#print axioms Newton.block_near
#print axioms Newton.block_right
#print axioms Newton.divide_right
#print axioms Newton.division_right
#print axioms Newton.limbs
#print axioms Doubles.reduce_is
#print axioms Doubles.mul_is
#print axioms Doubles.forward_is
#print axioms Doubles.backward_is
#print axioms Doubles.coefficients_is
#print axioms Doubles.digits_right
#print axioms Doubles.carryStep_right
#print axioms Doubles.joined_right
#print axioms Doubles.coefficient_small
#print axioms Doubles.product_right
#print axioms Lrt.ask_width
#print axioms Lrt.ask_sound
#print axioms Lrt.test_left
#print axioms Lrt.test_right
#print axioms Lrt.eval_unique
#print axioms Lrt.common
#print axioms Lrt.one_number
#print axioms Lrt.only_one
#print axioms Lrt.let_same
#print axioms Lrt.name_differs
#print axioms Lrt.top_is_one
#print axioms Lrt.top_answers
#print axioms Lrt.ask_iff
#print axioms Lrt.complete
#print axioms Lrt.played_honest
#print axioms Lrt.answers
#print axioms Lrt.one_real
#print axioms Lrt.test_ends
#print axioms Lrt.conv_cons
#print axioms Lrt.conv_tail
#print axioms Lrt.conv_op
#print axioms Lrt.mul_continuous
#print axioms Lrt.silent
#print axioms Lrt.cut_off
#print axioms Lrt.fixed_bits_fail
#print axioms Lrt.either_converges
#print axioms Lrt.risky_answers
#print axioms Lrt.risky_fails
#print axioms Lrt.top_converges
#print axioms Lrt.is_all
#print axioms Lrt.num_op
#print axioms Lrt.num_test
#print axioms Lrt.cut_right
#print axioms Lrt.div_continuous
#print axioms Lrt.between_right
#print axioms Lrt.inverse_right
#print axioms Lrt.small_rat
#print axioms Lrt.cube_root
#print axioms Lrt.tail_tail
#print axioms Lrt.tail_tail_ask
#print axioms Lrt.tail_part
#print axioms Lrt.tail_inside
#print axioms Lrt.big_back
#print axioms Lrt.big_reach
#print axioms Lrt.big_found
#print axioms Lrt.known_mem
#print axioms Lrt.same_bool
#print axioms Lrt.same_nat
#print axioms Lrt.reached
#print axioms Lrt.answered
#print axioms Lrt.point
#print axioms Tests.stays
#print axioms Tests.runs_agree
#print axioms Tests.run_right
#print axioms Tests.must_be_fixed
#print axioms Tests.pi_ball
#print axioms Tests.pi_stands
#print axioms Tests.fn_holds
#print axioms Tests.first_sound
#print axioms Tests.fold_sound
#print axioms Tests.make_sound
#print axioms Tests.makeNeg_sound
#print axioms Tests.makeAbs_sound
#print axioms Tests.tells_right
#print axioms Tests.creal_one
#print axioms Box.add_sound
#print axioms Box.neg_sound
#print axioms Box.mul_sound
#print axioms Box.square_sound
#print axioms Box.div_sound
#print axioms Box.common_sound
#print axioms Box.absolute_sound
#print axioms Box.steeps_two
#print axioms Box.corners_within
#print axioms Box.exp_steep
#print axioms Box.log_steep
#print axioms Box.arctan_steep
#print axioms Box.sin_steep
#print axioms Box.cos_steep
#print axioms Box.cos_sound
#print axioms Box.wave_sound
#print axioms Box.function_sound
#print axioms Box.slopeFn_sound
#print axioms Box.walk_sound
#print axioms Box.narrow_sound
#print axioms Box.value_sound
#print axioms Box.says_sound
#print axioms Box.answers_sound
#print axioms Box.code_sound
#print axioms Box.pieces_sound
#print axioms Box.ends_sound
#print axioms Box.tried_sound
#print axioms Box.atSides_sound
#print axioms Box.halve_sound
#print axioms Box.level_sound
#print axioms Box.least_on_right
#print axioms Box.least_right
#print axioms Box.walk_tends
#print axioms Box.says_tends
#print axioms Box.answers_tends
#print axioms Box.code_tends
#print axioms Box.widths_small
#print axioms Box.pieces_more
#print axioms Box.hard_half
#print axioms Box.exact_of_errors
#print axioms Box.pieces_ends
#print axioms Box.formula_ends
#print axioms Box.deep_path
#print axioms Box.ends_tends
#print axioms Box.widths_least
#print axioms Box.least_ends
#print axioms Box.least_formula_ends
#print axioms Box.steep_right
#print axioms Box.goes_up
#print axioms Box.goes_down
#print axioms Box.one_zero
#print axioms Box.has_zero
#print axioms Box.formulaOn_right
#print axioms Box.sgn_right
#print axioms Box.piece_right
#print axioms Box.unclear_right
#print axioms Box.zeros_right
L
out=$(lake env lean .lake/axioms.lean 2>/dev/null) || { echo "$out"; exit 1; }
echo "$out"
n=$(echo "$out" | grep -c "axioms")
if echo "$out" | tr ',[]' '\n\n\n' | grep -q -E "sorryAx|ofReduceBool|trustCompiler"; then
  echo "0 proved, 1 failed"; exit 1
fi
echo "$n proved, 0 failed"
# The tables of exp, sin and cos (those of log and arctan need no proof, and their balls are compared): the same digits in the runtime and in Quick.lean and QuickTrig.lean. log 2 and pi/4 have their lowest limb first there
digits() { awk '{ l = ""; while (match($0, /0x[0-9a-f]+/)) { h = substr($0, RSTART + 2, RLENGTH - 2); l = /uint64_t/ ? h l : l h; $0 = substr($0, RSTART + RLENGTH) (/uint64_t/ ? " uint64_t" : "") } printf "%s", l }'; }
runtime=$(sed '/LogNear\[/,$d' ../edoxac/runtime/quick_tables.h | digits)
model=$( (sed '/^def high/,$d' EdoxaProofs/Quick.lean; sed '/^def sinSmall/,$d' EdoxaProofs/QuickTrig.lean) | digits)
[ -n "$model" ] && [ "$runtime" = "$model" ] || { echo "the tables of edoxac/runtime/quick_tables.h and those in EdoxaProofs differ"; exit 1; }
runtime=$(digits < ../edoxac/runtime/quick256_tables.h)
model=$( (sed '/^def high256/,$d' EdoxaProofs/QuickExp256.lean; sed '/^def alternate/,$d' EdoxaProofs/QuickTrig256.lean) | digits)
[ -n "$model" ] && [ "$runtime" = "$model" ] || { echo "the tables of edoxac/runtime/quick256_tables.h and those in QuickExp256.lean and QuickTrig256.lean differ"; exit 1; }
runtime=$(sed 's/uint64_t//; s/^/uint64_t /' ../edoxac/runtime/fixed_tables.h | digits)
model=$( (sed '/^def expStep/,$d' EdoxaProofs/FixedTables.lean; sed '/^def sinFirst/,$d' EdoxaProofs/FixedTrigTables.lean) | digits)
[ -n "$model" ] && [ "$runtime" = "$model" ] || { echo "the tables of edoxac/runtime/fixed_tables.h and those in FixedTables.lean and FixedTrigTables.lean differ"; exit 1; }
# The models of Ball.lean, Loop.lean, Graph.lean, Exp.lean, Quick.lean, QuickExp256.lean, Fixed.lean, FixedTrig.lean, Log.lean, QuickLog.lean, QuickLog256.lean, Trig.lean, QuickTrig.lean, QuickTrig256.lean, Arctan.lean, QuickArctan.lean, QuickArctan256.lean, PrecisePi.lean, Gosper.lean and Tests.lean against the runtime and the library, on random balls, if the compiler is built (../edoxac: make)
if [ -x ../edoxac/build/edoxac ]; then
  mkdir -p .lake/balls.d && cp balls.edoxa loops.edoxa slots.edoxa exacts.edoxa tells.edoxa .lake/balls.d/ || exit 1
  sed -e 's/^module precise_reals/module precise_open/' -e '/^repeats /d' -e 's/^\( *\)private /\1/' ../edoxac/lib/precise_reals.edoxa \
    > .lake/balls.d/precise_open.edoxa || exit 1
  ../edoxac/build/edoxac .lake/balls.d/balls.edoxa -o .lake/balls || exit 1
  ../edoxac/build/edoxac .lake/balls.d/loops.edoxa -o .lake/loops || exit 1
  ../edoxac/build/edoxac .lake/balls.d/slots.edoxa -o .lake/slots || exit 1
  ../edoxac/build/edoxac .lake/balls.d/exacts.edoxa -o .lake/exacts || exit 1
  ../edoxac/build/edoxac .lake/balls.d/tells.edoxa -o .lake/tells || exit 1
  # loops makes a fifth as many: its runs are long
  n=${1:-5000}
  .lake/balls "$n" "${2:-1}" > .lake/balls.txt && .lake/loops $((n / 5)) "${2:-1}" > .lake/loops.txt || exit 1
  .lake/slots "$n" "${2:-1}" > .lake/slots.txt || exit 1
  .lake/exacts "$n" "${2:-1}" > .lake/exacts.txt || exit 1
  .lake/tells "$n" "${2:-1}" > .lake/tells.txt || exit 1
  lake env lean --run Compare.lean < .lake/slots.txt || exit 1
  lake env lean --run Compare.lean < .lake/tells.txt || exit 1
  lake env lean --run Compare.lean < .lake/exacts.txt & exacts=$!
  lake env lean --run Compare.lean < .lake/balls.txt & balls=$!
  lake env lean --run Compare.lean < .lake/loops.txt; loops=$?
  wait $balls && wait $exacts && [ $loops = 0 ] || exit 1
else
  echo "not compared with the runtime: ../edoxac/build/edoxac is missing"
fi
