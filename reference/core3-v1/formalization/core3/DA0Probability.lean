import DA0Bisim
import DA0Stochastic
import DA0Finite
import ProgressSynthesize
import ProbabilitySupport

namespace Core3.DA0
open SourceOracle SourceOracle.Synthesis.Terminal
open scoped SetRel

private def atCut (h : History) (s : DA0State) : Dist (World × DA0State) :=
  (posterior h).map fun w => (w,s)

def initA : Dist (World × DA0State) := atCut histA edgeA
def initB : Dist (World × DA0State) := atCut histB edgeB

/-- Open-loop predictive law for a finite word of raw commands, without supplying sensor bits. -/
def predictWord : List DA0Cmd → World × DA0State → Dist (List DA0Obs)
  | [], _ => Dist.pure []
  | a::as, (w,s) => (da0Kernel w s a).bind fun (o,t) =>
      (predictWord as t).map fun os => o::os

def predict (init : Dist (World × DA0State)) (word : List DA0Cmd) : Dist (List DA0Obs) :=
  init.bind (predictWord word)

private def serviceTrue (os : List DA0Obs) : NNQ :=
  match os with | [.completed _ bit] => trueBit bit | _ => NNQ.zero

def nextServiceTrue (init : Dist (World × DA0State)) : NNQ :=
  (predict init [.service]).expect serviceTrue

theorem predict_service (h : History) (x : Int) (k : Nat) :
    NNQ.Eq (nextServiceTrue (atCut h ⟨x,some true,k+1⟩)) (nextTrue h true) := by
  unfold nextServiceTrue predict
  refine NNQ.eq_trans (Dist.expect_bind ..) ?_
  rw [atCut, Dist.expect_map]
  refine NNQ.eq_trans (Dist.expect_congr ?_) (posterior_nextTrue h true)
  intro w _
  change NNQ.Eq (((da0Kernel w ⟨x,some true,k+1⟩ .service).bind
    fun (o,_) => Dist.pure [o]).expect serviceTrue) _
  refine NNQ.eq_trans (Dist.expect_bind ..) ?_
  change NNQ.Eq (((instrument true w).map fun (y,v) =>
    (DA0Obs.completed true y,(v,(⟨x + scoreDelta true y,none,k⟩ : DA0State)))).expect
      fun (o,_) => (Dist.pure [o]).expect serviceTrue) _
  rw [Dist.expect_map]
  exact Dist.expect_congr fun (y,_) _ => Dist.expect_pure [DA0Obs.completed true y] serviceTrue

theorem da3_predictive_separation :
    Bisim da0Step da0Step pendingSafe pendingSafe DA3Rel ∧ edgeA ~[DA3Rel] edgeB ∧
      NNQ.Eq (nextServiceTrue initA) rateA ∧ NNQ.Eq (nextServiceTrue initB) rateB ∧
      nextServiceTrue initA < nextServiceTrue initB := by
  have ha : NNQ.Eq (nextServiceTrue initA) (nextTrue histA true) := predict_service histA (-2) 0
  have hb : NNQ.Eq (nextServiceTrue initB) (nextTrue histB true) := predict_service histB 0 0
  exact ⟨da3_bisim,edge_related,NNQ.eq_trans ha next_true_A,NNQ.eq_trans hb next_true_B,
    NNQ.lt_of_le_of_lt (NNQ.le_of_eq ha)
      (NNQ.lt_of_lt_of_le next_true_separates (NNQ.le_of_eq (NNQ.eq_symm hb)))⟩

private def initial := [edgeA,edgeB]

-- The exact Phase 3.5 run: same carrier, query-first menu, report order, and uncertain start.
private def ranked := Progress.lfpSynthesize da0Enum (da0States 1)
  (.query :: da0Cmds.erase .query) [false,true] initial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem ranked_present : ranked.isSome := by decide

def progressResult : Progress.RankedResult DA0State DA0Cmd DA0Obs Bool := ranked.get ranked_present

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem progress_launch : progressResult.rank progressResult.b0 = 1 ∧
    certifyRankInitial da0Enum progressResult.ctl progressResult.cert progressResult.rank initial progressResult.b0 = true := by
  decide

private theorem lift_progress {ctl : Moore (Action DA0Cmd Bool) DA0Obs M}
    {k : Nat} {s : DA0State} {m : M} (h : ReachesStop da0Source ctl k s m) (w : World) :
    ReachesStop worldSource ctl k (w,s) m := by
  induction h generalizing w with
  | stop hm ht => exact .stop hm ht
  | @cont k s m a hm ready _ ih =>
    obtain ⟨hp,o,t,he⟩ := ready
    obtain ⟨v,hv⟩ := (kernel_projects w s a o t).mpr he
    refine .cont hm ⟨hp,o,(v,t),hv⟩ ?_
    rintro y ⟨u,z⟩ hz
    exact ih y z ((kernel_projects w s a y z).mp ⟨u,hz⟩) u

private theorem sure_at_cut (h : History) {s : DA0State} (hs : s ∈ initial) :
    ∀ q ∈ (atCut h s).support, ReachesStop worldSource progressResult.ctl 1 q progressResult.b0 := by
  have hp := certifyRankInitial_sound da0Corresponds progress_launch.2 s hs
  rw [progress_launch.1] at hp
  intro q hq
  obtain ⟨w,_,rfl⟩ := Dist.mem_support_map.mp hq
  exact lift_progress hp w

theorem progress_sure :
    (∀ q ∈ initA.support, ReachesStop worldSource progressResult.ctl 1 q progressResult.b0) ∧
    (∀ q ∈ initB.support, ReachesStop worldSource progressResult.ctl 1 q progressResult.b0) :=
  ⟨sure_at_cut histA List.mem_cons_self, sure_at_cut histB (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private def stopMass (init : Dist (World × DA0State)) : NNQ :=
  probReachesStopFrom init da0Segala progressResult.ctl 1 progressResult.b0

private def reportMass (b : Bool) (init : Dist (World × DA0State)) : NNQ :=
  probReachesStopWithFrom b init da0Segala progressResult.ctl 1 progressResult.b0

theorem progress_stop_mass : NNQ.Eq (stopMass initA) NNQ.one ∧ NNQ.Eq (stopMass initB) NNQ.one :=
  ⟨(probReachesStopFrom_eq_one_iff worldCorresponds ..).mpr progress_sure.1,
    (probReachesStopFrom_eq_one_iff worldCorresponds ..).mpr progress_sure.2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem progress_report_split :
    NNQ.Eq (reportMass true initA) rateA ∧ NNQ.Eq (reportMass false initA) ⟨449,850,by decide⟩ ∧
    NNQ.Eq (reportMass true initB) rateB ∧ NNQ.Eq (reportMass false initB) ⟨311,670,by decide⟩ := by
  decide

private def fraction (q : NNQ) : Nat × Nat := let r := q.reduce; (r.num,r.den)

#eval [fraction (nextServiceTrue initA), fraction (nextServiceTrue initB)]
#eval [initA,initB].map fun i => [fraction (stopMass i), fraction (reportMass true i), fraction (reportMass false i)]

end Core3.DA0
