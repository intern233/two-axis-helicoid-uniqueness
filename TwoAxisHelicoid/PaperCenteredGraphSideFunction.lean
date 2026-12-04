import TwoAxisHelicoid.PaperFilledPlaqueCompactGerm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
variable {A:BlowdownRegularAtlas s a l S L} {o:E3} {r:ℝ}

def RawSingularCenteredGraph.localCoordinates (P:RawSingularCenteredGraph A o r) (y:E3) : Fin 3→ℝ :=
  P.frame.symm (WithLp.ofLp (y-o))

def RawSingularCenteredGraph.basePoint (P:RawSingularCenteredGraph A o r) (y:E3) : ℂ :=
  ⟨P.localCoordinates y 0,P.localCoordinates y 1⟩

def RawSingularCenteredGraph.heightGap (P:RawSingularCenteredGraph A o r) (y:E3) : ℝ :=
  P.localCoordinates y 2-P.height (P.basePoint y)

theorem RawSingularCenteredGraph.localCoordinates_continuous (P:RawSingularCenteredGraph A o r) :
    Continuous P.localCoordinates :=
  P.frame.symm.continuous.comp ((PiLp.continuous_ofLp 2 (fun _:Fin 3=>ℝ)).comp (continuous_id.sub continuous_const))

theorem RawSingularCenteredGraph.basePoint_continuous (P:RawSingularCenteredGraph A o r) :
    Continuous P.basePoint :=
by
  exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_apply 0 |>.comp P.localCoordinates_continuous).prodMk
    (continuous_apply 1 |>.comp P.localCoordinates_continuous))

theorem RawSingularCenteredGraph.basePoint_center (P:RawSingularCenteredGraph A o r) : P.basePoint o=0 := by
  apply Complex.ext <;> simp [basePoint,localCoordinates]

theorem RawSingularCenteredGraph.heightGap_continuousOn (P:RawSingularCenteredGraph A o r) :
    ContinuousOn P.heightGap (P.basePoint ⁻¹' ball (0:ℂ) r) := by
  intro y hy
  exact ((continuous_apply 2 |>.comp P.localCoordinates_continuous).continuousAt.sub
    ((P.graphData _ hy).1.continuousAt.comp P.basePoint_continuous.continuousAt)).continuousWithinAt

theorem RawSingularCenteredGraph.position_of_zero_gap (P:RawSingularCenteredGraph A o r) {y:E3}
    (eq:P.heightGap y=0) : coordinateToEuclidean (P.position (P.basePoint y))=y := by
  have e:euclideanGraph P.height (P.basePoint y)=P.localCoordinates y:=by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (sub_eq_zero.mp eq).symm
  rw [RawSingularCenteredGraph.position,e,RawSingularCenteredGraph.localCoordinates,P.frame.apply_symm_apply,map_add]
  change (y-o)+o=y
  exact sub_add_cancel _ _

theorem RawSingularCenteredGraph.removable_disk (P:RawSingularCenteredGraph A o r) (rp:0<r) :
    HasPuncturedMinimalDiskAt (A.leaf P.leafPoint) o := by
  let Z:=P.patch (le_refl r)
  have nh:=ball_mem_nhds (0:ℂ) rp
  have hz:=mem_ball_self (x:=(0:ℂ)) rp
  exact ⟨Z.toFun,congrArg coordinateToEuclidean P.position_zero,Z.smoothAt _ hz,Z.immersive _ hz,
    Filter.eventually_of_mem nh Z.minimal, Filter.eventually_of_mem nh Z.punctured⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.position_of_zero_gap
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.removable_disk
