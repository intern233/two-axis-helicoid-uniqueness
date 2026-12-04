import TwoAxisHelicoid.PaperSpinMarkedEndpointCharts
import TwoAxisHelicoid.PaperSpinHolomorphicHomeomorphism

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology Metric
open scoped Manifold ContDiff
local notation "Cp" => 𝓘(ℂ,ℂ)
variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold Cp ω Z]

def spinInitialTime : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
def spinFinalTime : Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩

variable (F : X≃ₜZ) (S : SpinMarkedHolomorphicCover (F : X→Z))

omit [IsManifold Cp ω X] [ChartedSpace ℂ Z] [IsManifold Cp ω Z] in
theorem SpinMarkedHolomorphicCover.initial_holomorphic (src : ∀ x,SpinReferenceAnalytic (S.patch x).src) :
    ContMDiff Cp Cp ω (S.forget spinInitialTime) := by
  intro y
  let x := S.forget spinInitialTime y
  let A := S.patch x
  obtain ⟨W⟩ := spinPhysicalChartWindow_exists A spinInitialTime.2
  let u : W.time := ⟨spinInitialTime.1,W.center_time⟩
  let e : OpenPartialHomeomorph (S.Fiber spinInitialTime) ℂ := W.chart u
  have ha : SpinReferenceAnalytic e := S.member_analytic spinInitialTime ⟨x,spinInitialTime.1,W,W.center_time,rfl⟩
  have hy : y∈e.source := W.physical_in_source u (by change x∈W.physical;simpa only [A,S.center] using W.center_inside)
  have hz : e y∈e.target := e.map_source hy
  have hi : DifferentiableOn ℂ (W.plane u).symm e.target := fun z h=> (W.initial_inverse (t:=u) rfl (z:=z) (ball_subset_closedBall h)).differentiableWithinAt
  have hD := (hi.analyticAt (e.open_target.mem_nhds hz)).contDiffAt (n:=ω)
  have hv : (W.plane u).symm (e y)∈A.src.target := (W.inverse_valid u _ (ball_subset_closedBall hz)).1
  have d := ((src x).inverse _ hv).comp y (hD.contMDiffAt.comp y (ha.forward y hy))
  apply d.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hy] with a aIn
  exact (e.left_inv aIn).symm

omit [ChartedSpace ℂ X] [IsManifold Cp ω X] [IsManifold Cp ω Z] in
theorem SpinMarkedHolomorphicCover.final_holomorphic (tgt : ∀ x,SpinReferenceAnalytic (S.patch x).tgt) :
    ContMDiff Cp Cp ω ((S.forget spinFinalTime).trans F) := by
  intro y
  let x := S.forget spinFinalTime y
  let A := S.patch x
  obtain ⟨W⟩ := spinPhysicalChartWindow_exists A spinFinalTime.2
  let u : W.time := ⟨spinFinalTime.1,W.center_time⟩
  let e : OpenPartialHomeomorph (S.Fiber spinFinalTime) ℂ := W.chart u
  have ha : SpinReferenceAnalytic e := S.member_analytic spinFinalTime ⟨x,spinFinalTime.1,W,W.center_time,rfl⟩
  have hy : y∈e.source := W.physical_in_source u (by change x∈W.physical;simpa only [A,S.center] using W.center_inside)
  have hz : e y∈e.target := e.map_source hy
  have hi : DifferentiableOn ℂ (fun z=>A.read ((W.plane u).symm z)) e.target :=
    fun z h=>(W.final_read (t:=u) rfl (z:=z) (ball_subset_closedBall h)).differentiableWithinAt
  have hD := (hi.analyticAt (e.open_target.mem_nhds hz)).contDiffAt (n:=ω)
  have hx' : (W.plane u).symm (e y) ∈ A.src.target := (W.inverse_valid u _ (ball_subset_closedBall hz)).1
  have hr : A.read ((W.plane u).symm (e y))∈A.tgt.target := A.tgt.map_source (A.maps (A.src.map_target hx'))
  have d := ((tgt x).inverse _ hr).comp y (hD.contMDiffAt.comp y (ha.forward y hy))
  apply d.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hy] with a aIn
  change F a = A.tgt.symm (A.tgt (F (e.symm (e a))))
  rw [e.left_inv aIn,A.tgt.left_inv (A.maps aIn.1)]

def SpinMarkedHolomorphicCover.initial_biholomorph (src : ∀ x,SpinReferenceAnalytic (S.patch x).src) :
    S.Fiber spinInitialTime ≃ₘ^ω⟮Cp,Cp⟯ X :=
  spinHolomorphicHomeomorph _ (S.initial_holomorphic F src)

def SpinMarkedHolomorphicCover.final_biholomorph (tgt : ∀ x,SpinReferenceAnalytic (S.patch x).tgt) :
    S.Fiber spinFinalTime ≃ₘ^ω⟮Cp,Cp⟯ Z :=
  spinHolomorphicHomeomorph _ (S.final_holomorphic F tgt)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMarkedHolomorphicCover.initial_biholomorph
#print axioms TwoAxisHelicoid.Paper.SpinMarkedHolomorphicCover.final_biholomorph
