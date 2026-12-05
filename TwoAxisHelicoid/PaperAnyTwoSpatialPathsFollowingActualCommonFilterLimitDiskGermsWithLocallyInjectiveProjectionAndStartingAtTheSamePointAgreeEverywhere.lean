import TwoAxisHelicoid.PaperEveryStrictInteriorOriginalMarkInTheExteriorOfASecondaryHeightSlabCentersAGenuineSameFilterAnalyticProjectionPlaqueWithAPositiveLowerChord
import TwoAxisHelicoid.PaperAtEachMarkedTimeTheSpatialGermOfAnyOriginalPathLimitIsContainedInTheGenuineAnalyticLimitDiskThroughItsOwnMaterialMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval
/-- The spatial path stays in a genuine analytic limit-disk germ with
locally injective projection at each of its times. -/
def FollowsActualProjectedLimitDiskGerms (s:PaperSurface)(p:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(P:E3→ℂ)(F:I→E3):Prop:=
  ∀t:I,∃Q:CenteredOriginalLimitDisk s p b l,let X:=fun z=>coordinateToEuclidean (Q.position z)
    X 0=F t ∧ (Filter.map F (𝓝 t) ≤ Filter.map X (𝓝 (0:ℂ))) ∧
      ∃d>0,InjOn (P ∘ X) (ball (0:ℂ) d)

/-- No two spatial lifts that follow genuine common-filter plaques can
branch from each other, even if their underlying marked sequences on
the original surfaces were chosen independently. -/
theorem two_paths_following_true_centered_limit_disk_germs_with_locally_injective_projection_agree_if_they_have_the_same_projection_and_one_common_value
    {s:PaperSurface}{p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i)
    {P:E3→ℂ}{F G:I→E3}(cf:Continuous F)(cg:Continuous G)
    (goodF:FollowsActualProjectedLimitDiskGerms s p b l P F)(goodG:FollowsActualProjectedLimitDiskGerms s p b l P G)
    (same:∀u,P (F u)=P (G u)){a:I}(atA:F a=G a):F=G := by
  let W:Set I:={t|F t=G t}
  have cl:IsClosed W:=isClosed_eq cf cg
  have op:IsOpen W:=by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨Q,q0,atF,d,dp,inj⟩:=goodF t
    obtain ⟨R,r0,atG,_⟩:=goodG t
    let X:=fun u=>coordinateToEuclidean (Q.position u)
    let Y:=fun u=>coordinateToEuclidean (R.position u)
    have qeq:Q.position 0=R.position 0:=surfaceCartesianEquiv.symm.injective (q0.trans ((show F t=G t from ht).trans r0.symm))
    have common:=Q.equal_spatial_germs bp R (mem_ball_self Q.positive) (mem_ball_self R.positive) qeq
    have germs:Filter.map X (𝓝 (0:ℂ))=Filter.map Y (𝓝 (0:ℂ)):=by
      simpa only [Filter.map_map,comp_def,X,Y] using congrArg (Filter.map coordinateToEuclidean) common
    let A:=X '' ball (0:ℂ) d
    have mem:A∈Filter.map X (𝓝 (0:ℂ)):=by
      change X ⁻¹' A∈𝓝 (0:ℂ)
      exact mem_of_superset (ball_mem_nhds (0:ℂ) dp) (fun _ h=>mem_image_of_mem X h)
    have evF:∀ᶠ u in 𝓝 t,F u∈A:=atF mem
    have evG:∀ᶠ u in 𝓝 t,G u∈A:=atG (germs ▸ mem)
    filter_upwards [evF,evG] with u ⟨z,zr,fz⟩ ⟨v,vr,gv⟩
    have eq:z=v:=inj zr vr (by change P (X z)=P (X v);rw [fz,gv,same])
    exact fz.symm.trans ((congrArg X eq).trans gv)
  have all:W=univ:=IsClopen.eq_univ ⟨cl,op⟩ ⟨a,atA⟩
  exact funext fun u=>show u∈W from all.symm ▸ mem_univ u
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_paths_following_true_centered_limit_disk_germs_with_locally_injective_projection_agree_if_they_have_the_same_projection_and_one_common_value
