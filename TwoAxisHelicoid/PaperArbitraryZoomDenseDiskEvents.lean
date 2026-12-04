import TwoAxisHelicoid.PaperPrescribedWidthSecondaryMaterialDisks
import TwoAxisHelicoid.PaperSecondaryFullEquatorialConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
def secondaryScaleDiskRow (s:PaperSurface) {n:E3} (un:‖n‖=1) (i:ℕ) (σ:ℝ):Prop:=
  ∀m:Fin (i+1),let v:=physicalPlaneDenseCenter un m.val;v≠0→Nonempty (PhysicalPlanarDiskFamily
    (fun q=>σ • coordinateToEuclidean (s.position q)) v un (‖v‖/4) (1/((i:ℝ)+1)) (i+2))

theorem secondaryScaleDiskRow_eventually {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {n:E3} (un:‖n‖=1)
    {R:ℝ} (disk:∀v:E3,inner ℝ v n=0→v≠0→∀ε>0,∀k:ℕ,∀ᶠ j in (l:Filter ℕ),Nonempty
      (PhysicalPlanarDiskFamily (fun q=>(a j/R) • coordinateToEuclidean (s.position q)) v un (‖v‖/4) ε k))
    (i:ℕ):∀ᶠ j in (l:Filter ℕ),secondaryScaleDiskRow s un i (a j/R):=by
  let ε:=1/((i:ℝ)+1)
  have ep:0<ε:=by dsimp [ε];positivity
  have each(m:Fin (i+1)):∀ᶠ j in (l:Filter ℕ),let v:=physicalPlaneDenseCenter un m.val;v≠0→Nonempty (PhysicalPlanarDiskFamily
    (fun q=>(a j/R) • coordinateToEuclidean (s.position q)) v un (‖v‖/4) ε (i+2)):=by
    let v:=physicalPlaneDenseCenter un m.val
    by_cases z:v=0
    · exact Eventually.of_forall (fun _ h=>False.elim (h z))
    · exact (disk v (physicalPlaneDenseCenter_zero un m.val) z ε ep (i+2)).mono (fun _ d _=>d)
  exact Filter.eventually_all.mpr each

theorem shrinking_dense_disk_rows_force_entire_concentration_plane
    (s:PaperSurface) {n:E3} (un:‖n‖=1) {β:ℕ→ℝ} (bp:∀i,0<β i) (small:Tendsto β atTop (𝓝 0))
    (row:∀i,secondaryScaleDiskRow s un i (β i)):originalScalesRegularConcentrationPlane s β n:=by
  let R:=fun i:ℕ=>(i:ℝ)+1
  let z:=fun i=>R i • n
  let a:=fun i=>β i*R i
  have rp(i):0<R i:=by dsimp [R];positivity
  have norm(i):‖z i‖=R i:=by change ‖R i • n‖=_;rw [norm_smul,Real.norm_of_nonneg (rp i).le,un,mul_one]
  have sz(i):a i/‖z i‖=β i:=by rw [norm];exact mul_div_cancel_right₀ _ (rp i).ne'
  have high:Tendsto (fun i=>‖z i‖) atTop atTop:=by
    simp only [norm];exact tendsto_atTop_mono (f:=fun i:ℕ=>(i:ℝ)) (fun i=>by dsimp [R];linarith) tendsto_natCast_atTop_atTop
  have em(i:ℕ):equatorialSecondaryDiskEvent s a un i (z i) i:=by
    intro _ m v nz
    have existing:=row i m nz
    rw [sz i,norm];simpa only [R,one_div] using existing
  have reg:=selected_secondary_events_force_entire_regular_concentration_plane s un (fun i=>(norm i).symm ▸ rp i) high
    (fun i=>(sz i).symm ▸ bp i) (show Tendsto (fun i=>a i/‖z i‖) atTop (𝓝 0) by simpa only [sz] using small) em
  simpa only [sz] using reg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.secondaryScaleDiskRow_eventually
#print axioms TwoAxisHelicoid.Paper.shrinking_dense_disk_rows_force_entire_concentration_plane
