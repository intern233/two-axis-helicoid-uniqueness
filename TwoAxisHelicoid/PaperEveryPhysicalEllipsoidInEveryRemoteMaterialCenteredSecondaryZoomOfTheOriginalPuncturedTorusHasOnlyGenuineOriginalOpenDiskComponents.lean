import TwoAxisHelicoid.PaperOffOriginPhysicalEllipsoidDiskComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Each fixed physical ellipsoid of a recentered secondary blowup has only original disk components, independent of its vertical thickness. -/
theorem all_ellipsoid_components_on_a_shrinking_secondary_zoom_outside_the_original_topological_core_are_true_open_disks
    {ι:Type*}(s:PaperSurface){l:Filter ι}{a t:ι→ℝ}{o:ι→E3}{w:E3}
    (T:E3≃L[ℝ]E3)(ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0))
    (nz:w≠0)(ow:Tendsto o l (𝓝 w))(x:E3)(R:ℝ):
    let X:=T ∘ coordinateToEuclidean ∘ s.position
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • X q-T (o i))
    ∀ᶠ i in l,∀p:s.carrier,Z i p∈ball x R →
      Nonempty (connectedComponentIn ((Z i) ⁻¹' ball x R) p ≃ₜ complexUnitDisk):=by
  intro X Z
  obtain ⟨B,_,disks⟩:=paper_all_ellipsoid_components_outside_core_are_open_disks s T
  let c:=fun i=>T (o i)+t i • x
  have cLim:Tendsto c l (𝓝 (T w)):=by simpa [c,Function.comp_def] using (T.continuous.continuousAt.tendsto.comp ow).add (tz.smul_const x)
  have nonzero:T w≠0:=fun e=>nz (T.injective (e.trans T.map_zero.symm))
  have rLim:Tendsto (fun i=>a i*B+t i*R) l (𝓝 0):=by simpa using (az.mul_const B).add (tz.mul_const R)
  filter_upwards [rLim.eventually_lt cLim.norm (norm_pos_iff.mpr nonzero)] with i clear
  have pfar:B+(t i*R)/a i≤‖(a i)⁻¹ • c i‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ap i)),inv_mul_eq_div,le_div_iff₀ (ap i),add_mul,div_mul_cancel₀ _ (ap i).ne']
    linarith only [clear]
  have eq(q:s.carrier):Z i q - x=(a i/t i) • (X q-(a i)⁻¹ • c i):=by
    dsimp only [Z,c]
    rw [smul_sub,smul_sub,smul_smul,smul_smul,div_mul_eq_mul_div, mul_inv_cancel₀ (ap i).ne',one_div,smul_add,smul_smul,inv_mul_cancel₀ (tp i).ne',one_smul,div_eq_inv_mul]
    abel
  have pre:((Z i) ⁻¹' ball x R)=X ⁻¹' ball ((a i)⁻¹ • c i) (t i*R/a i):=by
    ext q
    simp only [mem_preimage,mem_ball,dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (ap i) (tp i)),lt_div_iff₀ (ap i)]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (tp i)]
    constructor <;> intro h <;> linarith only [h]
  intro p pin
  have pin':p∈X ⁻¹' ball ((a i)⁻¹ • c i) (t i*R/a i):=by rw [←pre];exact pin
  obtain ⟨D⟩:=disks _ _ pfar p pin'
  exact ⟨(Homeomorph.setCongr (congrArg (fun A=>connectedComponentIn A p) pre)).trans D⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_ellipsoid_components_on_a_shrinking_secondary_zoom_outside_the_original_topological_core_are_true_open_disks
