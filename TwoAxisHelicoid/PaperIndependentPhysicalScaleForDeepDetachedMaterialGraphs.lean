import TwoAxisHelicoid.PaperNoncoreDiskTangentApproximation
import TwoAxisHelicoid.PaperTrueProjectionOfScaledNoncoreDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A genuine graph based at a point detached from the compact core, written
at any positive observation scale, including scales at which its center
converges to the singular origin. -/
theorem detached_material_graph_in_arbitrary_physical_scale:
    ∃e C:ℝ,0<e ∧ 0<C ∧ ∀(s:PaperSurface)(core:s.carrier){N:E3→E3},IsGeometricUnitNormalField s.image N→
    let X:=coordinateToEuclidean ∘ s.position
    ∃B>0,∀(a R T:ℝ)(p:s.carrier),0<a→B≤R→0<T→
      p∉connectedComponentIn (X ⁻¹' ball 0 R) core→
      let Y:=fun w=>a • X w
      let m:=N (X p)
      ‖Y p‖+4*T<e*(a*R)→4*C*T/(a*R)≤1/4→
      ∃f:E3→s.carrier,f 0=p ∧ ContinuousOn f (ball 0 T) ∧
        ∀u∈ball 0 T,inner ℝ u m=0→
          f u∈connectedComponentIn (X ⁻¹' ball 0 R) p ∧
          dist (Y (f u)) (Y p+u)≤16*C/(a*R)*‖u‖^2 ∧
          ‖N (X (f u))-m‖≤4*C/(a*R)*‖u‖ ∧ fixedNormalProjection m (Y (f u)-Y p)=u:=by
  obtain ⟨e,C,ep,_,cp,th⟩:=original_noncore_piece_has_large_flat_tangent_marks
  refine ⟨e,C,ep,cp,?_⟩
  intro s core N normal X
  obtain ⟨B,bp,rows⟩:=th s core normal
  refine ⟨B,bp,?_⟩
  intro a R T p ap big tp miss Y m room angle
  have rp:=bp.trans_le big
  have na:‖Y p‖=a*‖X p‖:=by change ‖a • X p‖=_;rw [norm_smul,Real.norm_of_nonneg ap.le]
  have space:‖X p‖+4*(a⁻¹*T)<e*R:=by
    apply lt_of_mul_lt_mul_left (a:=a)
    rw [na] at room
    convert room using 1 <;> field_simp
    exact ap.le
  have tilt:4*(C/R)*(a⁻¹*T)≤1/4:=by
    convert angle using 1
    field_simp
  obtain ⟨g,g0,gc,graph⟩:=rows R big p miss _ (mul_pos (inv_pos.mpr ap) tp) space tilt
  let f:=fun u:E3=>g (a⁻¹ • u)
  have maps:MapsTo (fun u:E3=>a⁻¹ • u) (ball 0 T) (ball 0 (a⁻¹*T)):=by
    intro u hu
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ap.le)]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) (inv_pos.mpr ap)
  refine ⟨f,by change g (a⁻¹ • (0:E3))=p;simpa only [smul_zero] using g0,
    gc.comp (continuous_id.const_smul a⁻¹).continuousOn maps,?_⟩
  intro u hu ort
  have cancel:a • (a⁻¹ • u)=u:=by rw [smul_smul,mul_inv_cancel₀ ap.ne',one_smul]
  obtain ⟨inV,flat,turn,pr⟩:=graph _ (maps hu) (by rw [real_inner_smul_left,show inner ℝ u (N (X p))=0 from ort,mul_zero])
  have normInv:‖a⁻¹ • u‖=a⁻¹*‖u‖:=by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ap.le)]
  rw [normInv] at flat turn
  have eq:dist (Y (f u)) (Y p+u)=a*dist (X (f u)) (X p+a⁻¹ • u):=by
    change dist (a • X (f u)) (a • X p+u)=_
    rw [←cancel,←smul_add,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg ap.le,←dist_eq_norm,cancel]
  refine ⟨inV,?_,turn.trans_eq (by field_simp),?_⟩
  · rw [eq]
    exact (mul_le_mul_of_nonneg_left flat ap.le).trans_eq (by field_simp)
  · change fixedNormalProjection m (a • X (f u)-a • X p)=u
    rw [←smul_sub,map_smul,show fixedNormalProjection m (X (f u)-X p)=a⁻¹ • u from pr,cancel]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.detached_material_graph_in_arbitrary_physical_scale

