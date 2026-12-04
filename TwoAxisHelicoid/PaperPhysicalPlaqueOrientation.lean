import TwoAxisHelicoid.PaperOrientedPlaqueSides
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff

def physicalPlaqueCoordinates (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ) (o y:E3):ℝ × ℂ:=
  (physicalPlaqueGap T v o y,physicalPlaqueParameter T o y)

theorem physicalPlaquePoint_continuousAt (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) {v:ℂ→ℝ} (o:E3)
    (p:ℝ × ℂ) (hv:ContinuousAt v p.2):ContinuousAt (physicalPlaquePoint T v o) p:=by
  have cg:ContinuousAt (graphCartesianPoint v) p:=by
    apply continuousAt_pi.mpr
    intro j
    fin_cases j
    · exact Complex.continuous_re.continuousAt.comp continuous_snd.continuousAt
    · exact Complex.continuous_im.continuousAt.comp continuous_snd.continuousAt
    · exact (hv.comp continuous_snd.continuousAt).add continuous_fst.continuousAt
  exact (coordinateToEuclidean.continuous.continuousAt.comp
    (T.continuous.continuousAt.comp cg)).add continuousAt_const

theorem physicalPlaqueCoordinates_continuousAt (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) {v:ℂ→ℝ} (o y:E3)
    (hv:ContinuousAt v (physicalPlaqueParameter T o y)):ContinuousAt (physicalPlaqueCoordinates T v o) y:=by
  have cf:Continuous (fun y=>T.symm (surfaceCartesianEquiv (y-o))):=
    T.symm.continuous.comp (surfaceCartesianEquiv.continuous.comp (continuous_id.sub continuous_const))
  have cp:Continuous (physicalPlaqueParameter T o):=(spatialGraphProjection 0 1).continuous.comp cf
  exact (((continuous_apply 2 |>.comp cf).continuousAt.sub (hv.comp cp.continuousAt))).prodMk cp.continuousAt

theorem physicalPlaquePoint_origin (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) {v:ℂ→ℝ} (v0:v 0=0) (o:E3):
    physicalPlaquePoint T v o 0=o:=by simp [physicalPlaquePoint,graphCartesianPoint,v0]

theorem physicalPlaqueCoordinates_origin (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) {v:ℂ→ℝ} (v0:v 0=0) (o:E3):
    physicalPlaqueCoordinates T v o o=0:=by
  have h:=physicalPlaquePoint_coordinates T v o 0
  rw [physicalPlaquePoint_origin T v0] at h
  exact h

/-- The two defining gaps of smoothly parametrized coincident graph germs
assign opposite signs to the same pair of points, up to one orientation. -/
theorem coincident_physical_plaque_orientation (T B:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v w:ℂ→ℝ) (o:E3)
    (v0:v 0=0) (w0:w 0=0) (cv:∀ᶠ z in 𝓝 (0:ℂ),ContinuousAt v z)
    (cw:∀ᶠ z in 𝓝 (0:ℂ),ContinuousAt w z)
    (germ:Filter.map (physicalPlaqueGraph T v o) (𝓝 0)=Filter.map (physicalPlaqueGraph B w o) (𝓝 0)) :
    ∃ τ:ℝ,(τ=1 ∨ τ= -1) ∧ ∀ᶠ y in 𝓝 o,physicalPlaqueGap B w o y≠0 →
      0<τ*physicalPlaqueGap B w o y*physicalPlaqueGap T v o y := by
  let Z:=physicalPlaquePoint B w o
  let C:=physicalPlaqueCoordinates B w o
  let G:=physicalPlaqueGap T v o ∘ Z
  have z0:Z 0=o:=physicalPlaquePoint_origin B w0 o
  have c0:C o=0:=physicalPlaqueCoordinates_origin B w0 o
  have contZ:Tendsto Z (𝓝 0) (𝓝 o):=z0 ▸ (physicalPlaquePoint_continuousAt B o 0 cw.self_of_nhds).tendsto
  have contC:Tendsto C (𝓝 o) (𝓝 0):=by
    have h:ContinuousAt C o:=by
      apply physicalPlaqueCoordinates_continuousAt
      simpa only [physicalPlaqueParameter,sub_self,map_zero] using cw.self_of_nhds
    have ht:=h.tendsto
    rwa [c0] at ht
  have h:=coincident_plaque_zero_sets_in_ambient_neighborhood T B v w o germ
  have pZ:Tendsto (physicalPlaqueParameter T o ∘ Z) (𝓝 0) (𝓝 0):=(physicalPlaqueParameter_tends_to_center T o).comp contZ
  have regular:∀ᶠ p in 𝓝 (0:ℝ × ℂ),ContinuousAt G p ∧ (G p=0 ↔ p.1=0):=by
    filter_upwards [contZ.eventually h,pZ.eventually cv, (continuous_snd.tendsto (0:ℝ × ℂ)).eventually cw] with p zeros vcont wcont
    have vc':ContinuousAt (physicalPlaqueGap T v o) (Z p):=continuous_fst.continuousAt.comp (physicalPlaqueCoordinates_continuousAt T o (Z p) vcont)
    refine ⟨vc'.comp (physicalPlaquePoint_continuousAt B o p wcont),?_⟩
    exact zeros.trans (by rw [show physicalPlaqueGap B w o (Z p)=p.1 from congrArg Prod.fst (physicalPlaquePoint_coordinates B w o p)])
  let ray:=fun t:ℝ=>C (physicalPlaquePoint T v o (t,0))
  have tr:Tendsto ray (𝓝 0) (𝓝 0):=by
    apply contC.comp
    have cz:=physicalPlaquePoint_continuousAt T o (0:ℝ × ℂ) cv.self_of_nhds
    have ct:Tendsto (fun t:ℝ=>(t,(0:ℂ))) (𝓝 0) (𝓝 0):=tendsto_id.prodMk_nhds tendsto_const_nhds
    have h:=cz.tendsto.comp ct
    rw [physicalPlaquePoint_origin T v0 o] at h
    exact h
  have rayvalue(t:ℝ):G (ray t)=t:=by
    change physicalPlaqueGap T v o (physicalPlaquePoint B w o (physicalPlaqueGap B w o _,physicalPlaqueParameter B o _))=t
    rw [physicalPlaquePoint_inverse]
    exact congrArg Prod.fst (physicalPlaquePoint_coordinates T v o (t,0))
  have pos:∃ᶠ p in 𝓝 (0:ℝ × ℂ),0<G p:=by
    intro no
    exact frequently_gt_nhds (0:ℝ) ((tr.eventually no).mono (fun t ht h'=>ht (by change 0<G (ray t);rwa [rayvalue])))
  have neg:∃ᶠ p in 𝓝 (0:ℝ × ℂ),G p<0:=by
    intro no
    exact frequently_lt_nhds (0:ℝ) ((tr.eventually no).mono (fun t ht h'=>ht (by change G (ray t)<0;rwa [rayvalue])))
  obtain ⟨τ,ts,rel⟩:=oriented_sides_of_hyperplane_zero_germ G regular pos neg
  refine ⟨τ,ts,?_⟩
  filter_upwards [contC.eventually rel] with y hy
  intro hn
  have k:=hy hn
  change 0<τ*physicalPlaqueGap B w o y*physicalPlaqueGap T v o (physicalPlaquePoint B w o _) at k
  rwa [show physicalPlaquePoint B w o (C y)=y from physicalPlaquePoint_inverse B w o y] at k

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.coincident_physical_plaque_orientation
