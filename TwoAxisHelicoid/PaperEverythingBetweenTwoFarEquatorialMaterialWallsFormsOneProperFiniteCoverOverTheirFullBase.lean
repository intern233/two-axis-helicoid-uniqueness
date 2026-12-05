import TwoAxisHelicoid.PaperPhysicalSheetBandCover
import TwoAxisHelicoid.PaperBothStrictInitialHeightBarriersExistOverTheSameTrueSemicircleAtEverySufficientlyLargeRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- The full coordinate plane for either possible concentration axis
has a global smooth complex parametrization with a continuous inverse. -/
theorem a_standard_equatorial_plane_has_an_everywhere_smooth_global_two_coordinate_parametrization
    {m:E3}(axis:m=e1 ∨ m=e3):
    ∃(J:ℂ→E3)(C:E3→ℂ),ContDiff ℝ ∞ J ∧ Continuous C ∧ ∀x,inner ℝ m x=0→J (C x)=x:=by
  rcases axis with rfl|rfl
  · let J:ℂ→E3:=fun z=>z.re • e3+z.im • e2
    let C:E3→L[ℝ]ℂ:=(spatialGraphProjection 2 1).comp surfaceCartesianEquiv.toContinuousLinearMap
    refine ⟨J,C,(Complex.reCLM.contDiff.smul contDiff_const).add (Complex.imCLM.contDiff.smul contDiff_const),C.continuous,?_⟩
    intro x h
    have z:x 0=0:=by simpa [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three] using h
    change (x 2) • e3+(x 1) • e2=x
    apply PiLp.ext;intro j;fin_cases j <;> simp [e3,e2,z]
  · let J:ℂ→E3:=fun z=>z.re • e1+z.im • e2
    let C:E3→L[ℝ]ℂ:=(spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap
    refine ⟨J,C,(Complex.reCLM.contDiff.smul contDiff_const).add (Complex.imCLM.contDiff.smul contDiff_const),C.continuous,?_⟩
    intro x h
    have z:x 2=0:=by simpa [inner_eq_dot,e3,dotProduct,Fin.sum_univ_three] using h
    change (x 0) • e1+(x 1) • e2=x
    apply PiLp.ext;intro j;fin_cases j <;> simp [e1,e2,z]

/-- All actual surface intersections enclosed between two given far
material walls form a proper covering with finite fibers, over the
entire parameter space (including a complete unbounded half plane).
No choice of a finite sheet family and no bound on sheet count is an
input. -/
theorem all_original_material_points_between_far_ordered_equatorial_walls_form_a_proper_finite_cover
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(_unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    ∃R>0,∀{I:Type*}[TopologicalSpace I][T2Space I],∀(b:C(I,E3))(lo hi:C(I,ℝ)),(∀i,inner ℝ m (b i)=0 ∧ R≤‖b i‖)→
      (∀i,lo i<hi i ∧ |lo i|≤‖b i‖ ∧ |hi i|≤‖b i‖)→
      (∀i,b i+lo i • m∈s.image ∧ b i+hi i • m∈s.image)→
      let D:Set (I×ℝ):={w|w.2∈Icc (lo w.1) (hi w.1) ∧ b w.1+w.2 • m∈s.image}
      let π:D→I:=fun w=>w.1.1
      IsProperMap π ∧ IsCoveringMap π ∧ ∀i,(π ⁻¹' {i}).Finite:=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨R,rp,trans⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  obtain ⟨J,C,sj,cc,proj⟩:=a_standard_equatorial_plane_has_an_everywhere_smooth_global_two_coordinate_parametrization axis
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have chart(q:s.carrier):let e:=chartAt ℂ q
      ContDiffAt ℝ ∞ (X ∘ e.symm) (e q) ∧ Injective (fderiv ℝ (X ∘ e.symm) (e q)) ∧ ∀v,inner ℝ (fderiv ℝ (X ∘ e.symm) (e q) v) (N q)=0:=by
    have h:=scaled_original_surface_smooth_normal_chart s orth zero_lt_one q
    simpa only [X,Function.comp_def,one_smul] using h
  refine ⟨R,rp,?_⟩
  intro I _ _ b lo hi good bounds hits D π
  have component(i:I):J (C (b i))=b i:=proj _ (good i).1
  have angle(i:I)(t:ℝ)(between:t∈Icc (lo i) (hi i))(p:s.carrier)(px:b i+t • m=X p):inner ℝ m (N p)≠0:=by
    have ti:|t|≤‖b i‖:=abs_le.mpr ⟨(abs_le.mp (bounds i).2.1).1.trans between.1,between.2.trans (abs_le.mp (bounds i).2.2).2⟩
    have ht:inner ℝ m (X p)=t:=by rw [←px,inner_add_right,(good i).1,zero_add,real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one]
    have rev:inner ℝ (X p) m=t:=by rw [real_inner_comm];exact ht
    have projected:fixedNormalProjection m (X p)=b i:=by rw [fixedNormalProjection_apply,projectedTangentVelocity,rev,←px,add_sub_cancel_right]
    exact trans ‖b i‖ (good i).2 p (by rw [projected];exact half_le_self (norm_nonneg _)) (by rw [projected];linarith only [norm_nonneg (b i)]) (by rw [ht];exact ti)
  have cover:=physical_normal_strip_finite_cover (Ω:=univ) isOpen_univ J (fun _=>m) X N emb sj.contDiffOn contDiffOn_const nc chart
    (γ:=C ∘ b) (cc.comp b.continuous) (fun _=>mem_univ _) (u:=lo) (v:=hi) lo.continuous hi.continuous (fun i=>(bounds i).1)
    (fun i=>by change J (C (b i))+lo i • m∈s.image;rw [component];exact (hits i).1)
    (fun i=>by change J (C (b i))+hi i • m∈s.image;rw [component];exact (hits i).2)
    (fun i t u p he=>angle i t u p (by change J (C (b i))+t • m=X p at he;simpa only [component] using he))
  let ProperCover:=fun (E:Set (I×ℝ))=>let p:E→I:=fun t=>t.1.1
    IsProperMap p ∧ IsCoveringMap p ∧ ∀i,(p ⁻¹' {i}).Finite
  let E:Set (I×ℝ):={w|w.2∈Icc (lo w.1) (hi w.1) ∧ J (C (b w.1))+w.2 • m∈range X}
  have equal:E=D:=by
    ext w
    change (w.2∈Icc (lo w.1) (hi w.1) ∧ J (C (b w.1))+w.2 • m∈range X) ↔ _
    rw [component]
    rfl
  have real:ProperCover E:=cover
  change ProperCover D
  rw [←equal];exact real
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_standard_equatorial_plane_has_an_everywhere_smooth_global_two_coordinate_parametrization
#print axioms TwoAxisHelicoid.Paper.all_original_material_points_between_far_ordered_equatorial_walls_form_a_proper_finite_cover

