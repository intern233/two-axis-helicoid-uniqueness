import TwoAxisHelicoid.PaperCrossingJoinedRegularCircle

/-! Positive scaling of genuine tangent loops and intrinsic chart velocity. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

section
variable {X : Type} [TopologicalSpace X]

theorem generalPathEdgeClass_congr_points {a b c d : X} {p : Path a b} {q : Path c d}
    (h : ∀ t,p t=q t) : generalPathEdgeClass p = generalPathEdgeClass q := by
  have ha := p.source.symm.trans ((h 0).trans q.source)
  have hb := p.target.symm.trans ((h 1).trans q.target)
  subst c; subst d
  rw [show p=q from Path.ext (funext h)]

/-- A freely moving base point is allowed. This is proved in the actual singular complex
by the two boundary routes of the parameter square. -/
theorem geometricLoopHomologyClass_free_homotopy {a b : X} (p : Path a a) (q : Path b b)
    (F : C(unitInterval × unitInterval,X))
    (start : ∀ t,F (0,t)=p t) (finish : ∀ t,F (1,t)=q t)
    (closed : ∀ s,F (s,0)=F (s,1)) : geometricLoopHomologyClass p=geometricLoopHomologyClass q := by
  let h (i : unitInterval) : Path ((i,0) : unitInterval × unitInterval) (i,1) :=
    ⟨⟨fun t=>(i,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
  let v (i : unitInterval) : Path ((0,i) : unitInterval × unitInterval) (1,i) :=
    ⟨⟨fun t=>(t,i),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
  let _ : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  have hom := (SimplyConnectedSpace.paths_homotopic ((h 0).trans (v 1)) ((v 0).trans (h 1))).map F
  simp only [Path.map_trans] at hom
  have e := generalPathEdgeClass_homotopic hom
  simp only [generalPathEdgeClass_trans] at e
  have hw : generalPathEdgeClass ((v 1).map F.continuous)=generalPathEdgeClass ((v 0).map F.continuous) :=
    generalPathEdgeClass_congr_points (fun t=>(closed t).symm)
  rw [generalPathEdgeClass_congr_points (p:=(h 0).map F.continuous) (q:=p) start,
      generalPathEdgeClass_congr_points (p:=(h 1).map F.continuous) (q:=q) finish,hw] at e
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [generalLoopClass_opcycles,generalLoopClass_opcycles]
  calc
    generalPathEdgeClass p = generalPathEdgeClass p+generalPathEdgeClass ((v 0).map F.continuous)-generalPathEdgeClass ((v 0).map F.continuous) := by abel
    _ = generalPathEdgeClass q := by rw [e]; abel
end

section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def scaleNonzeroTangent (a : ℝ) (ha : a≠0) (v : SurfaceNonzeroTangent Y) : SurfaceNonzeroTangent Y :=
  ⟨⟨v.1.1,(a:ℂ) • v.1.2⟩,smul_ne_zero (Complex.ofReal_ne_zero.mpr ha) v.2⟩

theorem continuous_scaleNonzeroTangent {X : Type} [TopologicalSpace X] (a : X → ℝ) (ha : Continuous a)
    (nz : ∀ x,a x≠0) (v : X → SurfaceNonzeroTangent Y) (hv : Continuous v) :
    Continuous (fun x=>scaleNonzeroTangent (a x) (nz x) (v x)) := by
  let w := fun x=> (v x).1
  have cw : Continuous w := continuous_subtype_val.comp hv
  let b := fun x => (w x).1
  have cb : Continuous b := (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℂ))).comp cw
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro x
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) (b x)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨cb.continuousAt,?_⟩
  have ev : ∀ᶠ z in 𝓝 x,b z∈e.baseSet := cb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..))
  have c := ((FiberBundle.continuousAt_totalSpace ℂ _).mp (cw.continuousAt (x:=x))).2
  have hs := (Complex.continuous_ofReal.comp ha).continuousAt.smul c
  apply hs.congr_of_eventuallyEq
  filter_upwards [ev] with z hz
  change (e ⟨b z,(a z:ℂ) • (w z).2⟩).2=(a z:ℂ) • (e (w z)).2
  rw [e.apply_eq_prod_continuousLinearEquivAt ℂ (b z) hz,e.apply_eq_prod_continuousLinearEquivAt ℂ (b z) hz]
  exact map_smul _ _ _

def nonzeroTangentScaleMap (a : ℝ) (h : a≠0) : C(SurfaceNonzeroTangent Y,SurfaceNonzeroTangent Y) :=
  ⟨scaleNonzeroTangent a h,continuous_scaleNonzeroTangent (fun _=>a) continuous_const (fun _=>h) id continuous_id⟩

/-- Positive rescaling of every velocity of a genuine closed tangent path preserves its
actual singular H₁ class, including loops whose base point also moves under the scaling. -/
theorem geometricLoopHomologyClass_positive_tangent_scale (a : ℝ) (ha : 0<a)
    {v : SurfaceNonzeroTangent Y} (p : Path v v) :
    geometricLoopHomologyClass (p.map (nonzeroTangentScaleMap (Y:=Y) a ha.ne').continuous)=geometricLoopHomologyClass p := by
  let L := fun z : unitInterval × unitInterval => (1-z.1.1)*a+z.1.1
  have lp (z : unitInterval × unitInterval) : 0<L z := by
    change 0<(1-z.1.1)*a+z.1.1
    rcases z.1.2.1.eq_or_lt with eq|pos
    · rw [←eq]; simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr z.1.2.2) ha.le) pos
  let F : C(unitInterval × unitInterval,SurfaceNonzeroTangent Y) :=
    ⟨fun z=>scaleNonzeroTangent (L z) (lp z).ne' (p z.2),
      continuous_scaleNonzeroTangent L (by unfold L; fun_prop) (fun z=>(lp z).ne')
        (fun z=>p z.2) (p.continuous.comp continuous_snd)⟩
  apply geometricLoopHomologyClass_free_homotopy _ p F
  · intro t
    apply Subtype.ext
    change (⟨(p t).1.1,((L (0,t):ℝ):ℂ) • (p t).1.2⟩ : TangentBundle 𝓘(ℂ) Y)=⟨(p t).1.1,(a:ℂ) • (p t).1.2⟩
    simp [L]
  · intro t
    apply Subtype.ext
    change (⟨(p t).1.1,((L (1,t):ℝ):ℂ) • (p t).1.2⟩ : TangentBundle 𝓘(ℂ) Y)=(p t).1
    simp [L]
  · intro t
    change scaleNonzeroTangent (L (t,0)) (lp _).ne' (p 0)=scaleNonzeroTangent (L (t,1)) (lp _).ne' (p 1)
    rw [p.source,p.target]

/-- The actual preferred-chart surface velocity in a fixed tangent trivialization equals
the derivative in that fixed surface chart, for an arbitrary parameterized germ. -/
theorem actual_curve_germ_tangent_chart {f : ℝ → Y} {t : ℝ} (hf : SmoothRegularSurfaceGerm f t)
    (y : Y) (mem : f t∈(chartAt ℂ y).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y
      (⟨f t,deriv (chartAt ℂ (f t) ∘ f) t⟩ : TangentBundle 𝓘(ℂ) Y)).2=deriv (chartAt ℂ y ∘ f) t := by
  let cy := chartAt ℂ (f t)
  let g := chartAt ℂ y ∘ cy.symm
  let r := cy ∘ f
  have hr : ContDiffAt ℝ ∞ r t := (contMDiffAt_iff_target.mp hf.smooth).2.contDiffAt
  have hg : ContDiffAt ℂ ω g (r t) := chart_transition_holomorphic_at mem
  have d := ((hg.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hr.differentiableAt (by simp)).hasDerivAt
  have eq : chartAt ℂ y ∘ f =ᶠ[𝓝 t] g ∘ r := by
    filter_upwards [hf.smooth.continuousAt (cy.open_source.mem_nhds (mem_chart_source ℂ (f t)))] with z hz
    exact congrArg (chartAt ℂ y) (cy.left_inv hz).symm
  rw [eq.deriv_eq,d.deriv]
  change (tangentBundleCore 𝓘(ℂ) Y).coordChange (achart ℂ (f t)) (achart ℂ y) (f t) (deriv r t)=fderiv ℂ g (r t) (deriv r t)
  simp [tangentBundleCore,g,r,cy,fderivWithin_univ]
end
end TwoAxisHelicoid.Paper
