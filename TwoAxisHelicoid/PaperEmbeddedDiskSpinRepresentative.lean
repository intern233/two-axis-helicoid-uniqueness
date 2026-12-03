import TwoAxisHelicoid.PaperSphereSpinParity
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! Actual smooth embedded representatives for the zero spin-homology class. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Topology Bundle Filter
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000

/-- A genuine smooth embedded regular circle in every nonempty open planar set. -/
theorem regular_circle_in_plane_domain (S : TopologicalSpace.Opens ℂ) (p : S) :
    ∃ u : C(OrientationCircle,S), IsEmbedding u ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => u (t : OrientationCircle)) ∧
      ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0 := by
  obtain ⟨ε,hε,hi⟩ := Metric.isOpen_iff.mp S.isOpen p.1 p.2
  let r := ε/2
  have hr : 0<r := half_pos hε
  let g := fun t : OrientationCircle => p.1+(r:ℂ)*(AddCircle.toCircle t : ℂ)
  have ig (t : OrientationCircle) : g t ∈ S := by
    apply hi
    rw [mem_ball,dist_eq_norm]
    change ‖p.1+(r:ℂ)*(AddCircle.toCircle t : ℂ)-p.1‖ < ε
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    simp only [Circle.norm_coe,mul_one]
    exact half_lt_self hε
  have cg : Continuous g := continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp AddCircle.continuous_toCircle))
  let u : C(OrientationCircle,S) := ⟨fun t => ⟨g t,ig t⟩,cg.subtype_mk _⟩
  have emb : IsEmbedding u := (u.continuous.isClosedEmbedding (fun a b h => by
    have h' : g a=g b := congrArg Subtype.val h
    change p.1+(r:ℂ)*_=p.1+(r:ℂ)*_ at h'
    apply AddCircle.injective_toCircle (one_ne_zero : (1:ℝ)≠0)
    exact Subtype.ext ((mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')) (add_left_cancel h')))).isEmbedding
  let k := 2*Real.pi
  have hk : 0<k := Real.two_pi_pos
  have parameter (t : ℝ) : g (t : OrientationCircle)=circleMap p.1 r (k*t) := by
    change p.1+(r:ℂ)*(AddCircle.toCircle (t : OrientationCircle) : ℂ)=_
    rw [AddCircle.toCircle_apply_mk,div_one]
    rfl
  have gparam : (fun t : ℝ => g (t : OrientationCircle))=circleMap p.1 r ∘ (fun t : ℝ => k*t) :=
    funext parameter
  refine ⟨u,emb,?_,?_⟩
  · apply (ContMDiff.subtypeVal_comp_iff S _).mp
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => g (t : OrientationCircle))
    rw [gparam]
    exact ((contDiff_circleMap p.1 r).comp (contDiff_const.mul contDiff_id)).contMDiff
  · intro t
    change deriv (fun s : ℝ => g (s : OrientationCircle)) t ≠ 0
    rw [gparam]
    have h := (hasDerivAt_circleMap p.1 r (k*t)).scomp t ((hasDerivAt_id t).const_mul k)
    change deriv (circleMap p.1 r ∘ (fun t : ℝ => k*t)) t ≠ 0
    rw [h.deriv]
    have hvel : circleMap 0 r (k*t)*Complex.I ≠ 0 := by
      rw [← deriv_circleMap (p.1) r (k*t)]
      exact deriv_circleMap_ne_zero hr.ne'
    exact smul_ne_zero (mul_ne_zero hk.ne' one_ne_zero) hvel


/-- Every open neighborhood in a Riemann surface contains a smaller disk neighborhood, with
an explicit topological plane marking. -/
theorem surface_disk_neighborhood {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (W : TopologicalSpace.Opens Y) (y : Y) (hy : y∈W) :
    ∃ U : TopologicalSpace.Opens Y, y∈U ∧ U≤W ∧ Nonempty (U ≃ₜ ℂ) := by
  let e := (chartAt ℂ y).restrOpen W W.isOpen
  have he : y∈e.source := ⟨mem_chart_source ℂ y,hy⟩
  obtain ⟨r,hr,inc⟩ := Metric.isOpen_iff.mp e.open_target (e y) (e.map_source he)
  let k := (e.symm.restrOpen (ball (e y) r) isOpen_ball).symm
  let U : TopologicalSpace.Opens Y := ⟨k.source,k.open_source⟩
  have eq : k.target=ball (e y) r := by
    change e.target ∩ ball (e y) r = _
    exact inter_eq_right.mpr inc
  let h := OpenPartialHomeomorph.univBall (E:=ℂ) (e y) r
  let fromPlane : ℂ ≃ₜ (ball (e y) r) := (Homeomorph.Set.univ ℂ).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E:=ℂ) (e y) r).symm).trans
      (h.toHomeomorphSourceTarget.trans (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (E:=ℂ) (e y) hr))))
  exact ⟨U,⟨he,mem_ball_self hr⟩,fun z h => h.1.2,
    ⟨k.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr eq).trans fromPlane.symm)⟩⟩

section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (hμ : IsSurfaceSpinSquare E μ)

/-- A disk subdomain of an arbitrary Riemann surface accounts for zero winding in its
ambient surface and zero in its actual singular homology. -/
theorem topological_disk_curve_ambient_zero (U : TopologicalSpace.Opens Y) (T : U ≃ₜ ℂ)
    (u : C(OrientationCircle,U)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0) :
    let v := (openSubsetContinuousInclusion U).comp u
    let sm := ((openSubsetRealInclusion U).contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp smooth
    geometricCircleHomologyClass v = 0 ∧ surfaceCurveSpinValue E μ hμ v sm regular = 0 := by
  intro v sm
  let _ : ContractibleSpace U := T.contractibleSpace
  let _ := geometricSingularH1_subsingleton_of_simplyConnected (Y:=U)
  constructor
  · rw [← geometricCircleHomologyClass_map]
    rw [Subsingleton.elim (geometricCircleHomologyClass u) 0]
    exact map_zero (geometricSingularH1Map (openSubsetContinuousInclusion U)).hom
  · exact (paper_lemma_8_2_part_3_general_surface_curve U E μ hμ u smooth regular).trans
      (topological_plane_curve_spin_zero _ _ _ T u embedded smooth regular)

theorem topological_disk_embedded_representative (U : TopologicalSpace.Opens Y) (T : U ≃ₜ ℂ) :
    ∃ v : C(OrientationCircle,Y), IsEmbedding v ∧ (∀ t, v t ∈ U) ∧
      ∃ sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => v (t : OrientationCircle)),
      ∃ reg : ∀ t : ℝ, surfaceCurveVelocity v t ≠ 0,
      geometricCircleHomologyClass v=0 ∧ surfaceCurveSpinValue E μ hμ v (sm.of_le (by simp)) reg=0 := by
  obtain ⟨f,hi,hh⟩ := topological_plane_univalent_of_compact_coordinates T
    (topological_plane_has_compact_coordinates T)
  obtain ⟨S,D,_⟩ := biholomorphic_coordinate_range hi (univalent_surface_local_biholomorphism hh hi)
  obtain ⟨a,ea,sa,ra⟩ := regular_circle_in_plane_domain S (D (T.symm 0))
  let vU : C(OrientationCircle,U) := (⟨D.symm,D.symm.continuous⟩ : C(S,U)).comp a
  have ev : IsEmbedding vU := D.symm.toHomeomorph.isEmbedding.comp ea
  have sv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => vU (t : OrientationCircle)) :=
    ((complex_contMDiff_real D.symm.contMDiff).of_le le_top).comp sa
  obtain ⟨_,rv,_⟩ := paper_lemma_8_2_part_5_general_surface_curve D.symm
    (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ) (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ)
    a (sa.of_le (by simp)) ra
  let v := (openSubsetContinuousInclusion U).comp vU
  have embv : IsEmbedding v := IsEmbedding.subtypeVal.comp ev
  have sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => v (t : OrientationCircle)) :=
    (openSubsetRealInclusion U).contMDiff.comp sv
  exact ⟨v,embv,fun t => (vU t).2,sm,rv,topological_disk_curve_ambient_zero E μ hμ U T vU ev (sv.of_le (by simp)) rv⟩
/-- In every prescribed open neighborhood of every Riemann surface carrying a spin line,
zero in actual singular H₁ is represented by a smooth embedded regular circle whose
spin quadratic winding is zero. Both the curve and its containing disk are constructed. -/
theorem surface_embedded_zero_spin_representative (W : TopologicalSpace.Opens Y) (y : Y) (hy : y∈W) :
    ∃ v : C(OrientationCircle,Y), IsEmbedding v ∧ (∀ t, v t ∈ W) ∧
      ∃ sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => v (t : OrientationCircle)),
      ∃ reg : ∀ t : ℝ, surfaceCurveVelocity v t ≠ 0,
      geometricCircleHomologyClass v=0 ∧ surfaceCurveSpinValue E μ hμ v (sm.of_le (by simp)) reg=0 := by
  obtain ⟨U,_,inc,⟨T⟩⟩ := surface_disk_neighborhood W y hy
  obtain ⟨v,e,hin,sm,reg,h₁,h₂⟩ := topological_disk_embedded_representative E μ hμ U T
  exact ⟨v,e,fun t => inc (hin t),sm,reg,h₁,h₂⟩

/-- Every class on a marked compact sphere has a smooth embedded regular closed curve
representative, with the winding value of Definition 8.1(4). -/
theorem sphereSpinQuadratic_has_smooth_embedded_representative (T : Y ≃ₜ OnePoint ℂ)
    (c : geometricSingularH1 Y) :
    ∃ v : C(OrientationCircle,Y), IsEmbedding v ∧
      ∃ sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => v (t : OrientationCircle)),
      ∃ reg : ∀ t : ℝ, surfaceCurveVelocity v t ≠ 0,
      geometricCircleHomologyClass v=c ∧
      sphereSpinQuadratic T c=surfaceCurveSpinValue E μ hμ v (sm.of_le (by simp)) reg := by
  let _ := sphereMarked_simplyConnected ⟨T⟩
  let _ := geometricSingularH1_subsingleton_of_simplyConnected (Y:=Y)
  obtain ⟨v,emb,_,sm,reg,_,hv⟩ := surface_embedded_zero_spin_representative E μ hμ ⊤ (T.symm OnePoint.infty) trivial
  exact ⟨v,emb,sm,reg,Subsingleton.elim _ _,hv.symm⟩

end

end TwoAxisHelicoid.Paper
