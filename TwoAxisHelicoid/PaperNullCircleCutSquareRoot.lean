import TwoAxisHelicoid.PaperUniqueGeometricIntersectionForm
import TwoAxisHelicoid.PaperDoubleCoverPullbackLift

/-! A null-homologous smooth embedded circle has a genuine square root of
its global collar cut. On the whole normal cylinder the lift has an explicit
half-angle formula with a single sign independent of the central parameter. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory AlgebraicTopology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

theorem SpinAnnularCollar.cut_normal {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)
    (q : OrientationCircle) {r : ℝ} (m : r∈Icc (-1:ℝ) 1) :
    K.cut (K.chart (q,r))=((r/2:ℝ):OrientationCircle) := by
  have mem : (q,r)∈K.chart.source := K.source ⟨mem_univ _,m⟩
  change K.cutFun _=_
  rw [SpinAnnularCollar.cutFun,ite_eq_left (K.chart.map_source mem),K.chart.left_inv mem]
  simp only [spinCollarCutCoordinate,min_eq_right m.2,max_eq_right m.1]

omit [T2Space Y] in
theorem circle_cut_lift_of_zero [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (f : C(Y,OrientationCircle)) (zero : geometricSingularH1Map f ≫ spinOrientationDegreeCharacter=0) :
    ∃ s : C(Y,Circle),∀ y,(s y)^2=AddCircle.toCircle (f y) := by
  let M := doubleCoverMonodromyH1 (fun u : Circle=>u^2) circle_square_isCoveringMap circle_square_surjective
    (τ:=circleAntipode) Circle.neg_ne_self circle_square_fibers
  have comp : geometricSingularH1Map (spinOrientationCircleToCircle.comp f)=
      geometricSingularH1Map f ≫ geometricSingularH1Map spinOrientationCircleToCircle :=
    ((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map_comp (TopCat.ofHom f) (TopCat.ofHom spinOrientationCircleToCircle)
  have van : geometricSingularH1Map (spinOrientationCircleToCircle.comp f) ≫ M=0 := by
    rw [comp,Category.assoc]
    exact zero
  obtain ⟨s,eq⟩ := (doubleCover_mapped_lift_iff (fun u : Circle=>u^2) circle_square_isCoveringMap circle_square_surjective
    (τ:=circleAntipode) Circle.neg_ne_self circle_square_fibers (spinOrientationCircleToCircle.comp f)).mpr van
  exact ⟨s,fun y=>congrFun eq y⟩

theorem SpinAnnularCollar.lift_normal_formula {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)
    (s : C(Y,Circle)) (hs : ∀ y,(s y)^2=AddCircle.toCircle (K.cut y)) :
    ∃ σ : Circle,(σ=1 ∨ σ= -1) ∧ ∀ (q : OrientationCircle) (r : ℝ),r∈Icc (-1:ℝ) 1 →
      s (K.chart (q,r))=σ*Circle.exp (Real.pi*r/2) := by
  let : ConnectedSpace (Icc (-1:ℝ) 1) := Subtype.connectedSpace ⟨nonempty_Icc.mpr (by norm_num),isPreconnected_Icc⟩
  let C : OrientationCircle × Icc (-1:ℝ) 1 → Y := fun a=>K.chart (a.1,a.2.1)
  have cc : Continuous C := K.chart.continuousOn.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun a=>K.source ⟨mem_univ _,a.2.2⟩)
  let b : OrientationCircle × Icc (-1:ℝ) 1 := (0,⟨0,by norm_num⟩)
  let σ := s (C b)
  have sqσ : σ^2=1 := by
    change (s (K.chart ((0:OrientationCircle),(0:ℝ))))^2=1
    rw [hs,K.cut_normal _ (by norm_num)]
    simp
  have sign : σ=1 ∨ σ= -1 := (circle_square_fibers σ 1).mp (by simpa using sqσ)
  let g : OrientationCircle × Icc (-1:ℝ) 1 → Circle := fun a=>σ*Circle.exp (Real.pi*a.2.1/2)
  have cg : Continuous g := by dsimp [g];fun_prop
  have same : (fun a : OrientationCircle × Icc (-1:ℝ) 1=>s (C a))=g := by
    apply circle_square_isCoveringMap.eq_of_comp_eq (s.continuous.comp cc) cg (a := b)
    · funext a
      change (s (K.chart (a.1,a.2.1)))^2=(σ*Circle.exp (Real.pi*a.2.1/2))^2
      rw [hs,K.cut_normal _ a.2.2,AddCircle.toCircle_apply_mk,mul_pow,sqσ,one_mul,pow_two,←Circle.exp_add]
      congr 1
      ring
    · dsimp [b,g,σ]
      simp
  exact ⟨σ,sign,fun q r hr=>congrFun same (q,⟨r,hr⟩)⟩

variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
theorem null_embedded_circle_has_global_cut_lift (gen : spinEmbeddedCirclesGenerate Y)
    (u : SpinEmbeddedCircle Y) (null : u.homology=0) :
    ∃ (K : SpinAnnularCollar u.curve.map) (s : C(Y,Circle)) (σ : Circle),
      (∀ y,(s y)^2=AddCircle.toCircle (K.cut y)) ∧ (σ=1 ∨ σ= -1) ∧
      ∀ (q : OrientationCircle) (r : ℝ),r∈Icc (-1:ℝ) 1 → s (K.chart (q,r))=σ*Circle.exp (Real.pi*r/2) := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  let K := (smooth_embedded_circle_has_annular_collar u.curve u.smooth u.injective).choose
  have van : K.singularIntersection=0 := by
    apply ModuleCat.hom_ext
    change u.dual=0
    rw [←spinSurfaceIntersection_generator_left gen u,null,map_zero]
  obtain ⟨s,hs⟩ := circle_cut_lift_of_zero K.cut van
  obtain ⟨σ,sign,eq⟩ := K.lift_normal_formula s hs
  exact ⟨K,s,σ,hs,sign,eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_embedded_circle_has_global_cut_lift
