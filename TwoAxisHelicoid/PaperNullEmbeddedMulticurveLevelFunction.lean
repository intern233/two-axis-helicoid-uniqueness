import TwoAxisHelicoid.PaperEmbeddedMulticurveCut
import TwoAxisHelicoid.PaperNullCircleSeparatingSides

/-! The zero-homology embedded multicurve is a regular level set of a
globally defined continuous real function with the usual sine normal form
on every disjoint embedded collar. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
theorem SpinAnnularCollar.lift_normal_formula_on_band {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u)
    (s : C(Y,Circle)) (hs : ∀ y∈K.closedBand,(s y)^2=AddCircle.toCircle (K.cut y)) :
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
    rw [hs _ ⟨(0,0),⟨mem_univ _,by norm_num⟩,rfl⟩,K.cut_normal _ (by norm_num)]
    simp
  have sign : σ=1 ∨ σ= -1 := (circle_square_fibers σ 1).mp (by simpa using sqσ)
  let g : OrientationCircle × Icc (-1:ℝ) 1 → Circle := fun a=>σ*Circle.exp (Real.pi*a.2.1/2)
  have cg : Continuous g := by dsimp [g];fun_prop
  have same : (fun a : OrientationCircle × Icc (-1:ℝ) 1=>s (C a))=g := by
    apply circle_square_isCoveringMap.eq_of_comp_eq (s.continuous.comp cc) cg (a := b)
    · funext a
      change (s (K.chart (a.1,a.2.1)))^2=(σ*Circle.exp (Real.pi*a.2.1/2))^2
      rw [hs _ ⟨(a.1,a.2.1),⟨mem_univ _,a.2.2⟩,rfl⟩,K.cut_normal _ a.2.2,AddCircle.toCircle_apply_mk,mul_pow,sqσ,one_mul,pow_two,←Circle.exp_add]
      congr 1
      ring
    · dsimp [b,g,σ]
      simp
  exact ⟨σ,sign,fun q r hr=>congrFun same (q,⟨r,hr⟩)⟩


variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

theorem null_embedded_multicurve_has_global_level_function (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : ∑ j,(u j).homology=0) :
    ∃ (K : (j : J)→SpinAnnularCollar (u j).curve.map) (f : C(Y,ℝ)),
      Pairwise (fun i j=>Disjoint (K i).closedBand (K j).closedBand) ∧
      f ⁻¹' {0}=⋃ j,range (u j).curve.map ∧
      ∀ j,∃ e : ℝ,(e=1 ∨ e= -1) ∧
        ∀ (q : OrientationCircle) (r : ℝ),r∈Icc (-1:ℝ) 1 →
          f ((K j).chart (q,r))=e*Real.sin (Real.pi*r/2) := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨K,sep,chars⟩ := embedded_multicurve_has_disjoint_intersection_collars gen u apart
  let C := spinMulticurveCut K
  have z : geometricSingularH1Map C ≫ spinOrientationDegreeCharacter=0 := by
    apply ModuleCat.hom_ext
    change spinCutCharacter (spinMulticurveCut K)=0
    rw [spinMulticurveCut_intersection gen u K chars,null,map_zero]
  obtain ⟨s,hs⟩ := circle_cut_lift_of_zero C z
  let f : C(Y,ℝ) := ⟨fun y=>(s y:ℂ).im,Complex.continuous_im.comp (continuous_subtype_val.comp s.continuous)⟩
  refine ⟨K,f,sep,?_,?_⟩
  · ext y
    change (s y:ℂ).im=0 ↔ _
    rw [spinCircle_im_zero_iff_square,hs,←AddCircle.toCircle_zero (T:=(1:ℝ)),(AddCircle.injective_toCircle one_ne_zero).eq_iff]
    exact Set.ext_iff.mp (spinMulticurveCut_zero_fiber K sep) y
  · intro j
    have band (y : Y) (hy : y∈(K j).closedBand) : (s y)^2=AddCircle.toCircle ((K j).cut y) := by
      rw [hs,show C y=(K j).cut y from spinMulticurveCut_on_band K sep hy]
    obtain ⟨σ,sign,normal⟩ := (K j).lift_normal_formula_on_band s band
    rcases sign with rfl|rfl
    · refine ⟨1,Or.inl rfl,fun q r m=>?_⟩
      change (s ((K j).chart (q,r)):ℂ).im=_
      rw [normal q r m,one_mul,spin_exp_im,one_mul]
    · refine ⟨-1,Or.inr rfl,fun q r m=>?_⟩
      change (s ((K j).chart (q,r)):ℂ).im=_
      rw [normal q r m,neg_one_mul,Circle.coe_neg,Complex.neg_im,spin_exp_im,neg_one_mul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_embedded_multicurve_has_global_level_function
