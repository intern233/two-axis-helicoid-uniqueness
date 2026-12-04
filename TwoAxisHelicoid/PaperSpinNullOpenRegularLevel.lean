import TwoAxisHelicoid.PaperSpinRegularNeighborhood
/-! The actual null-homologous embedded multicurve is a regular level set
in the original smooth surface atlas, independently of a filling hypothesis. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

theorem null_embedded_multicurve_open_regular_level (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : ∑ j,(u j).homology=0) :
    ∃ (K : (j : J)→SpinAnnularCollar (u j).curve.map) (f : C(Y,ℝ)),
      Pairwise (fun i j=>Disjoint (K i).closedBand (K j).closedBand) ∧
      f ⁻¹' {0}=⋃ j,range (u j).curve.map ∧
      (∀ y∈f ⁻¹' {0},(∀ᶠ w in 𝓝 y,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f w) ∧ let c := chartAt ℂ y
        ContDiffAt ℝ ∞ (f ∘ c.symm) (c y) ∧ fderiv ℝ (f ∘ c.symm) (c y)≠0) ∧
      ∀ j,∃ e : ℝ,(e=1 ∨ e= -1) ∧
        ∀ (q : OrientationCircle) (r : ℝ),r∈Icc (-1:ℝ) 1 →
          f ((K j).chart (q,r))=e*Real.sin (Real.pi*r/2) := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨K,sep,chars,positive⟩ := embedded_multicurve_has_disjoint_open_smooth_collars gen u apart
  let C := spinMulticurveCut K
  have z : geometricSingularH1Map C ≫ spinOrientationDegreeCharacter=0 := by
    apply ModuleCat.hom_ext
    change spinCutCharacter (spinMulticurveCut K)=0
    rw [spinMulticurveCut_intersection gen u K chars,null,map_zero]
  obtain ⟨s,hs⟩ := circle_cut_lift_of_zero C z
  let f : C(Y,ℝ) := ⟨fun y=>(s y:ℂ).im,Complex.continuous_im.comp (continuous_subtype_val.comp s.continuous)⟩
  have zeros : f ⁻¹' {0}=⋃ j,range (u j).curve.map := by
    ext y
    change (s y:ℂ).im=0 ↔ _
    rw [spinCircle_im_zero_iff_square,hs,←AddCircle.toCircle_zero (T:=(1:ℝ)),(AddCircle.injective_toCircle one_ne_zero).eq_iff]
    exact Set.ext_iff.mp (spinMulticurveCut_zero_fiber K sep) y
  have forms (j : J) : ∃ e : ℝ,(e=1 ∨ e= -1) ∧ ∀ q r,r∈Icc (-1:ℝ) 1 → f ((K j).chart (q,r))=e*Real.sin (Real.pi*r/2) := by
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

  refine ⟨K,f,sep,zeros,?_,forms⟩
  intro y hy
  obtain ⟨j,q,rfl⟩ := mem_iUnion.mp (zeros ▸ hy)
  obtain ⟨e,es,form⟩ := forms j
  refine ⟨(positive j).regular_neighborhood f form q,?_⟩
  obtain ⟨F,a,δ,h,_,pa,dp,eq⟩ := positive j
  exact (show SpinPositiveNormalCollar (u j) (K j) from ⟨F,a,δ,h,pa,dp,eq⟩).regular_level f (by rcases es with rfl|rfl <;> norm_num) form q

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_embedded_multicurve_open_regular_level
