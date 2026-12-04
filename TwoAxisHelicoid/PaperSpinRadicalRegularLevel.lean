import TwoAxisHelicoid.PaperSpinNullSmoothRegularLevel
/-! The actual null-homologous embedded multicurve is a regular level set
in the original smooth surface atlas, independently of a filling hypothesis. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

theorem radical_embedded_multicurve_open_regular_level (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : spinSurfaceIntersection gen (∑ j,(u j).homology)=0) :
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
    rw [spinMulticurveCut_intersection gen u K chars,null]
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
#print axioms TwoAxisHelicoid.Paper.radical_embedded_multicurve_open_regular_level

namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology Manifold ContDiff SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

theorem radical_embedded_multicurve_global_smooth_regular_level (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : spinSurfaceIntersection gen (∑ j,(u j).homology)=0) :
    ∃ g : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧
      g ⁻¹' {0}=⋃ j,range (u j).curve.map ∧
      ∀ y,g y=0 → let c:=chartAt ℂ y
        fderiv ℝ (g ∘ c.symm) (c y)≠0 := by
  obtain ⟨_,f,_,zeros,reg,_⟩ := radical_embedded_multicurve_open_regular_level gen u apart null
  have cc : IsCompact (f ⁻¹' {0}) := zeros ▸ (isCompact_iUnion (fun i=>isCompact_range (u i).curve.map.continuous))
  obtain ⟨g,sm,keep,pos,neg⟩ := spin_smooth_signed_definer f cc (fun y hy=>(reg y hy).1)
  have eq (y:Y) : g y=0 ↔ f y=0 := by
    constructor
    · intro z
      apply le_antisymm (le_of_not_gt (fun h=>(_root_.ne_of_gt ((pos y).mpr h)) z))
      exact le_of_not_gt (fun h=>(_root_.ne_of_lt ((neg y).mpr h)) z)
    · intro z
      exact (keep y z).eq_of_nhds.trans z
  refine ⟨g,sm,(Set.ext (fun y=>eq y)).trans zeros,?_⟩
  intro y z c
  have fy := (eq y).mp z
  have ys := mem_chart_source ℂ y
  have tg := c.map_source ys
  have eg : g ∘ c.symm =ᶠ[𝓝 (c y)] f ∘ c.symm := by
    apply Filter.EventuallyEq.comp_tendsto (keep y fy)
    exact (c.symm.continuousAt tg).tendsto.congr' (Filter.EventuallyEq.rfl) |>.trans (by rw [c.left_inv ys])
  rw [eg.fderiv_eq]
  exact (reg y fy).2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radical_embedded_multicurve_global_smooth_regular_level
