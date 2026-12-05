import TwoAxisHelicoid.PaperNonzeroMaterialCurvaturePersistsInGaussLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem positive_curvature_of_the_same_material_marks_on_an_ultrafilter_survives_in_the_analytic_gauss_jet_of_a_common_index_centered_minimal_limit_disk
    (s:PaperSurface)(l:Ultrafilter ℕ)(b:ℕ→ℝ)(p:ℕ→s.carrier){e:ℝ}(ep:0<e):
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    (∀ᶠ i in (l:Filter ℕ),0<b i ∧ e≤ surfaceCurvatureScale s.position (p i)/b i ∧ ∀q:s.carrier,‖coordinateToEuclidean (Y i q)‖≤1→surfaceCurvatureScale (Y i) q≤2) →
    ∃(φ:ℕ→ℂ→s.carrier)(F:ℂ→Fin 3→ℝ)(g:ℂ→ℂ),
      let U:=ball (0:ℂ) (1/4096)
      F 0=0 ∧ AnalyticOnNhd ℝ F U ∧ HarmonicOnNhd F U ∧ AnalyticOnNhd ℂ g U ∧ deriv g 0≠0 ∧
      (∀z∈U,HasFDerivAt F (nullRealDerivative (finiteGaussTriple (g z) 1)) z ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z)) ∧
      (∀ᶠ i in (l:Filter ℕ),φ i 0=p i ∧ InjOn (φ i) U ∧ ∀z∈U,DifferentiableAt ℝ (Y i ∘ φ i) z) ∧
      TendstoLocallyUniformlyOn (fun i=>Y i ∘ φ i) F (l:Filter ℕ) U ∧
      TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (Y i ∘ φ i)) (fderiv ℝ F) (l:Filter ℕ) U := by
  classical
  intro Y bounded
  let good:=fun i=>0<b i ∧ e≤ surfaceCurvatureScale s.position (p i)/b i ∧ ∀q:s.carrier,‖coordinateToEuclidean (Y i q)‖≤1→surfaceCurvatureScale (Y i) q≤2
  obtain ⟨j,hj⟩:=bounded.exists
  let k:=fun i=>if good i then i else j
  have ok(i:ℕ):good (k i):=by
    by_cases h:good i
    · simpa only [k,ite_eq_left h] using h
    · simpa only [k,ite_eq_right h] using hj
  have same:∀ᶠ i in (l:Filter ℕ),k i=i:=bounded.mono fun i hi=>ite_eq_left hi
  obtain ⟨φ,G,g,F,jet,zero,ag,an,hm,der,H,J⟩:=paper_normalized_bounded_dilations_minimal_limit_along s l (fun i=>b (k i)) (fun i=>(ok i).1) (fun i=>p (k i)) (fun i=>(ok i).2.2)
  let U:=ball (0:ℂ) (1/4096)
  have conf(z:ℂ)(hz:z∈U):ConformalCoordinateDerivatives F z:=by
    have nz:finiteGaussTriple (g z) 1≠0:=by
      intro e
      have h:=finiteGaussTriple_horizontal (g z) 1
      rw [e] at h
      norm_num [nullHorizontalMinus] at h
    obtain ⟨_,aa,bb,ab⟩:=nullRealDerivative_conformal (finiteGaussTriple_null (g z) 1) nz
    rw [conformalCoordinateDerivatives_iff_dot (der z hz).1.differentiableAt,(der z hz).1.fderiv]
    exact ⟨by simpa only [dotProduct,pow_two] using aa.trans bb.symm,by simpa only [dotProduct] using ab⟩
  have nonzero:=actual_center_curvature_survives_bounded_gauss_limit s l (fun i=>b (k i)) (fun i=>(ok i).1) (fun i=>p (k i)) φ G g (fun i=>(jet i).1) (fun i=>(jet i).2.2.1) (fun i=>(jet i).2.2.2) J ep (fun i=>(ok i).2.1)
  have row:∀ᶠ i in (l:Filter ℕ),φ i 0=p i ∧ InjOn (φ i) U ∧ ∀z∈U,DifferentiableAt ℝ (Y i ∘ φ i) z:=by
    filter_upwards [same] with i hi
    have row:=jet i
    change φ i 0=p (k i) ∧ InjOn (φ i) U ∧ _ ∧ (∀z∈U,‖G i z‖≤6 ∧ HasFDerivAt (Y (k i) ∘ φ i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z) at row
    rw [hi] at row
    exact ⟨row.1,row.2.1,fun z hz=>(row.2.2.2 z hz).2.differentiableAt⟩
  have lim:TendstoLocallyUniformlyOn (fun i=>Y i ∘ φ i) F (l:Filter ℕ) U:=by
    apply H.congr_inseparable
    filter_upwards [same] with i hi
    intro z _
    change Inseparable (Y (k i) (φ i z)) (Y i (φ i z))
    rw [hi]
  have dlim:TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (Y i ∘ φ i)) (fderiv ℝ F) (l:Filter ℕ) U:=by
    apply (J.congr_inseparable ?_).congr_right
    · intro z hz;exact (der z hz).1.fderiv.symm
    · filter_upwards [same] with i hi
      intro z hz
      have jetAt:HasFDerivAt (Y (k i) ∘ φ i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z:=((jet i).2.2.2 z hz).2
      rw [hi] at jetAt
      exact Inseparable.of_eq jetAt.fderiv.symm
  exact ⟨φ,F,g,zero,an,hm,ag,nonzero,fun z hz=>⟨(der z hz).1,conf z hz,(der z hz).2.1⟩,row,lim,dlim⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_curvature_of_the_same_material_marks_on_an_ultrafilter_survives_in_the_analytic_gauss_jet_of_a_common_index_centered_minimal_limit_disk
