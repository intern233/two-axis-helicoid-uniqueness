import TwoAxisHelicoid.PaperEmbeddedLeafFluxPotential
import TwoAxisHelicoid.PaperRawNormalAxisPlaneCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A single physical flux potential on the full positive leaf,
normalized to zero on the entire positive height axis. Increment
along any smooth physical path is controlled by its speed. -/
theorem raw_normal_original_axis_global_axis_normalized_flux
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    : ∃(φ:E3→ℝ)(Z:ℂ→E3)(F:ℂ→ℂ)(b:ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) ∧
      range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m ∧
      (∀z∈complexUnitDisk,HarmonicAt Z z ∧ (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧
        ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧
      (∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) m ∧ (F z).im=φ (Z z)+b) ∧ ContinuousOn φ (A.leaf m) ∧ (∀r:ℝ,0<r→φ (r • m)=0) ∧
      ∀(γ:ℝ→E3),Continuous γ→(∀t,γ t∈A.leaf m)→∀t,ContDiffAt ℝ ∞ γ t →
        DifferentiableAt ℝ (φ ∘ γ) t ∧ |deriv (φ ∘ γ) t|≤‖deriv γ t‖ ∧
          (∀c:ℝ,deriv γ t=c • m→deriv (φ ∘ γ) t=0):=by
  obtain ⟨Z,emb,ran,geo⟩:=raw_normal_original_axis_global_embedded_conformal_disk s horizontal vertical finer shrinks
    A iso blowup regular hits outside N nc unit orth m axis flat
  obtain ⟨q,F,an,rep,cq,law⟩:=embedded_disk_physical_flux_potential Z m flat.1 (A.leaf m) emb ran geo
  obtain ⟨_,ray,_,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let γ(t:ℝ):=Real.exp t • m
  have smooth:ContDiff ℝ ∞ γ:=Real.contDiff_exp.smul contDiff_const
  have within(t:ℝ):γ t∈A.leaf m:=ray _ (Real.exp_pos _)
  have fixed(t:ℝ):deriv (q ∘ γ) t=0:=by
    apply (law γ smooth.continuous within t smooth.contDiffAt).2.2 (Real.exp t)
    exact ((Real.hasDerivAt_exp t).smul_const m).deriv
  have same(t:ℝ):q (γ t)=q m:=by
    have h:=is_const_of_deriv_eq_zero (fun z=>(law γ smooth.continuous within z smooth.contDiffAt).1) fixed t 0
    simpa only [comp_apply,γ,Real.exp_zero,one_smul] using h
  let φ(v:E3):=q v-q m
  refine ⟨φ,Z,F,q m,emb,ran,geo,an,fun z hz=>⟨(rep z hz).1,by simpa only [φ,sub_add_cancel] using (rep z hz).2⟩,
    cq.sub continuousOn_const,fun r rp=>?_,?_⟩
  · have eq:=same (Real.log r)
    change q (r • m)-q m=0
    exact sub_eq_zero.mpr (by simpa only [γ,Real.exp_log rp] using eq)
  · intro path cont mem t sm
    obtain ⟨dif,bound,ax⟩:=law path cont mem t sm
    have d:HasDerivAt (φ ∘ path) (deriv (q ∘ path) t) t:=dif.hasDerivAt.sub_const _
    exact ⟨d.differentiableAt,d.deriv ▸ bound,fun c hc=>d.deriv.trans (ax c hc)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_global_axis_normalized_flux
