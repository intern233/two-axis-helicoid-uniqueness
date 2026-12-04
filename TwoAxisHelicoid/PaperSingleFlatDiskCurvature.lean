import TwoAxisHelicoid.PaperSingleShallowGraphCurvature
import TwoAxisHelicoid.TwoAxisSlabExteriorRegularity
import TwoAxisHelicoid.TwoAxisGlobalNormalAndThirdAxis

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A rotated horizontal slice has the exact physical distance of its
complex coordinates. -/
theorem rotated_flat_slice_distance (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v) (c:ℝ) (z w:ℂ) :
    dist (coordinateToEuclidean (T.symm ![z.re,z.im,c]))
      (coordinateToEuclidean (T.symm ![w.re,w.im,c]))=dist z w :=by
  let v:Fin 3→ℝ:=![z.re,z.im,c]-![w.re,w.im,c]
  have dot:=orth (T.symm v) (T.symm v)
  rw [T.apply_symm_apply] at dot
  rw [dist_eq_norm,dist_eq_norm,←map_sub,←map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖coordinateToEuclidean (T.symm v)‖^2=‖z-w‖^2
  rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,←Complex.normSq_eq_norm_sq]
  change T.symm v ⬝ᵥ T.symm v=Complex.normSq (z-w)
  rw [←dot]
  simp [v,dotProduct,Fin.sum_univ_three,Complex.normSq_apply]

/-- A regular disk of a single flat limiting plane controls every
original rescaled sheet in a Euclidean ball of proportional radius.
The disk may be in a blowdown with further singularities elsewhere. -/
theorem raw_single_flat_disk_controls_all_rescaled_curvatures
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃ε:ℝ,0<ε ∧ ε≤1 ∧ ∀(m:E3)(c:ℝ),IsFlatBlowdownPlane A m c →
      ∀(y:E3),inner ℝ y m=c→∀r:ℝ,0<r→12*r<‖y‖ →
      (∀u∈closedBall y (12*r),inner ℝ u m=c → u∉S) →
      ∀ᶠ n in (l:Filter ℕ),∀q:s.carrier,dist (a n • coordinateToEuclidean (s.position q)) y<ε*r/4 →
        surfaceCurvatureScale (fun t=>a n • s.position t) q≤1/r :=by
  obtain ⟨ε,B,ep,el,bp,bound⟩:=dilated_surface_curvature_of_single_shallow_graph s
  obtain ⟨N,nc,nu,no⟩:=paper_surface_exists_continuous_unit_normal s
  refine ⟨ε,ep,el,?_⟩
  intro m c flat y yc r rp large avoid
  obtain ⟨T,orth,_,height⟩:=exists_orthogonal_frame_sending_normal_to_e3 flat.1
  let w:ℂ:=spatialGraphProjection 0 1 (T y.ofLp)
  let E(z:ℂ):E3:=coordinateToEuclidean (T.symm ![z.re,z.im,c])
  have h(z):inner ℝ (E z) m=c:=by rw [←height];change (T (T.symm _)) 2=c;simp
  have base:E w=y:=by
    have eq:(![w.re,w.im,c]:Fin 3→ℝ)=T y.ofLp:=by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact ((height y).trans yc).symm
    change coordinateToEuclidean (T.symm _)=y
    rw [eq,T.symm_apply_apply];rfl
  have reg(z)(hz:z∈closedBall w (12*r)):E z∈L \ S:=by
    refine ⟨flat.2.1 (h z),avoid _ ?_ (h z)⟩
    change dist (E z) y≤12*r
    rw [←base]
    exact ((rotated_flat_slice_distance T orth c z w).le.trans hz)
  have tan(z)(hz:z∈closedBall w (12*r))(b)(hb:b∈A.leaf (E z))(v)(hv:v∈A.tangentPlane b):(T v) 2=0:=
    (height (coordinateToEuclidean v)).trans (flat.2.2.2 _ (reg z hz) (h z) b hb v hv)
  have graph:=regular_rotated_graph_on_compact_disk nc nu no A finer regular hits outside T orth w c (12*r) (ε*r/8)
    (by positivity) (by positivity) reg tan
  have far:∀ᶠ n in (l:Filter ℕ),a n*B+12*r≤‖y‖:=by
    apply finer
    have t:0<(‖y‖-12*r)/B:=div_pos (sub_pos.mpr large) bp
    filter_upwards [shrinks.eventually (eventually_lt_nhds t)] with n hn
    have :=(lt_div_iff₀ bp).mp hn;linarith
  filter_upwards [far,graph] with n fn gn
  obtain ⟨Φ,g,cΦ,sg,small,data⟩:=gn
  exact bound (a n) r (A.positive _) rp y fn T orth Φ g cΦ sg
    (by simpa only [height,yc] using small) data
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_single_flat_disk_controls_all_rescaled_curvatures
