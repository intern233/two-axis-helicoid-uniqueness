import TwoAxisHelicoid.PaperActualBlowupPairsGiveLargeAnchoredMultigraphsAlongTheSameMaterialSheet
import TwoAxisHelicoid.PaperSingularLargeMultigraphs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace

/-- An embedded multigraph of a particular point of the original scaled
surface, with a physical short path from that point to its inner circle
and a nonzero separation estimate between successive inner turns. -/
structure OriginalAnchoredBlowupGraph {M:Type}[TopologicalSpace M][ChartedSpace ℂ M]
    (X:M→E3)(Y:M→Fin 3→ℝ)(q:M)(ℓ L:ℝ)(N:ℕ)(ε b:ℝ) where
  T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)
  Ψ:ℂ→M
  u:ℂ→ℝ
  α:ℝ
  graph:AlmostFlatMultigraph (fun w=>Y w-Y q) (surfaceCurvatureScale Y) T Ψ u (ℓ/4) L α N ε
  embedded:InjOn Ψ (almostFlatLogRegion (ℓ/4) L α N)
  separation:∀w∈almostFlatLogRegion (ℓ/4) L α N,w+logarithmicGraphStep∈almostFlatLogRegion (ℓ/4) L α N →
    w.re=Real.log ℓ → b*ℓ ≤ |sublinearSepSeparation u w|
  inner_anchor:∃θ:ℝ,α<θ ∧ θ<α+2*Real.pi*(N:ℝ) ∧ HasShortPhysicalPath X q (Ψ ((Real.log ℓ:ℂ)+(θ:ℂ)*I)) (3*ℓ)

theorem original_centered_surface_disks_have_anchored_graphs_of_their_intrinsic_centers
    {N:ℕ}{ε:ℝ}(turns:3≤N)(slope:0<ε)(small:ε≤1/1000):
    ∃C₁ C₂ C₃:ℝ,1≤C₁ ∧ 8≤C₂ ∧ 0<C₃ ∧ ∀s:PaperSurface,∃B>0,∀a>0,∀R>0,∀q:s.carrier,
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let Y:=fun w:s.carrier=>a • s.position w
    let κ:=surfaceCurvatureScale Y
    let ℓ:=C₁/κ q
    a*B+5*R≤‖X q‖ → 0<κ q → 4*C₂*ℓ<R →
    (∀w:s.carrier,HasShortPhysicalPath X q w (9*ℓ) → κ w≤2*κ q) →
    Nonempty (OriginalAnchoredBlowupGraph X Y q ℓ (R/(2*C₂)) N ε C₃):=by
  obtain ⟨C₁,C₂,C₃,c1,c2,c3,produce⟩:=original_intrinsic_blowup_pair_produces_its_own_anchored_large_multigraph turns slope small
  refine ⟨C₁,C₂,C₃,c1,c2,c3,?_⟩
  intro s
  obtain ⟨B,bp,disks⟩:=paper_dilated_centered_disks s
  refine ⟨B,bp,?_⟩
  intro a ap R rp q X Y κ ℓ far kp fits bound
  obtain ⟨t,window,pin,d,_⟩:=disks a ap R rp q far
  let V:=connectedComponentIn (X ⁻¹' ball (X q) t) q
  let Z:=fun u:s.carrier=>Y u-Y q
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have disk:ThinSlabVerticalDisk s.carrier Z V (t/2) 2:=d
  have pin':q∈V:=pin
  have reg(u:s.carrier):RegularImmersionChart Y (chartAt ℂ u):=by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts u) ap 0
  have minimal(u:s.carrier):coordinateMeanCurvature (Y ∘ (chartAt ℂ u).symm) ((chartAt ℂ u) u)=0:=by
    simpa only [Y,comp_def,sub_zero] using coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal u)
  have cur(w:s.carrier):surfaceCurvatureScale Z w=κ w:=surfaceCurvatureScale_sub reg minimal q w
  have center:Z q=0:=sub_self _
  have eq(w:s.carrier):(coordinateToEuclidean ∘ Z) w=X w-X q:=by
    simp only [X,Y,Z,comp_apply,map_sub,map_smul]
  have fwd{p w:s.carrier}{u:ℝ}(path:HasShortPhysicalPath (coordinateToEuclidean ∘ Z) p w u):HasShortPhysicalPath X p w u:=by
    simpa only [one_mul] using path.of_dist_scale (by norm_num:0<(1:ℝ)) (fun i j=>by rw [eq,eq,dist_sub_right,one_mul])
  have pos:0<ℓ:=div_pos (zero_lt_one.trans_le c1) kp
  have k:surfaceCurvatureScale Z q=C₁/ℓ:=by rw [cur];dsimp [ℓ];field_simp
  have room:dist (coordinateToEuclidean (Z q)) 0+R<2*(t/2):=by rw [center,map_zero,dist_self,zero_add];linarith [window.1]
  obtain ⟨G,θ,start,finish,near⟩:=produce s.carrier Z V (t/2) 2 disk q ℓ R pin' pos k
    (fun w path=>by rw [cur,cur];exact bound w (fwd path)) rp room fits
  refine ⟨⟨G.T,G.Ψ,G.u,G.α,?_,G.injOn,G.sep_inner,θ,start,finish,fwd near⟩⟩
  have graph:=G.mg
  rw [show (fun w:s.carrier=>Z w-Z q)=Z by funext w;rw [center,sub_zero],show surfaceCurvatureScale Z=κ from funext cur] at graph
  exact graph
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_centered_surface_disks_have_anchored_graphs_of_their_intrinsic_centers

