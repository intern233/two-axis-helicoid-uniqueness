import TwoAxisHelicoid.PaperARealSegmentBetweenTwoPositiveCrossingsOnAnyOriginalPuncturedTorusHitsTheOtherNormalSide
import TwoAxisHelicoid.PaperTheActualGaussNormalHasUniformSmallHorizontalPartInEachMultigraphFrame
import TwoAxisHelicoid.ThinSlabStackingAux
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The sign of the original continuous normal in a fixed true graph frame
is constant throughout the full log rectangle of an anchored blowup graph. -/
theorem every_anchored_original_multigraph_has_a_single_strictly_oriented_vertical_normal_sign
    {s:PaperSurface}{N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}(nonneg:0≤σ)(small:σ<1)
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b) :
    let H:=almostFlatLogRegion (ℓ/4) L G.α n
    let X:=coordinateToEuclidean ∘ s.position
    let f:=fun w:ℂ=>G.T (surfaceCartesianEquiv (N (X (G.Ψ w)))) 2
    ∀ w∈H,∀ u∈H,0 < f w*f u := by
  intro H X f
  have faithful(z:ℂ)(hz:z∈H): f z≠0:=by
    let k:=G.T (surfaceCartesianEquiv (N (X (G.Ψ z))))
    have parts:= original_anchored_log_graph_normal_has_small_horizontal_part rfl normal ap G hz
    change k 0^2+k 1^2≤σ^2 at parts
    have unit:‖N (X (G.Ψ z))‖=1:=normal.unit _ ⟨G.Ψ z,rfl⟩
    have kn:‖coordinateToEuclidean k‖=1:=(orthogonal_coord_norm_eq G.graph.orthogonal _).trans ((congrArg norm (surfaceEuclidean_toCartesian _)).trans unit)
    have sq:=norm_coord_sq k
    rw [kn,one_pow] at sq
    intro zero; change k 2=0 at zero;rw [zero] at sq
    nlinarith only [sq,parts,mul_pos (sub_pos.mpr small) (show 0<1+σ by linarith)]
  have cX:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have cn:Continuous (N ∘ X):=normal.continuous.comp_continuous cX (fun p=>⟨p,rfl⟩)
  have cf:ContinuousOn f H:=((continuous_apply (2:Fin 3)).comp (G.T.continuous.comp (surfaceCartesianEquiv.continuous.comp cn))).comp_continuousOn G.graph.continuous
  have conn:IsPreconnected (f '' H) := (convex_almostFlatLogRegion _ _ _ _).isPreconnected.image _ cf
  intro w hw u hu
  rcases lt_or_gt_of_ne (faithful w hw) with neg|pos
  · apply mul_pos_of_neg_of_neg neg
    by_contra! positive
    obtain ⟨v,hv,hzero⟩:=conn.Icc_subset (mem_image_of_mem _ hw) (mem_image_of_mem _ hu) (show 0∈Icc (f w) (f u) from ⟨neg.le,positive⟩)
    exact faithful v hv hzero
  · apply mul_pos pos
    by_contra! negative
    obtain ⟨v,hv,hzero⟩:=conn.Icc_subset (mem_image_of_mem _ hu) (mem_image_of_mem _ hw) (show 0∈Icc (f u) (f w) from ⟨negative,pos.le⟩)
    exact faithful v hv hzero

/-- At every angle and radius, between any two consecutive genuine turns
there is a further original point whose vertical normal component has
opposite or zero sign. It is on the actual open straight segment. -/
theorem every_consecutive_turn_gap_of_any_anchored_true_blowup_graph_contains_original_material_with_nonpositive_relative_vertical_normal
    {s:PaperSurface}{N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}(nonneg:0≤σ)(small:σ<1)
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    {w:ℂ}(hw:w∈almostFlatLogRegion (ℓ/4) L G.α n)
    (hu:w+logarithmicGraphStep∈almostFlatLogRegion (ℓ/4) L G.α n) :
    let X:=coordinateToEuclidean ∘ s.position
    let j:=w+logarithmicGraphStep
    let f:=fun p:s.carrier=>G.T (surfaceCartesianEquiv (N (X p))) 2
    ∃ t∈Ioo (0:ℝ) 1,∃ v:s.carrier,
      X v=X (G.Ψ w)+t • (X (G.Ψ j)-X (G.Ψ w)) ∧ f (G.Ψ w)*f v≤0 := by
  intro X j f
  let p:=G.Ψ w
  let r:=G.Ψ j
  let V:=X r-X p
  let h:=G.u j-G.u w
  have sec:G.T (surfaceCartesianEquiv (a • V))=(![0,0,h]:Fin 3→ℝ):=by
    have e : (a • s.position r-a • s.position q)-(a • s.position p-a • s.position q)=surfaceCartesianEquiv (a • V):=by
      dsimp only [V,X,Function.comp_apply];rw [map_smul,map_sub,smul_sub];abel
    rw [←e,map_sub]
    have hr:=G.graph.graph j hu
    have hp:=G.graph.graph w hw
    change G.T (a • s.position r-a • s.position q)=logarithmicGraph G.u j at hr
    change G.T (a • s.position p-a • s.position q)=logarithmicGraph G.u w at hp
    rw [hr,hp]
    have per:Complex.exp j=Complex.exp w:=logarithmicGraph_horizontal_period w
    ext i;fin_cases i <;> simp [logarithmicGraph,per,h]
  have apart : p≠r := by
    intro same
    have h:=G.embedded hw hu same
    have eq:logarithmicGraphStep=0:=by apply add_left_cancel (a:=w);simpa only [add_zero] using h.symm
    exact logarithmicGraphStep_ne_zero eq
  have nV:V≠0:=by
    intro zero
    have same: X r=X p:=sub_eq_zero.mp zero
    exact apart ((surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective) same.symm)
  have hn:h≠0:=by
    intro zero;rw [zero,show (![0,0,(0:ℝ)]:Fin 3→ℝ)=0 by ext i;fin_cases i <;> rfl] at sec
    have e:=G.T.injective (sec.trans G.T.map_zero.symm)
    have f':a • V=0:=surfaceCartesianEquiv.injective (e.trans surfaceCartesianEquiv.map_zero.symm)
    exact nV ((smul_eq_zero.mp f').resolve_left ap.ne')
  have convert (b:s.carrier) : a*inner ℝ V (N (X b))=h*f b := by
    have id:=G.graph.orthogonal (surfaceCartesianEquiv (a • V)) (surfaceCartesianEquiv (N (X b)))
    rw [sec,←disk_cartesian_inner (surfaceCartesianEquiv (a • V)) (surfaceCartesianEquiv (N (X b))),surfaceEuclidean_toCartesian,surfaceEuclidean_toCartesian,real_inner_smul_left] at id
    simpa only [dotProduct,Fin.sum_univ_three,show (![0,0,h]:Fin 3→ℝ) 0=0 from rfl,show (![0,0,h]:Fin 3→ℝ) 1=0 from rfl,show (![0,0,h]:Fin 3→ℝ) 2=h from rfl,zero_mul,zero_add,f] using id.symm
  have sign:=every_anchored_original_multigraph_has_a_single_strictly_oriented_vertical_normal_sign normal ap nonneg small G w hw j hu
  change 0 < f p*f r at sign
  have products (c:s.carrier):a^2*(inner ℝ V (N (X p))*inner ℝ V (N (X c)))=h^2*(f p*f c):=by
    calc _=(a*inner ℝ V (N (X p)))*(a*inner ℝ V (N (X c))):=by ring
         _=(h*f p)*(h*f c):=by rw [convert,convert]
         _=_:=by ring
  have positive:0 < inner ℝ V (N (X p))*inner ℝ V (N (X r)) :=pos_of_mul_pos_right ((products r) ▸ mul_pos (sq_pos_of_ne_zero hn) sign) (sq_nonneg a)
  obtain ⟨t,ht,u,mid,other⟩:=interior_original_material_with_opposite_or_zero_normal_component_between_two_same_sign_spatial_crossings s normal p r positive
  refine ⟨t,ht,u,mid,?_⟩
  have hprod := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) other
  change a^2*(inner ℝ V (N (X p))*inner ℝ V (N (X u)))≤0 at hprod
  rw [products] at hprod
  exact nonpos_of_mul_nonpos_right hprod (sq_pos_of_ne_zero hn)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_consecutive_turn_gap_of_any_anchored_true_blowup_graph_contains_original_material_with_nonpositive_relative_vertical_normal

