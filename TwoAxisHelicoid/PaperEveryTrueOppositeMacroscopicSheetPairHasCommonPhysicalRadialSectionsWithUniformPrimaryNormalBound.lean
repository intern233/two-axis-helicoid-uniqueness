import TwoAxisHelicoid.PaperAnOrthogonalOriginalCurvatureFrameIdentifiesPhysicalRadialVectorsAndTheTrueVerticalNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- In each direction of the actual interleaving strip, both full
material sections have the same physical radial projection and strictly
opposite signed normals. The small-angle bound is uniform on the first. -/
theorem all_macroscopic_opposite_original_sheets_have_true_continuous_radial_sections_with_a_uniform_primary_normal_angle
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℝ}(ha:0<a){q:s.carrier}{ℓ L ε:ℝ}{n:ℕ}
    (lp:0<ℓ)(fits:ℓ<(7/12:ℝ)*L)(turns:24≤n)(nonneg:0≤ε)(small:ε≤1/2)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n ε)(φ:ℝ)
    (direction:φ∈Ioo (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2)) :
    let X:=coordinateToEuclidean ∘ s.position
    let A:=coordinateToEuclidean ∘ P.first.T.symm
    let m:=A ![0,0,1]
    let d:=A ![Real.cos φ,Real.sin φ,0]
    let w:=fun r:ℝ=>(Real.log r:ℂ)+(φ:ℂ)*I
    let p:=P.first.Ψ ∘ w
    let h:=P.first.u ∘ w
    let j:=fun r:ℝ=>P.secondHeight (r,φ)
    let D:=Ioo ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L)
    ‖m‖=1 ∧ ‖d‖=1 ∧ inner ℝ d m=0 ∧ ∃v:ℝ→s.carrier,
      ∀r∈D,ContinuousAt p r ∧ ContinuousAt v r ∧ ContinuousAt h r ∧ ContinuousAt j r ∧
        a • X (p r)=a • X q+r • d+h r • m ∧ a • X (v r)=a • X q+r • d+j r • m ∧
        1/2≤|inner ℝ (ν (X (p r))) m| ∧
        inner ℝ (ν (X (p r))) m*inner ℝ (ν (X (v r))) m<0 := by
  intro X A m d w p h j D
  let G:=P.first
  let α:=G.α
  let low:=α+Real.pi/2
  let high:=α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2
  let H:=almostFlatLogRegion (ℓ/4) L α n
  let strip:=otherHalfBandStrip ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L) low high
  let F:=fun x:s.carrier=>G.T (surfaceCartesianEquiv (ν (X x))) 2
  let z:ℂ:=(Real.log ℓ:ℂ)+((α+Real.pi:ℝ):ℂ)*I
  have np:(24:ℝ)≤(n:ℝ):=by exact_mod_cast turns
  have pp:(0:ℝ)<Real.pi:=Real.pi_pos
  have nm:((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast Nat.sub_le n 1
  have lpL:0<L:=by linarith only [lp,fits]
  have full {r θ:ℝ}(hp:ℓ/4<r)(hq:r<L)(hθ:α<θ ∧ θ<α+2*Real.pi*(n:ℝ)):
      ((Real.log r:ℂ)+(θ:ℂ)*I)∈H:=by
    have rp:0<r:=by linarith only [lp,hp]
    refine ⟨?_,?_,?_,?_⟩ <;>
      simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    · exact Real.log_lt_log (by positivity) hp
    · exact Real.log_lt_log rp hq
    · exact hθ.1
    · exact hθ.2
  have good {r:ℝ}(hr:r∈D):w r∈H:=
    full (by linarith only [hr.1,lp]) (by linarith only [hr.2,lpL]) ⟨by linarith only [direction.1,pp],by nlinarith only [direction.2,mul_le_mul_of_nonneg_left nm pp.le,pp]⟩
  have marked:z∈H:=full (by linarith only [lp]) (by linarith only [fits,lpL]) ⟨by linarith only [pp],by nlinarith only [mul_le_mul_of_nonneg_left np pp.le,pp]⟩
  obtain ⟨mu,du,orth,coord,actual⟩:=each_original_material_polar_frame_has_unit_physical_directions_and_exact_radial_reconstruction G.T G.graph.orthogonal φ
  obtain ⟨ψ,cψ,data,_,_⟩:=the_second_oppositely_oriented_sheet_is_an_actual_continuous_material_parametrization_on_the_whole_strip ha P
  let v:=fun r:ℝ=>ψ (r,φ)
  refine ⟨mu,du,orth,v,?_⟩
  intro r hr
  have wr:=good hr
  have rp:0<r:=by linarith only [hr.1,lp]
  have xy:(r,φ)∈strip:=⟨hr,direction⟩
  have cxy:ContinuousAt (fun t:ℝ=>(t,φ)) r:=continuousAt_id.prodMk continuousAt_const
  have op:IsOpen strip:=isOpen_Ioo.prod isOpen_Ioo
  have cw:ContinuousAt w r:=(Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log rp.ne')).add continuousAt_const
  have cp:ContinuousAt p r:=(G.graph.continuous.continuousAt ((isOpen_almostFlatLogRegion _ _ _ _).mem_nhds wr)).comp cw
  have cv:= (cψ.continuousAt (op.mem_nhds xy)).comp (f:=fun t:ℝ=>(t,φ)) cxy
  change ContinuousAt v r at cv
  have ch:ContinuousAt h r:=(G.graph.smooth _ wr).continuousAt.comp cw
  have cj:=(P.data.2.2.1.continuousAt (op.mem_nhds xy)).comp (f:=fun t:ℝ=>(t,φ)) cxy
  change ContinuousAt j r at cj
  obtain ⟨_,val,against⟩:=data (r,φ) xy
  have second:=actual val
  have param:logarithmicGraph G.u (w r)=otherHalfBandMap (r,φ,h r):=by
    have eq:Complex.exp (w r)=(r:ℂ)*Complex.exp ((φ:ℂ)*I):=by dsimp [w];rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log rp]
    ext i;fin_cases i <;> simp [logarithmicGraph,otherHalfBandMap,eq,h,G,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have first:=actual ((G.graph.graph _ wr).trans param)
  have orient:0<F (p r)*F (G.Ψ z):=every_anchored_original_multigraph_has_a_single_strictly_oriented_vertical_normal_sign normal ha nonneg (by linarith) G (w r) wr z marked
  change F (G.Ψ z)*F (v r)<0 at against
  have vs:F (p r)*F (v r)<0:=by
    rcases mul_pos_iff.mp orient with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact mul_neg_of_pos_of_neg h1 ((mul_neg_iff.mp against).resolve_right (fun e=>e.1.not_gt h2)).2
    · exact mul_neg_of_neg_of_pos h1 ((mul_neg_iff.mp against).resolve_left (fun e=>e.1.not_gt h2)).2
  let k:=G.T (surfaceCartesianEquiv (ν (X (p r))))
  have horiz:=original_anchored_log_graph_normal_has_small_horizontal_part rfl normal ha G wr
  change k 0^2+k 1^2≤ε^2 at horiz
  have unit:‖ν (X (p r))‖=1:=normal.unit _ ⟨p r,rfl⟩
  have kn:‖coordinateToEuclidean k‖=1:=(orthogonal_coord_norm_eq G.graph.orthogonal _).trans ((congrArg norm (surfaceEuclidean_toCartesian _)).trans unit)
  have ks:=norm_coord_sq k
  rw [kn,one_pow] at ks
  have absBound:1/2≤|k 2|:=by
    have sq:ε^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ nonneg small 2
    by_contra! bad
    have ss:=mul_pos (sub_pos.mpr bad) (show 0<1/2+|k 2| by positivity)
    nlinarith only [sq,ks,horiz,ss,sq_abs (k 2)]
  refine ⟨cp,cv,ch,cj,?_,?_,?_,?_⟩
  · simpa only [X,Function.comp_apply,p,d,h,m,A,G,map_smul] using first
  · simpa only [X,Function.comp_apply,v,d,j,m,A,G,map_smul] using second
  · rw [coord];exact absBound
  · rw [coord,coord];exact vs
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_macroscopic_opposite_original_sheets_have_true_continuous_radial_sections_with_a_uniform_primary_normal_angle

