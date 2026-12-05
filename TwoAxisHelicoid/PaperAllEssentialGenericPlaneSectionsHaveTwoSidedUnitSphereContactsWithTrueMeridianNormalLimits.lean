import TwoAxisHelicoid.PaperBothTailsOfAProperPhysicalLineReachEverySphereBeyondTheMarkedRadius
import TwoAxisHelicoid.PaperTheActualUnitNormalAtAHorizontallyClosestPointLiesExactlyInItsVerticalRadialPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology Manifold ContDiff

/-- The essential-height alternative supplies honest escaping nearest
points and their two-sided physical lines on a single generic plane.
After a common subsequence the normalized points approach the unit
equator and their original unit normals converge in the associated
vertical radial plane. Both tails on each original line cross every
larger normalized sphere, without entering the open unit ball. -/
theorem every_generic_high_plane_of_an_essential_height_gives_two_sided_unit_sphere_contacts_with_aligned_true_normal_limits
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    (¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0)→
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→
    ∃(γ:ℕ→ℝ→E3)(u a:ℕ→ℝ)(x n:E3),
      (∀i,0<a i) ∧ Tendsto a atTop (𝓝 0) ∧ ‖x‖=1 ∧ x 2=0 ∧ ‖n‖=1 ∧ x 0*n 1=x 1*n 0 ∧
      Tendsto (fun i=>a i • γ i (u i)) atTop (𝓝 x) ∧ Tendsto (fun i=>N (γ i (u i))) atTop (𝓝 n) ∧
      ∀i,IsClosedEmbedding (γ i) ∧ IsProperMap (γ i) ∧ (∀t:ℝ,γ i t∈M ∧ (γ i t) 2=c) ∧
       ‖a i • γ i (u i)‖=1 ∧ (∀t:ℝ,1≤‖a i • γ i t‖) ∧
       (∀s:ℝ,1<s→(∃t:ℝ,u i<t ∧ ‖a i • γ i t‖=s) ∧ (∃t:ℝ,t<u i ∧ ‖a i • γ i t‖=s)) ∧
       Disjoint (range (γ i)) ((fun v:E3=>coordinateToEuclidean (halfTurnZ (WithLp.ofLp v))) '' range (γ i)):=by
  let _:=S
  intro E he Y essential
  obtain ⟨B,count,D,geometry⟩:=essential_two_axis_height_forces_whole_mutually_reflected_horizontal_lines_with_arbitrarily_distant_nearest_points raw normal hS ax az E he essential
  refine ⟨B,count,D,?_⟩
  intro c high cb
  let L:={q:M|(q:E3) 2=c}
  choose γ u emb proper onPlane far near separated whole using fun i:ℕ=>geometry c high cb ((i:ℝ)+1)
  let p:=fun i:ℕ=>γ i (u i)
  let a:=fun i:ℕ=>(‖p i‖)⁻¹
  let f:=fun i:ℕ=>a i • p i
  have np(i:ℕ):0<‖p i‖:=lt_trans (by positivity:0<(i:ℝ)+1) (far i)
  have ap(i:ℕ):0<a i:=inv_pos.mpr (np i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i).le) tendsto_natCast_atTop_atTop)
  have nm(i:ℕ):‖f i‖=1:=by
    rw [show ‖f i‖=a i*‖p i‖ from by rw [←Real.norm_of_nonneg (ap i).le,←norm_smul]]
    exact inv_mul_cancel₀ (np i).ne'
  have normalLaw(i:ℕ):(p i) 0*(N (p i)) 1=(p i) 1*(N (p i)) 0:=by
    obtain ⟨q,covered⟩:=whole i
    let y:L:=⟨⟨p i,(onPlane i (u i)).1⟩,(onPlane i (u i)).2⟩
    obtain ⟨v,vC,eq⟩:=covered ▸ mem_range_self (u i)
    have vy:v=y:=Subtype.ext (Subtype.ext eq)
    have yc:y∈connectedComponent q:=vy ▸ vC
    apply the_true_surface_normal_at_a_closest_point_of_any_horizontal_component_lies_in_the_radial_vertical_plane raw normal hS c y
    intro w same
    have wc:w∈connectedComponent q:=(connectedComponent_eq yc).symm ▸ same
    have wr:(w.val:E3)∈range (γ i):=covered ▸ mem_image_of_mem _ wc
    obtain ⟨t,et⟩:=wr
    exact et ▸ near i t
  obtain ⟨x,ux,k,inc,cx⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq (show ∀i,f i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (nm i))
  obtain ⟨n,un,j,mono,cn⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,N (p (k i))∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (normal.unit _ (onPlane _ _).1))
  let v:=k ∘ j
  have vt:Tendsto v atTop atTop:=inc.tendsto_atTop.comp mono.tendsto_atTop
  have lim:Tendsto (fun i=>f (v i)) atTop (𝓝 x):=cx.comp mono.tendsto_atTop
  have heights(i:ℕ):(f (v i)) 2=a (v i)*c:=by
    change a (v i)*(γ (v i) (u (v i))) 2=a (v i)*c
    rw [(onPlane _ _).2]
  have x2:x 2=0:=by
    have cx2:=(_root_.PiLp.continuous_apply 2 (fun _:Fin 3=>ℝ) 2).continuousAt.tendsto.comp lim
    apply tendsto_nhds_unique cx2
    change Tendsto (fun i=>(f (v i)) 2) atTop (𝓝 0)
    simp only [heights]
    simpa only [Function.comp_apply,zero_mul] using (sh.comp vt).mul (tendsto_const_nhds (x:=c))
  have evX(b:Fin 3):Tendsto (fun i=>f (v i) b) atTop (𝓝 (x b)):=(_root_.PiLp.continuous_apply 2 _ b).continuousAt.tendsto.comp lim
  have evN(b:Fin 3):Tendsto (fun i=>(N (p (v i))) b) atTop (𝓝 (n b)):=(_root_.PiLp.continuous_apply 2 _ b).continuousAt.tendsto.comp cn
  have aligned:x 0*n 1=x 1*n 0:=by
    apply tendsto_nhds_unique ((evX 0).mul (evN 1))
    apply ((evX 1).mul (evN 0)).congr'
    filter_upwards with i
    change (a (v i)*(p (v i)) 1)*(N (p (v i))) 0=(a (v i)*(p (v i)) 0)*(N (p (v i))) 1
    linear_combination -a (v i)*normalLaw (v i)
  refine ⟨γ ∘ v,u ∘ v,a ∘ v,x,n,fun i=>ap _,sh.comp vt,mem_sphere_zero_iff_norm.mp ux,x2,mem_sphere_zero_iff_norm.mp un,aligned,lim,cn,?_⟩
  intro m
  let i:=v m
  refine ⟨emb i,proper i,onPlane i,nm i,?_,?_,separated i⟩
  · intro t
    change 1≤‖a i • γ i t‖
    rw [norm_smul,Real.norm_of_nonneg (ap i).le,←inv_mul_cancel₀ (np i).ne']
    exact mul_le_mul_of_nonneg_left (near i t) (ap i).le
  · intro s big
    have gt:‖p i‖<s*‖p i‖:=by nlinarith only [mul_pos (sub_pos.mpr big) (np i)]
    obtain ⟨⟨z,uz,rad⟩,⟨w,wu,rw'⟩⟩:=both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere (γ i) (proper i) (u i) gt
    have scale(t:ℝ)(eq:‖γ i t‖=s*‖p i‖):‖a i • γ i t‖=s:=by
      rw [norm_smul,Real.norm_of_nonneg (ap i).le,eq]
      dsimp only [a]
      field_simp [(np i).ne']
    exact ⟨⟨z,uz,scale z rad⟩,⟨w,wu,scale w rw'⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_generic_high_plane_of_an_essential_height_gives_two_sided_unit_sphere_contacts_with_aligned_true_normal_limits
