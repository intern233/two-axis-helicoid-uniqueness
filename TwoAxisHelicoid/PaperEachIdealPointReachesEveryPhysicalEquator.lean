import TwoAxisHelicoid.PaperRawBoundaryScalarSublinear
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- At every single ideal point and for every real direction n, the
physical unit direction reaches the exact equator perpendicular to n.
Along that same sequence BOTH the spatial height and its genuine harmonic
conjugate are sublinear in the physical radius. -/
theorem raw_no_fill_every_ideal_point_reaches_every_physical_equator {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) :
    letI:=S
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∃K:Set M,IsCompact K ∧ ∃Z:Fin 3→M→ℂ,(∀k p,(Z k p).re=p.val k) ∧
        (∀k p,p∉K→ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (Z k) p) ∧
        ∀u:ℂ,‖u‖=r→∀n:E3,let W:=fun p:M=>∑k,(n k:ℂ)*Z k p
          ∃q:ℕ→M,∃v:E3,‖v‖=1 ∧ inner ℝ v n=0 ∧ (∀i,q i∈d.source) ∧
            Tendsto (d ∘ q) atTop (𝓝 u) ∧ Tendsto (fun i=>‖(q i).val‖) atTop atTop ∧
            Tendsto (fun i=>‖(q i).val‖⁻¹ • W (q i)) atTop (𝓝 0) ∧
            Tendsto (fun i=>‖(q i).val‖⁻¹ • (q i).val) atTop (𝓝 v) := by
  let _:=S
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,cases⟩:=raw_no_fill_local_sublinear_holomorphic_scalars hM hS no
  obtain ⟨K,ck,Z,real,forms⟩:=actual_end_primitives_for_prescribed_induced_structure hM normal hS
  refine ⟨d,r,R,rp,rr,atlas,core,target,atR,K,ck,Z,real,fun k p h=>(forms k p h).1,?_⟩
  intro u hu n W
  have hw:=actual_end_projection_is_holomorphic ck Z (fun k p h=>(forms k p h).1) (fun k=>(n k:ℂ))
  obtain ⟨q,v,unit,src,arrive,escape,ratio,dir⟩:=(cases W hw u hu).2
  have zero:Tendsto (fun i=>‖(q i).val‖⁻¹ • W (q i)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),←div_eq_inv_mul] using ratio
  have val (p:M):(W p).re=inner ℝ p.val n:=by
    simp only [W,PiLp.inner_apply,Real.inner_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,real]
    exact Finset.sum_congr rfl (fun k _=>mul_comm _ _)
  refine ⟨q,v,unit,?_,src,arrive,escape,zero,dir⟩
  apply tendsto_nhds_unique (dir.inner (tendsto_const_nhds (x:=n)))
  have x:=Complex.continuous_re.continuousAt.tendsto.comp zero
  change Tendsto (fun i=>(‖(q i).val‖⁻¹ • W (q i)).re) atTop (𝓝 (0:ℂ).re) at x
  simpa only [Function.comp_apply,real_inner_smul_left,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,val,Complex.zero_re] using x
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_every_ideal_point_reaches_every_physical_equator

