import TwoAxisHelicoid.PaperAnActualCommonZeroRayIsInteriorToOneFullMaterialChartWithFinitePositiveAndNegativeDomains
import TwoAxisHelicoid.PaperTheRealProjectedZeroPlanePointsAreExactlyTheTwoTransverseRaysAndTheOpenSemicirclesAreDisjoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval
/-- The previous finite family on the two open half-planes acquires
two distinguished charts covering both straight seams in their open
interiors. All charts have finitely many signed height domains. -/
theorem both_real_seams_of_a_genuine_signed_semicircular_system_are_covered_by_two_full_finite_nodal_material_charts
    {Z ι:Type*}[TopologicalSpace Z](X Q:Z→E3)(emb:Injective X)(m u:E3)(perp:inner ℝ m u=0)
    (P:E3→L[ℝ]ℂ)(β:C(unitInterval,E3))(geom:∀t,‖β t‖=1 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I))
    {B:ℝ}(bp:0<B)(g:Bool→ι→C(unitInterval×Ici B,Z))(inj:∀b i,Injective (g b i))
    (proj:∀b i (t:unitInterval)(r:Ici B),Q (g b i (t,r))=(if b then -((r:ℝ) • β t) else (r:ℝ) • β t))
    (seams:∀b:Bool,∃i j:ι,∀r:Ici B,X (g b i (1,r))=(r:ℝ) • (if b then u else -u) ∧ g b i (1,r)=g (!b) j (0,r)):
    let W:=openMaterialPolarStrip B
    let D:=fun (j:unitInterval×Ici B→Z)(S:ℝ→Prop)=>{v|S (inner ℝ m (X (j v)))}∩W
    let fin:=fun (j:unitInterval×Ici B→Z)=>(connectedComponentIn (D j (0<·)) '' D j (0<·)).Finite ∧
      (connectedComponentIn (D j (·<0)) '' D j (·<0)).Finite
    (∀b i,fin (g b i))→∀b:Bool,∃G:C(unitInterval×Ici B,Z),InjOn G W ∧ fin G ∧
      (∀w∈W,(w.2:ℝ)≤‖Q (G w)‖) ∧ ∀r:Ici B,B<(r:ℝ)→∀p:Z,X p=(r:ℝ) • (if b then u else -u)→p∈G '' W:=by
  intro W D fin counts b
  obtain ⟨i,j,edge⟩:=seams b
  have size(b:Bool)(i:ι)(t:unitInterval)(r:Ici B):‖Q (g b i (t,r))‖=(r:ℝ):=by
    rw [proj];split <;> simp [norm_smul,(geom t).1,Real.norm_of_nonneg (bp.le.trans r.property)]
  have phase(b:Bool)(i:ι)(t:unitInterval)(r:Ici B):
      P (Q (g b i (t,r)))=(if b then -((r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)) else (r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)):=by
    rw [proj];cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg,map_smul,(geom t).2,Complex.real_smul]
  have disj(t v:unitInterval)(t0:0<(t:ℝ))(t1:(t:ℝ)<1)(v0:0<(v:ℝ))(v1:(v:ℝ)<1)(r q:Ici B):g b i (t,r)≠g (!b) j (v,q):=by
    intro eq
    have bad:=(phase b i t r).symm.trans ((congrArg (P ∘ Q) eq).trans (phase (!b) j v q))
    have p1:=bp.trans_le r.property
    have p2:=bp.trans_le q.property
    cases b
    · exact positive_and_negative_semicircular_physical_projection_points_cannot_coincide t v t0 t1 v0 v1 p1 p2 bad
    · exact positive_and_negative_semicircular_physical_projection_points_cannot_coincide v t v0 v1 t0 t1 p2 p1 bad.symm
  have zero(r:Ici B):inner ℝ m (X (g b i (1,r)))=0:=by rw [(edge r).1,real_inner_smul_right];cases b <;> simp [perp]
  obtain ⟨G,gi,gf,sz,cover⟩:=a_shared_true_zero_ray_is_in_the_interior_of_a_single_injective_polar_double_with_finite_signed_domains
    (g b i) (g (!b) j) (fun p=>inner ℝ m (X p)) (fun p=>‖Q p‖) (inj _ _) (inj _ _) (fun r=>(edge r).2) zero disj
    (fun t r=>⟨(size _ _ _ _).ge,(size _ _ _ _).ge⟩) (counts _ _) (counts _ _)
  refine ⟨G,gi,gf,sz,?_⟩
  intro r rp p eq
  have ok:g b i (1,r)=p:=emb ((edge r).1.trans eq.symm)
  exact ok ▸ cover r rp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_real_seams_of_a_genuine_signed_semicircular_system_are_covered_by_two_full_finite_nodal_material_charts
