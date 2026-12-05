import TwoAxisHelicoid.PaperATrueEquatorialStraightRaySelectsOneRealMemberOfItsPolarSheetFamilyThroughAllRadii
import TwoAxisHelicoid.PaperTheFiniteSignedPolarCoverOfTheActualCentralPlaneHasFiniteNodalDomainsOnEveryInteriorSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval

/-- The finite exterior polar families have a member on each side which
coincides with the same true transverse axis along its entire straight
edge. Both actual rays are accounted for. -/
theorem both_true_axis_rays_select_exactly_matching_edges_of_the_two_physical_polar_families
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun p=>fixedNormalProjection m (X p)
    let H:=fun p=>inner ℝ m (X p)
    (∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,R≤‖X p‖→κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖→‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε)→
    ∃R:ℝ,0<R ∧ ∀(B:ℝ),R≤B→∀(u:E3)(β:C(unitInterval,E3)),‖u‖=1→inner ℝ m u=0→(∀a:ℝ,a • u∈s.image)→
    β 0=u→β 1= -u→∀{ι:Type*}(g:Bool→ι→C(unitInterval×Ici B,s.carrier)),
      (∀b i (t:unitInterval)(r:Ici B),Q (g b i (t,r))=(if b then -((r:ℝ) • β t) else (r:ℝ) • β t))→
      (∀b t r p,H p=0→Q p=(if b then -((r:ℝ) • β t) else (r:ℝ) • β t)→∃i,g b i (t,r)=p)→
      ∀b:Bool,∃i j:ι,∀r:Ici B,X (g b i (1,r))=(r:ℝ) • (if b then u else -u) ∧ g b i (1,r)=g (!b) j (0,r):=by
  intro X Q H tilt
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨R,rp,select⟩:=a_distant_true_transverse_straight_ray_selects_one_single_material_sheet_along_its_entire_length s (N ∘ X) nc un orth mu tilt
  refine ⟨R,rp,?_⟩
  intro B rb u β unorm perp line b0 b1 ι g proj all b
  let v:=if b then u else -u
  have vn:‖v‖=1:=by cases b <;> simp [v,unorm]
  have vm:inner ℝ m v=0:=by cases b <;> simp [v,perp]
  have vl(a:ℝ):a • v∈s.image:=by cases b <;> simp only [v,Bool.false_eq_true,ite_false,ite_true,smul_neg,←neg_smul] <;> apply line
  have one(r:ℝ):(if b then -(r • β 1) else r • β 1)=r • v:=by cases b <;> simp [v,b1]
  have other(r:ℝ):(if !b then -(r • β 0) else r • β 0)=r • v:=by cases b <;> simp [v,b0]
  have chooseEdge (b':Bool)(t:unitInterval)(tag:∀r:ℝ,(if b' then -(r • β t) else r • β t)=r • v):
      ∃i:ι,∀r:Ici B,X (g b' i (t,r))=(r:ℝ) • v:=by
    let edge:=fun i:ι=>(⟨fun r:Ici B=>g b' i (t,r),(g b' i).continuous.comp (continuous_const.prodMk continuous_id)⟩:C(Ici B,s.carrier))
    apply select B rb v vn vm vl edge (fun i r=>(proj b' i t r).trans (tag r))
    intro p xp
    change X p=B • v at xp
    apply all b' t _ p
    · change inner ℝ m (X p)=0;rw [xp,real_inner_smul_right,vm,mul_zero]
    · change fixedNormalProjection m (X p)=_
      rw [xp,map_smul,fixedNormalProjection_apply,projectedTangentVelocity,show inner ℝ v m=0 by rw [real_inner_comm];exact vm,zero_smul,sub_zero,tag]
  obtain ⟨i,xi⟩:=chooseEdge b 1 one
  obtain ⟨j,xj⟩:=chooseEdge (!b) 0 other
  have emb:Injective X:=surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective
  exact ⟨i,j,fun r=>⟨xi r,emb ((xi r).trans (xj r).symm)⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_true_axis_rays_select_exactly_matching_edges_of_the_two_physical_polar_families
