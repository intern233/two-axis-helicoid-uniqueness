import TwoAxisHelicoid.PaperARegularCentralEquatorAtEveryScaleLiftsEveryFixedPhysicalPathFromAllAsymptoticallyEquatorialMaterialSeeds

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- The paths are actually material-valued, start at the chosen original
point, and use the physical radius as their unit of length. -/
theorem every_fixed_regular_equator_path_has_genuine_material_lifts_at_all_large_physical_radii
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(common:HasRegularCentralBlowdownEquator s m)
    (β:C(unitInterval,E3))(plane:∀t,inner ℝ (β t) m=0 ∧ β t≠0):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃B>0,∃d>0,∀r≥B,∀b:ℝ,|b|<d*r→∀p:s.carrier,X p=r • β 0+b • m→
      ∃g:C(unitInterval,s.carrier),∃h:C(unitInterval,ℝ),g 0=p ∧ h 0=b ∧
        ∀t,|h t|<ε*r ∧ X (g t)=r • β t+h t • m:=by
  intro X ε ep
  obtain ⟨η,ηp,d,dp,localLift⟩:=all_scale_regular_central_equator_gives_uniform_exact_original_sheets_along_any_fixed_path s N nc unit orth common β plane ε ep
  refine ⟨η⁻¹+1,by positivity,d,dp,?_⟩
  intro r rb b small p start
  have rp:0<r:=(by positivity:0<η⁻¹+1).trans_le rb
  have lt:η⁻¹<r:=by linarith
  have ar:r⁻¹<η:=by rw [inv_lt_comm₀ rp ηp];exact lt
  have db:|r⁻¹*b|<d:=by rw [abs_mul,abs_of_pos (inv_pos.mpr rp)];rw [←div_eq_inv_mul];exact (div_lt_iff₀ rp).mpr small
  have ap:=inv_pos.mpr rp
  have initial:β 0+(r⁻¹*b) • m∈range (fun q:s.carrier=>r⁻¹ • X q):=by
    refine ⟨p,?_⟩
    change r⁻¹ • X p=β 0+(r⁻¹*b) • m
    rw [start,smul_add,smul_smul,inv_mul_cancel₀ rp.ne',one_smul,smul_smul]
  obtain ⟨v,v0,law⟩:=localLift _ ap ar _ db initial
  let h:C(unitInterval,ℝ):=⟨fun t=>r*v t,continuous_const.mul v.continuous⟩
  have hx(t:unitInterval):∃q:s.carrier,X q=r • β t+h t • m:=by
    obtain ⟨q,eq⟩:=(law t).2
    change r⁻¹ • X q=β t+v t • m at eq
    refine ⟨q,?_⟩
    have same:=congrArg (fun y:E3=>r • y) eq
    change r • (r⁻¹ • X q)=r • (β t+v t • m) at same
    simpa only [smul_smul,mul_inv_cancel₀ rp.ne',one_smul,smul_add,h,ContinuousMap.coe_mk] using same
  choose g coord using hx
  have emb:Topology.IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have cg:Continuous g:=emb.continuous_iff.mpr (by
    have ct:Continuous (fun t:unitInterval=>r • β t+h t • m):=(β.continuous.const_smul r).add (h.continuous.smul continuous_const)
    exact ct.congr fun t=>(coord t).symm)
  have h0:h 0=b:=by change r*v 0=b;rw [v0,←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul]
  refine ⟨⟨g,cg⟩,h,emb.injective ((coord 0).trans (by rw [h0,start])),h0,?_⟩
  intro t
  refine ⟨?_,coord t⟩
  change |r*v t|<ε*r
  rw [abs_mul,abs_of_pos rp,mul_comm ε r]
  exact mul_lt_mul_of_pos_left (law t).1 rp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_fixed_regular_equator_path_has_genuine_material_lifts_at_all_large_physical_radii
