import TwoAxisHelicoid.PaperConformalLeafProjectionNorm
import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
import TwoAxisHelicoid.DiskMobiusDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- An arbitrary continuous parametrization of a transverse physical
log sheet factors through the global conformal disk. This produces all
of its interior smoothness and its bounded-distortion transition
without assuming regularity of the sheet parametrization in advance. -/
theorem smooth_physical_log_sheet_via_conformal_disk
    (Z Q:ℂ→E3)(P:E3→L[ℝ]ℂ)(cq:Continuous Q)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (inside:∀z,Q z∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    (ih:∀w∈complexUnitDisk,HarmonicAt Z w)
    {U:Set ℂ}(op:IsOpen U){p:ℂ}(pn:p≠0)(project:∀z∈U,P (Q z)=Complex.exp z*p)
    (bounds:∀z∈U,∀w∈complexUnitDisk,Z w=Q z →
      ∃b:ℝ,0<b ∧ ∀v:ℂ,(b/2)*‖v‖≤‖fderiv ℝ (P ∘ Z) w v‖ ∧ ‖fderiv ℝ (P ∘ Z) w v‖≤b*‖v‖):
    ∃G:ℂ→ℂ,Continuous G ∧ (∀z,G z∈complexUnitDisk ∧ Z (G z)=Q z) ∧
      ∀z∈U,ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
        (∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2) ∧
        ContDiffAt ℝ ∞ Q z ∧ Injective (fderiv ℝ Q z) ∧
        ∀v:ℂ,P (fderiv ℝ Q z v)=v*(Complex.exp z*p):=by
  choose g hg using inside
  have c:Continuous g:=emb.continuous_iff.mpr ((show (fun w:complexUnitDisk=>Z (w:ℂ)) ∘ g=Q from funext hg) ▸ cq)
  let G(z:ℂ):ℂ:=(g z:ℂ)
  have cg:Continuous G:=continuous_subtype_val.comp c
  have eq:Z ∘ G=Q:=funext hg
  have zs(w:ℂ)(hw:w∈complexUnitDisk):ContDiffAt ℝ ∞ Z w:=by
    have xs:ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) w:=by
      apply contDiffAt_pi.mpr
      intro j
      exact (_root_.HarmonicAt.analyticAt (((ih _ hw).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM
        (ContinuousLinearMap.proj j))).contDiffAt
    convert coordinateToEuclidean.contDiff.contDiffAt.comp w xs using 1
    exact (funext (fun t=>surfaceEuclidean_toCartesian (Z t))).symm
  refine ⟨G,cg,fun z=>⟨(g z).2,hg z⟩,?_⟩
  intro z hz
  obtain ⟨b,bp,bnd⟩:=bounds z hz (G z) (g z).2 (hg z)
  have ev:(P ∘ Z) ∘ G =ᶠ[𝓝 z] fun v=>Complex.exp v*p:=by
    filter_upwards [op.mem_nhds hz] with v hv
    change P (Z (G v))=_
    rw [show Z (G v)=Q v from hg v,project v hv]
  obtain ⟨sg,ig,dist⟩:=logarithmic_projection_section_bounded_distortion pn cg.continuousAt
    (P.contDiff.contDiffAt.comp _ (zs _ (g z).2)) bp bnd ev
  have sq:ContDiffAt ℝ ∞ Q z:=eq ▸ (zs _ (g z).2).comp z sg
  have e:P ∘ Q=ᶠ[𝓝 z] fun v=>Complex.exp v*p:=by filter_upwards [op.mem_nhds hz] with v hv;exact project v hv
  have diff:HasDerivAt (fun v:ℂ=>Complex.exp v*p) (Complex.exp z*p) z:=(Complex.hasDerivAt_exp z).mul_const _
  have deriv(v:ℂ):P (fderiv ℝ Q z v)=v*(Complex.exp z*p):=by
    change (P.comp (fderiv ℝ Q z)) v=_
    rw [←(P.hasFDerivAt.comp z (sq.differentiableAt (by simp)).hasFDerivAt).fderiv,e.fderiv_eq,
      (diff.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  refine ⟨sg,ig,dist,sq,?_,deriv⟩
  intro v w same
  have eqp:=congrArg P same
  rw [deriv,deriv] at eqp
  exact mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) pn) eqp

/-- The physical differential of a smooth parametrization lying on a
regular blowdown leaf is tangent at every point of its open domain. -/
theorem raw_physical_sheet_tangent
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3}(reg:x∈L\S)(Q:ℂ→E3){U:Set ℂ}(op:IsOpen U)
    (sm:∀z∈U,ContDiffAt ℝ ∞ Q z)(leaf:∀z∈U,Q z∈A.leaf x){z:ℂ}(hz:z∈U)(v:ℂ):
    surfaceCartesianEquiv (fderiv ℝ Q z v)∈A.tangentPlane (Q z):=by
  let X:=surfaceCartesianEquiv ∘ Q
  have xs(w:ℂ)(hw:w∈U):ContDiffAt ℝ ∞ X w:=surfaceCartesianEquiv.contDiff.contDiffAt.comp w (sm w hw)
  have lx(w:ℂ)(hw:w∈U):coordinateToEuclidean (X w)∈A.leaf x:=by
    simpa only [X,comp_apply,surfaceEuclidean_toCartesian] using leaf w hw
  have tan:=raw_regular_leaf_disk_tangent finer A regular reg X op xs lx hz
  have t:=tan ⟨v,rfl⟩
  change fderiv ℝ X z v∈A.tangentPlane (coordinateToEuclidean (X z)) at t
  have dx:=surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z ((sm z hz).differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ X z=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ Q z) from dx.fderiv] at t
  change surfaceCartesianEquiv (fderiv ℝ Q z v)∈A.tangentPlane (coordinateToEuclidean (surfaceCartesianEquiv (Q z))) at t
  rwa [surfaceEuclidean_toCartesian] at t
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_physical_log_sheet_via_conformal_disk
#print axioms TwoAxisHelicoid.Paper.raw_physical_sheet_tangent
