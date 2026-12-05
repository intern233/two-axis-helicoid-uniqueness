import TwoAxisHelicoid.PaperAnyContinuousPhysicalUnitNormalOnAProperRegularOriginalSurfaceDefinesAnExactTransverseLevelFunction
import TwoAxisHelicoid.Downcrossing
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A straight segment with positively oriented transverse intersections at
both ends has an interior nonpositive intersection. The proof works on the
entire original surface. It does not assume a separating complement, a
choice of an inside, or any generic transversality along the segment. -/
theorem same_positive_crossings_of_a_proper_oriented_material_surface_force_a_nonpositive_crossing_in_between
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{Y:M→Fin 3→ℝ}
    (emb:IsClosedEmbedding Y)(reg:∀q,RegularImmersionChart Y (chartAt ℂ q))
    {N:M→E3}(cn:Continuous N)(normal:∀q,TubeUnitNormalAt Y q (N q))
    (p q:M)(joined:Joined p q) :
    let X:=coordinateToEuclidean ∘ Y
    let v:=X q-X p
    0< inner ℝ v (N p) → 0< inner ℝ v (N q) →
    ∃ t∈Ioo (0:ℝ) 1, ∃ w:M,X w=X p+t • v ∧ inner ℝ v (N w)≤0 := by
  intro X v positiveP positiveQ
  obtain ⟨γ⟩:=joined
  have cX:Continuous X:=coordinateToEuclidean.continuous.comp emb.continuous
  let G:=fun t:unitInterval=>X (γ t)
  have cG:Continuous G:=cX.comp γ.continuous
  obtain ⟨R,Rp,inside⟩ := (isCompact_range cG).isBounded.subset_ball_lt 0 (0:E3)
  have g0 : G 0=X p := by change X (γ 0)=X p;rw [γ.source]
  have g1 : G 1=X q := by change X (γ 1)=X q;rw [γ.target]
  have xp:X p∈ball (0:E3) R:=g0 ▸ inside ⟨0,rfl⟩
  have xq:X q∈ball (0:E3) R:=g1 ▸ inside ⟨1,rfl⟩
  obtain ⟨k,kp,F,cF,mid,grad⟩ := an_oriented_proper_regular_surface_has_an_ambient_level_function_with_its_exact_oriented_normal_derivative emb reg cn normal 0 Rp
  have cFG : Continuous (F ∘ G) := cF.comp_continuous cG (fun t=>inside ⟨t,rfl⟩)
  have half(t:unitInterval):((F (G t):ℝ):AddCircle (1:ℝ))=((1/2:ℝ):AddCircle (1:ℝ)) :=
    (mid _ (inside ⟨t,rfl⟩)).mpr ⟨γ t,rfl⟩
  have fixed: F (X p)=F (X q) := by
    have eq:= (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp cFG (fun a b=>(half a).trans (half b).symm) 0 1
    simpa only [comp_apply,g0,g1] using eq
  let L:=fun t:ℝ=>X p+t • v
  have l0:L 0=X p:=by simp [L]
  have l1:L 1=X q:=by simp [L,v]
  have covers:MapsTo L (Icc (0:ℝ) 1) (ball (0:E3) R):=by
    intro t ht
    have eq:L t=(1-t) • X p+t • X q:=by dsimp [L,v];rw [smul_sub,sub_smul,one_smul];abel
    rw [eq];exact (convex_ball (0:E3) R) xp xq (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have affine(t:ℝ):HasDerivAt L v t:=by simpa [L] using ((hasDerivAt_id t).smul_const v).const_add (X p)
  have cont:Continuous L:=continuous_const.add (continuous_id.smul continuous_const)
  let f:=fun t:ℝ=> F (X p)-F (L t)
  have cf:ContinuousOn f (Icc 0 1):=continuousOn_const.sub (cF.comp cont.continuousOn covers)
  by_contra! none
  apply no_two_downcrossing_roots (f:=f) (a:=0) (b:=1) (by norm_num) cf
  · intro t ht zero
    have val:F (L t)=F (X p):=by dsimp [f] at zero;linarith
    have level:((F (L t):ℝ):AddCircle (1:ℝ))=((1/2:ℝ):AddCircle (1:ℝ)):=val ▸ (mid _ xp).mpr ⟨p,rfl⟩
    obtain ⟨w,hw⟩:L t∈range X:=(mid _ (covers ht)).mp level
    have middle : 0< inner ℝ v (N w):=by
      rcases eq_or_lt_of_le ht.1 with e|lo
      · have same : w=p := (surfaceCartesianEquiv.symm.injective.comp emb.injective) (hw.trans (e ▸ l0))
        simpa only [same] using positiveP
      rcases eq_or_lt_of_le ht.2 with e|hi
      · have same : w=q := (surfaceCartesianEquiv.symm.injective.comp emb.injective) (hw.trans (e ▸ l1))
        simpa only [same] using positiveQ
      exact none t ⟨lo,hi⟩ w hw
    have gw:X w∈ball (0:E3) R:=by rw [hw];exact covers ht
    have g:=grad w gw
    have diff:DifferentiableAt ℝ F (L t):=hw ▸ g.1.differentiableAt (by norm_num)
    have der:HasDerivAt f (-(fderiv ℝ F (L t) v)) t:=by
      simpa only [zero_sub,f,Function.comp_apply] using! ((diff.hasFDerivAt.comp_hasDerivAt t (affine t)).const_sub (F (X p)))
    rw [der.deriv,←hw,g.2 v]
    linarith only [mul_pos kp middle]
  · simp [f,l0]
  · simp [f,l1,fixed]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.same_positive_crossings_of_a_proper_oriented_material_surface_force_a_nonpositive_crossing_in_between

