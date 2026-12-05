import TwoAxisHelicoid.PaperARegularPlanarPlaqueHasAnActualContinuousLocalInverseOnItsPhysicalPlane
import TwoAxisHelicoid.PaperInTrueFlatRegularPlaquesTheOriginalFiberDirectionIsLocallyOneConstantSignedNormal
import TwoAxisHelicoid.PaperRawFullPathOriginalSheets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- A path drawn directly in an actual regular flat level, in physical
coordinates and with arbitrary winding, admits exact material lifts
from every sufficiently close prescribed sheet. -/
theorem actual_original_normal_fibers_lift_any_prescribed_physical_path_of_one_regular_flat_level
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)
    (β:C(unitInterval,E3))(plane:∀t,inner ℝ (β t) m=c ∧ β t∉S):
    let Z:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ε>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀b:ℝ,|b|<d→β 0+b • m∈range (Z i)→
      ∃g:C(unitInterval,ℝ),g 0=b ∧ ∀t,|g t|<ε ∧ β t+g t • m∈range (Z i):=by
  intro Z
  apply compact_path_height_continuation (fun i t b=>β t+b • m∈range (Z i))
  intro t
  have xr:β t∈L \ S:=⟨flat.2.1 (plane t).1,(plane t).2⟩
  let Q:=A.patches (β t) xr
  let Y:=coordinateToEuclidean ∘ Q.position
  have base:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have Y0:Y 0=β t:=Q.center
  obtain ⟨r,rp,_,window⟩:=A.original_seed_extends_exactly_on_compact_plaque nc unit orth finer regular hits outside xr
  obtain ⟨sgn,sg,level⟩:=actual_flat_leaf_plaque_has_a_constant_signed_normal_and_constant_height_germ A flat xr (plane t).1 Q
  let U:={z:ℂ|z∈ball 0 r ∧ (inner ℝ (Y z) m=c ∧ euclideanUnitChartNormal Q.position z=sgn • m)}
  have une:U∈𝓝 0:=inter_mem (ball_mem_nhds _ rp) level
  have sm:ContDiffAt ℝ 1 Y 0:=coordinateToEuclidean.contDiff.contDiffAt.comp 0 (Q.analytic 0 base).contDiffAt
  have dr:=coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 base).differentiableAt.hasFDerivAt
  have inj:Injective (fderiv ℝ Y 0):=by rw [show fderiv ℝ Y 0=_ from dr.fderiv];exact surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 base)
  have lv:∀ᶠ z in 𝓝 (0:ℂ),inner ℝ (Y z) m=inner ℝ (Y 0) m:=level.mono fun _ e=>e.1.trans ((congrArg (fun y=>inner ℝ y m) Y0).trans (plane t).1).symm
  obtain ⟨O,op,yO,b,cb,_,inv⟩:=genuine_planar_plaque_has_continuous_local_inverse_inside_any_parameter_neighborhood Y flat.1 sm inj lv une
  have s2:sgn*sgn=1:=by rcases sg with rfl|rfl <;> norm_num
  have sa:|sgn|=1:=by rcases sg with rfl|rfl <;> norm_num
  refine ⟨β ⁻¹' O,op.preimage β.continuous,(show t∈β ⁻¹' O from (show β t∈O by rwa [←Y0])),?_⟩
  intro K ck sub ε ep
  let f:=b ∘ β
  have cf:ContinuousOn f K:=cb.comp β.continuous.continuousOn sub
  have inside(w:unitInterval)(hw:w∈K):f w∈U ∧ Y (f w)=β w:=by
    obtain ⟨i,j⟩:=inv (β w) (sub hw)
    exact ⟨i,j (by rw [Y0,(plane w).1,(plane t).1])⟩
  obtain ⟨d,dp,win⟩:=window (f '' K) (ck.image_of_continuousOn cf) (by rintro _ ⟨w,hw,rfl⟩;exact (inside w hw).1.1) ε ep
  refine ⟨d,dp,win.mono ?_⟩
  intro i wi w hw h hs hit
  obtain ⟨p,start⟩:=hit
  have size:|h*sgn|<d:=by rw [abs_mul,sa,mul_one];exact hs
  have start':Z i p=Y (f w)+(h*sgn) • euclideanUnitChartNormal Q.position (f w):=by
    rw [(inside w hw).2,(inside w hw).1.2.2,smul_smul,mul_assoc,s2,mul_one];exact start
  obtain ⟨u,F,cu,_,u0,_,law⟩:=wi (f w) (mem_image_of_mem f hw) p (h*sgn) size start'
  refine ⟨fun z=>u (f z)*sgn,(cu.comp cf (fun _ hv=>mem_image_of_mem f hv)).mul continuousOn_const,by change u (f w)*sgn=h;rw [u0,mul_assoc,s2,mul_one],?_⟩
  intro z hz
  obtain ⟨small,eq⟩:=law (f z) (mem_image_of_mem f hz)
  refine ⟨by rw [abs_mul,sa,mul_one];exact small,F (f z),?_⟩
  change Z i (F (f z))=β z+(u (f z)*sgn) • m
  rw [←smul_smul,←(inside z hz).1.2.2,←(inside z hz).2]
  exact eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_original_normal_fibers_lift_any_prescribed_physical_path_of_one_regular_flat_level
