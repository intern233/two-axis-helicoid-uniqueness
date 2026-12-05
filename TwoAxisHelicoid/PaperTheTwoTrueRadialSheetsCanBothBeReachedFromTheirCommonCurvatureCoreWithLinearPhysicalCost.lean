import TwoAxisHelicoid.PaperEveryActualRadialMaterialSectionWithControlledTrueHeightDerivativeHasAnExplicitShortOriginalPath
import TwoAxisHelicoid.PaperEveryTrueOppositeMacroscopicSheetPairHasCommonPhysicalRadialSectionsWithUniformPrimaryNormalBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- The physical paths from the same captured core to the first and
second actual points over a given radial projection have length bounded
by a constant times that radius, plus the microscopic core cost. -/
theorem both_actual_oppositely_oriented_material_radial_sections_are_shortly_accessible_from_the_same_captured_curvature_core
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ:ℝ}{n:ℕ}
    (lp:0<ℓ)(room:6*ℓ≤L)(turns:24≤n)(sp:0<σ)(small:102400*σ≤1)
    (angular:2*Real.pi*(n:ℝ)*σ≤1/100)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)
    {φ:ℝ}(direction:P.first.α+Real.pi≤φ ∧ φ≤P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi)
    {cap:ℝ}(capture:∀w:s.carrier,dist (a • coordinateToEuclidean (s.position w)) (a • coordinateToEuclidean (s.position q))<8*ℓ → HasShortPhysicalPath (fun v=>a • coordinateToEuclidean (s.position v)) q w cap) :
    let X:=fun v=>a • coordinateToEuclidean (s.position v)
    let A:=coordinateToEuclidean ∘ P.first.T.symm
    let m:=A ![0,0,1]
    let d:=A ![Real.cos φ,Real.sin φ,0]
    let p:=fun t:ℝ=>P.first.Ψ ((Real.log t:ℂ)+(φ:ℂ)*I)
    let h:=fun t:ℝ=>P.first.u ((Real.log t:ℂ)+(φ:ℂ)*I)
    let j:=fun t:ℝ=>P.secondHeight (t,φ)
    ∃v:ℝ→s.carrier,∀t∈Icc (2*ℓ) (L/3),
      X (p t)=X q+t • d+h t • m ∧ X (v t)=X q+t • d+j t • m ∧
      HasShortPhysicalPath X q (p t) (2*max cap (2*(t-2*ℓ))) ∧
      HasShortPhysicalPath X q (v t) (2*max cap (2*(t-2*ℓ))) :=by
  intro X A m d p h j
  let D:=Ioo ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L)
  let E:=Icc (2*ℓ) (L/3)
  have Lp:0<L:=by linarith
  have fit:ℓ<(7/12:ℝ)*L:=by linarith
  have dir:φ∈Ioo (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2):=
    ⟨by linarith only [direction.1,Real.pi_pos],by linarith only [direction.2,Real.pi_pos]⟩
  have subset:E⊆D:=fun t ht=>⟨by linarith only [ht.1,lp],by linarith only [ht.2,Lp]⟩
  have base:2*ℓ∈E:=⟨le_rfl,by linarith⟩
  obtain ⟨mu,du,_,v,props⟩:=all_macroscopic_opposite_original_sheets_have_true_continuous_radial_sections_with_a_uniform_primary_normal_angle s normal ap lp fit turns sp.le (by linarith only [small]) P φ dir
  have rep(t:ℝ)(ht:t∈E):X (p t)=X q+t • d+h t • m ∧ X (v t)=X q+t • d+j t • m:=
    ⟨(props t (subset ht)).2.2.2.2.1,(props t (subset ht)).2.2.2.2.2.1⟩
  have regular:=both_oppositely_oriented_material_radial_heights_have_small_derivatives_on_the_same_actual_interval normal ap lp (by omega) sp small P direction
  obtain ⟨_,hb,jb⟩:=the_primary_and_interleaving_actual_heights_are_close_and_uniformly_near_the_true_curvature_center lp (by linarith only [room,lp]) (by omega) sp.le P (subset base) (by linarith only [lp]) dir
  have budget:3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+2*ℓ)<6*ℓ:=by
    nlinarith only [mul_le_mul_of_nonneg_right angular lp.le,mul_le_mul_of_nonneg_right small lp.le,lp]
  have initial(k:ℝ)(hk:|k|≤3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+2*ℓ)):
      dist (X q+(2*ℓ) • d+k • m) (X q)<8*ℓ:=by
    rw [dist_eq_norm,show X q+(2*ℓ) • d+k • m-X q=(2*ℓ) • d+k • m by abel]
    have bound:=norm_add_le ((2*ℓ) • d) (k • m)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,du,mu,mul_one,mul_one,abs_of_pos (by positivity:0<2*ℓ)] at bound
    linarith only [bound,hk,budget]
  have p0:=capture (p (2*ℓ)) (by change dist (X _) (X _)<_;rw [(rep _ base).1];exact initial _ hb)
  have v0:=capture (v (2*ℓ)) (by change dist (X _) (X _)<_;rw [(rep _ base).2];exact initial _ jb)
  refine ⟨v,?_⟩
  intro t ht
  have sub:Icc (2*ℓ) t⊆E:=fun w hw=>⟨hw.1,hw.2.trans ht.2⟩
  have short (b:ℝ→s.carrier)(g:ℝ→ℝ)(initial:HasShortPhysicalPath X q (b (2*ℓ)) cap)
      (con:∀w∈E,ContinuousAt b w)(val:∀w∈E,X (b w)=X q+w • d+g w • m)
      (der:∀w∈E,DifferentiableAt ℝ g w ∧ |deriv g w|≤1):
      HasShortPhysicalPath X q (b t) (2*max cap (2*(t-2*ℓ))):=by
    have rad:=a_true_radial_graph_with_a_height_derivative_bound_connects_any_two_radii_by_a_material_short_path ht.1
      (fun w hw=>(con w (sub hw)).continuousWithinAt) du mu (fun w hw=>val w (sub hw)) zero_le_one (fun w hw=>der w (sub hw))
    have step:HasShortPhysicalPath X (b (2*ℓ)) (b t) (2*(t-2*ℓ)):=by simpa only [one_add_one_eq_two] using rad
    exact (initial.mono (le_max_left _ _)).trans_double (step.mono (le_max_right _ _))
  refine ⟨(rep t ht).1,(rep t ht).2,?_,?_⟩
  · exact short p h p0 (fun w hw=>(props w (subset hw)).1) (fun w hw=>(rep w hw).1)
      (fun w hw=>⟨(regular w hw).1,(regular w hw).2.1.trans (by linarith only [small])⟩)
  · exact short v j v0 (fun w hw=>(props w (subset hw)).2.1) (fun w hw=>(rep w hw).2)
      (fun w hw=>⟨(regular w hw).2.2.1,(regular w hw).2.2.2.trans small⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_actual_oppositely_oriented_material_radial_sections_are_shortly_accessible_from_the_same_captured_curvature_core
