import TwoAxisHelicoid.PaperACompactNormalTubeGivesAContinuousCircleValuedTransversePhaseOnEveryPhysicalBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology RealInnerProductSpace

/-- On an ordinary spatial ball the circle-valued transverse coordinate
has a single real lift. No winding hypothesis on the surface is used. -/
theorem a_continuous_circle_coordinate_on_the_entire_physical_ball_has_a_real_lift
    (x:E3) {R:ℝ} (rp:0<R) {phase:E3→AddCircle (1:ℝ)}(cp:ContinuousOn phase (ball x R)) :
    ∃ F:E3→ℝ, ContinuousOn F (ball x R) ∧ ∀y∈ball x R, (F y:AddCircle (1:ℝ))=phase y := by
  classical
  let B:=ball x R
  let _ : ContractibleSpace B := (convex_ball x R).contractibleSpace ⟨x,mem_ball_self rp⟩
  let _ : LocallyPathConnectedSpace B := isOpen_ball.locallyPathConnectedSpace
  let f:C(B,AddCircle (1:ℝ)) := ⟨fun y=>phase y.1,continuousOn_iff_continuous_domRestrict.mp cp⟩
  let x₀:B:=⟨x,mem_ball_self rp⟩
  obtain ⟨e,he⟩ := QuotientAddGroup.mk_surjective (f x₀)
  obtain ⟨g,⟨_,lift⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts f x₀ e he
  let F:=fun y:E3 => if h:y∈B then g ⟨y,h⟩ else 0
  have value (y:B) : F y.1=g y := by simp [F,y.property]
  refine ⟨F,continuousOn_iff_continuous_domRestrict.mpr (g.continuous.congr (fun y=>(value y).symm)),?_⟩
  intro y hy
  rw [show F y=g ⟨y,hy⟩ from value ⟨y,hy⟩]
  exact congrFun lift ⟨y,hy⟩

/-- Two continuous real lifts agreeing at one material point and agreeing
modulo the period nearby agree as real functions on a neighborhood. -/
theorem two_local_transverse_coordinates_on_a_physical_ball_differ_by_a_constant
    {f g:E3→ℝ} {x:E3} (cf:ContinuousAt f x)(cg:ContinuousAt g x)
    (eq:∀ᶠ y in 𝓝 x,((f y:ℝ):AddCircle (1:ℝ))=((g y:ℝ):AddCircle (1:ℝ))) :
    ∀ᶠ y in 𝓝 x,f y=f x+(g y-g x) := by
  let h:=fun y:E3=>f x+(g y-g x)
  have ch:ContinuousAt h x := continuousAt_const.add (cg.sub continuousAt_const)
  let a:=f x-1/2
  have inc : f x∈Ioo a (a+1) := ⟨by dsimp [a];linarith,by dsimp [a];linarith⟩
  have atx : h x = f x := by simp [h]
  have n1:∀ᶠ y in 𝓝 x, f y∈Ioo a (a+1) := cf (isOpen_Ioo.mem_nhds inc)
  have n2:∀ᶠ y in 𝓝 x, h y∈Ioo a (a+1) := ch (isOpen_Ioo.mem_nhds (atx.symm ▸ inc))
  have c: ((f x:ℝ):AddCircle (1:ℝ))=((g x:ℝ):AddCircle (1:ℝ)) := eq.self_of_nhds
  filter_upwards [n1,n2,eq] with y fy hy same
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=a) ⟨fy.1.le,fy.2⟩ ⟨hy.1.le,hy.2⟩).mp
  change (f y:AddCircle (1:ℝ))=↑(f x+(g y-g x))
  rw [AddCircle.coe_add,AddCircle.coe_sub,c,same];abel

theorem a_proper_oriented_embedded_material_sheet_has_a_real_level_function_on_a_ball
    {M:Type*}[TopologicalSpace M] (X N : M→E3)(cX:Continuous X)(cN:Continuous N)
    (proper:IsProperMap X)(unit:∀p,‖N p‖=1) (x:E3){R:ℝ}(Rp:0<R)
    {U:Set M}{r:ℝ}{signed:E3→ℝ}
    (core: X ⁻¹' closedBall x (R+2) ⊆ U)(rp:0<r)
    (tube:IsOpenEmbedding ((U ×ˢ ball (0:ℝ) r).domRestrict (fun v:M×ℝ=>X v.1+v.2 • N v.1)))
    (cs:ContinuousOn signed (range ((U ×ˢ ball (0:ℝ) r).domRestrict (fun v:M×ℝ=>X v.1+v.2 • N v.1))))
    (coord:∀q:U ×ˢ ball (0:ℝ) r, signed (X q.1.1+q.1.2 • N q.1.1)=q.1.2) :
    ∃ δ>0,∃ F:E3→ℝ,ContinuousOn F (ball x R) ∧
      (∀y∈ball x R,(F y:AddCircle (1:ℝ))=((1/2:ℝ):AddCircle (1:ℝ)) ↔ y∈range X) ∧
      ∀p:M,X p∈ball x R → signed (X p)=0 ∧
        ∀ᶠ y in 𝓝 (X p),F y=F (X p)+signed y/(2*δ) := by
  obtain ⟨δ,dp,phase,cφ,mid,localEq⟩:=a_proper_oriented_embedded_material_sheet_has_a_circle_phase_on_a_ball X N cX cN proper unit x R core rp tube cs coord
  obtain ⟨F,cF,lift⟩:=a_continuous_circle_coordinate_on_the_entire_physical_ball_has_a_real_lift x Rp cφ
  refine ⟨δ,dp,F,cF,fun y hy=>(lift y hy) ▸ mid y hy,?_⟩
  intro p hp
  obtain ⟨hz,law⟩:=localEq p hp
  let T:=fun v:M×ℝ=>X v.1+v.2 • N v.1
  let J: (U ×ˢ ball (0:ℝ) r)→E3 := (U ×ˢ ball (0:ℝ) r).domRestrict T
  have hw : X p∈range J := by
    have b : X p∈closedBall x (R+2):=mem_closedBall.mpr (by linarith only [mem_ball.mp hp])
    exact ⟨⟨(p,0),core b,mem_ball_self rp⟩,by change X p+(0:ℝ)•N p=X p;simp⟩
  have cs' := cs.continuousAt (tube.isOpen_range.mem_nhds hw)
  let g:=fun y:E3=>(1/2:ℝ)+signed y/(2*δ)
  have cg : ContinuousAt g (X p) := continuousAt_const.add (cs'.div_const _)
  have same : ∀ᶠ y in 𝓝 (X p), (F y:AddCircle (1:ℝ))=(g y:AddCircle (1:ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds hp,law] with y hy h
    exact (lift y hy).trans h
  refine ⟨hz,?_⟩
  filter_upwards [two_local_transverse_coordinates_on_a_physical_ball_differ_by_a_constant (cF.continuousAt (isOpen_ball.mem_nhds hp)) cg same] with y h
  simpa [g,hz] using h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_oriented_embedded_material_sheet_has_a_real_level_function_on_a_ball

