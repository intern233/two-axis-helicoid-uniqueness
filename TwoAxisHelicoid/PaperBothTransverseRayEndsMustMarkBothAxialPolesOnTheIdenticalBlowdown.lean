import TwoAxisHelicoid.PaperOriginalSchwarzSymmetriesTransportEveryNonzeroMarkedFiberOnTheSameScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

private theorem fill_reflected_rectangle {r:ℝ}(F:E3→Set ℂ)(m:E3)(u v:RoundEndIdealCircle r)
    (fix flip:E3≃ₗᵢ[ℝ]E3)(keeps:fix m=m)(swaps:flip m= -m)(mn:m≠0)
    (vertical:∀x:E3,x≠0 → (u:ℂ)∈F x → (v:ℂ)∈F (fix x))
    (transverse:∀x:E3,x≠0 → (u:ℂ)∈F x → (u:ℂ)∈F (flip x))
    (one:(u:ℂ)∈F m ∨ (u:ℂ)∈F (-m)):
    (u:ℂ)∈F m ∧ (u:ℂ)∈F (-m) ∧ (v:ℂ)∈F m ∧ (v:ℂ)∈F (-m):=by
  have A:(u:ℂ)∈F m ∧ (u:ℂ)∈F (-m):=by
    rcases one with p|n
    · exact ⟨p,swaps ▸ transverse _ mn p⟩
    · exact ⟨by simpa only [map_neg,swaps,neg_neg] using transverse _ (neg_ne_zero.mpr mn) n,n⟩
  exact ⟨A.1,A.2,keeps ▸ vertical _ mn A.1,by simpa only [map_neg,keeps] using vertical _ (neg_ne_zero.mpr mn) A.2⟩

/-- The two endpoints are those of the actual straight axis perpendicular
to m, in the prescribed collar. If one endpoint marks one of the unit
poles, both endpoints mark both poles on the very same scales and filter. -/
theorem true_transverse_axis_end_marks_on_two_poles_form_a_full_rectangle
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (m:E3)(axis:m=e1 ∨ m=e3):
    ∃(n:E3)(Γ:ℝ→M)(u v:RoundEndIdealCircle r),
      ((m=e1 ∧ n=e3) ∨ (m=e3 ∧ n=e1)) ∧ (∀t,(Γ t:E3)=t • n) ∧
      Tendsto (d ∘ Γ) atTop (𝓝 (u:ℂ)) ∧ Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (v:ℂ)) ∧ u≠v ∧
      ∀(a:ℕ→ℝ), (∀i,0<a i) → ∀l:Ultrafilter ℕ,Tendsto a (l:Filter ℕ) (𝓝 0) →
        let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
        ((u:ℂ)∈F m ∨ (u:ℂ)∈F (-m)) →
        (u:ℂ)∈F m ∧ (u:ℂ)∈F (-m) ∧ (v:ℂ)∈F m ∧ (v:ℂ)∈F (-m):=by
  let _:=S
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  have ax:x1Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=horizontal t
    rw [←hs];exact ⟨q,congrArg coordinateToEuclidean eq⟩
  have az:x3Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=vertical t
    rw [←hs];exact ⟨q,congrArg coordinateToEuclidean eq⟩
  obtain ⟨X,Z,xp,xn,zp,zn,px,pz,lxp,lxn,lzp,lzn,nx,nz,_⟩:=
    actual_two_axes_four_distinct_ideal_endpoints hm normal hS ax az d rp rr atlas core target rad cofinal
  obtain ⟨f,g,af,ag,fi,gi,xf,zg,_⟩:=paper_induced_schwarz hm hS normal.continuous normal.unit ax az
  obtain ⟨F,_,lf⟩:=round_end_reflection_ideal_homeomorph d f af fi rp rr atlas core target rad cofinal
  obtain ⟨G,_,lg⟩:=round_end_reflection_ideal_homeomorph d g ag gi rp rr atlas core target rad cofinal
  obtain ⟨X',Z',_,_,px',pz',action,fx,fz,_,_,_⟩:=actual_two_axis_proper_parameter_rays ax az f g xf zg
  have ex:X'=X:=funext fun t=>Subtype.ext ((px' t).trans (px t).symm)
  have ez:Z'=Z:=funext fun t=>Subtype.ext ((pz' t).trans (pz t).symm)
  subst X';subst Z'
  have Fx:F xp=xp:=Subtype.ext (tendsto_nhds_unique ((round_collar_action_carries_material_limit d f core target F lf X fx xp lxp).congr' (.of_forall fun t=>congrArg d (action t).1)) lxp)
  have Gz:G zp=zp:=Subtype.ext (tendsto_nhds_unique ((round_collar_action_carries_material_limit d g core target G lg Z fz zp lzp).congr' (.of_forall fun t=>congrArg d (action t).2.2.1)) lzp)
  have Gx:G xp=xn:=Subtype.ext (tendsto_nhds_unique ((round_collar_action_carries_material_limit d g core target G lg X fx xp lxp).congr' (.of_forall fun t=>congrArg d (action t).2.1)) lxn)
  have Fz:F zp=zn:=Subtype.ext (tendsto_nhds_unique ((round_collar_action_carries_material_limit d f core target F lf Z fz zp lzp).congr' (.of_forall fun t=>congrArg d (action t).2.2.2)) lzn)
  have hX(p:M):(f p:E3)=halfTurnX_E3 (p:E3):=by apply WithLp.ofLp_injective;exact xf p
  have hZ(p:M):(g p:E3)=halfTurnZ_E3 (p:E3):=by apply WithLp.ofLp_injective;exact zg p
  rcases axis with rfl|rfl
  · refine ⟨e3,Z,zp,zn,Or.inl ⟨rfl,rfl⟩,?_,lzp,lzn,nz,?_⟩
    · intro t;rw [pz];apply PiLp.ext;intro k;fin_cases k <;> simp [e3,coordinateToEuclidean]
    intro a pos l sh J one
    apply fill_reflected_rectangle J e1 zp zn halfTurnX_E3 halfTurnZ_E3 _ _ _ _ _ one
    · apply PiLp.ext;intro k;fin_cases k <;> norm_num [e1,halfTurnX_E3,halfTurnX,coordinateToEuclidean]
    · apply PiLp.ext;intro k;fin_cases k <;> norm_num [e1,halfTurnZ_E3,halfTurnZ,coordinateToEuclidean]
    · intro h;have t:=congrArg (fun x:E3=>x 0) h;norm_num [e1,coordinateToEuclidean] at t
    · intro x hx h;simpa only [Fz] using physical_linear_symmetry_transports_a_nonzero_marked_fiber s j jp d core target halfTurnX_E3 f hX F lf pos sh hx zp h
    · intro x hx h;simpa only [Gz] using physical_linear_symmetry_transports_a_nonzero_marked_fiber s j jp d core target halfTurnZ_E3 g hZ G lg pos sh hx zp h
  · refine ⟨e1,X,xp,xn,Or.inr ⟨rfl,rfl⟩,?_,lxp,lxn,nx,?_⟩
    · intro t;rw [px];apply PiLp.ext;intro k;fin_cases k <;> simp [e1,coordinateToEuclidean]
    intro a pos l sh J one
    apply fill_reflected_rectangle J e3 xp xn halfTurnZ_E3 halfTurnX_E3 _ _ _ _ _ one
    · apply PiLp.ext;intro k;fin_cases k <;> norm_num [e3,halfTurnZ_E3,halfTurnZ,coordinateToEuclidean]
    · apply PiLp.ext;intro k;fin_cases k <;> norm_num [e3,halfTurnX_E3,halfTurnX,coordinateToEuclidean]
    · intro h;have t:=congrArg (fun x:E3=>x 2) h;norm_num [e3,coordinateToEuclidean] at t
    · intro x hx h;simpa only [Gx] using physical_linear_symmetry_transports_a_nonzero_marked_fiber s j jp d core target halfTurnZ_E3 g hZ G lg pos sh hx xp h
    · intro x hx h;simpa only [Fx] using physical_linear_symmetry_transports_a_nonzero_marked_fiber s j jp d core target halfTurnX_E3 f hX F lf pos sh hx xp h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_transverse_axis_end_marks_on_two_poles_form_a_full_rectangle
