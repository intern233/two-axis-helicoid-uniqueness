import TwoAxisHelicoid.PaperRawCoreAlternativeOrOneSidedCurvatureLocus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace
/-- Physical data on an entire detected plane and the outer side persist
through raw blowdown extraction, with the chosen normal and scale indices. -/
theorem extract_raw_regular_offset_plane_from_physical_data
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀x:E3,inner ℝ x n=1→
      (∃δ>0,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,dist (a i • X q) x<δ→surfaceCurvatureScale (fun w=>a i • s.position w) q≤C) ∧
      ∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ i:ℕ in atTop,∃q:s.carrier,dist (a i • X q) x<ρ ∧ (‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε))→
    (∀x:E3,1< inner ℝ x n→∃r>0,∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,dist (a i • X q) x<r→surfaceCurvatureScale (fun w=>a i • s.position w) q<η)→
    ∃k:ℕ→ℕ,StrictMono k ∧ ∃B:ActualRegularOffsetPlane s (a ∘ k) n,
      (∀o∈B.P,inner ℝ o n<1) ∧ ∀x:E3,1< inner ℝ x n→∃r>0,∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,
        dist ((a ∘ k) i • X q) x<r→surfaceCurvatureScale (fun w=>(a ∘ k) i • s.position w) q<η:=by
  intro X all cap
  obtain ⟨k,P,L,l,inc,_,_,_,_,fine,sing,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  have away(x:E3)(eq:inner ℝ x n=1):x∉P:=by
    intro bad
    obtain ⟨δ,pos,C,bound⟩:=(all x eq).1
    obtain ⟨i,hb,q,near,large⟩:=((inc.tendsto_atTop.eventually bound).and (sing x bad (ball x δ) (ball_mem_nhds _ pos) C)).exists
    exact large.not_ge (hb q near)
  have self:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  obtain ⟨_,nu,perp⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have flat:=A.flat_plane_of_original_normal_approximations fine reg hits outside (N ∘ X) nu perp unit ⟨n,away n self,self⟩ (by
    intro x eq ρ ε rp ep
    filter_upwards [fine (inc.tendsto_atTop.eventually ((all x eq).2 ρ ε rp ep))] with i hi
    obtain ⟨q,loc,angle⟩:=hi
    exact ⟨q,loc,angle⟩)
  have upper(x:E3)(above:1< inner ℝ x n):∃r>0,∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,dist ((a ∘ k) i • X q) x<r→surfaceCurvatureScale (fun w=>(a ∘ k) i • s.position w) q<η:=by
    obtain ⟨r,pos,small⟩:=cap x above
    exact ⟨r,pos,fun η ep=>inc.tendsto_atTop.eventually (small η ep)⟩
  have below(o:E3)(os:o∈P):inner ℝ o n<1:=by
    rcases lt_trichotomy (inner ℝ o n) 1 with h|h|h
    · exact h
    · exact False.elim (away o h os)
    · obtain ⟨r,pos,small⟩:=upper o h
      obtain ⟨i,bd,q,hq,hc⟩:=((small 1 zero_lt_one).and (sing o os (ball o r) (ball_mem_nhds _ pos) 1)).exists
      exact False.elim (hc.not_ge (bd q hq).le)
  refine ⟨k,inc,⟨P,L,l,A,fine,sing,reg,hits,outside,flat,away,?_⟩,below,upper⟩
  intro x eq
  have none:P∩{z:E3|inner ℝ z n=inner ℝ x n}=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨zs,zp⟩
    exact away z (zp.trans eq) zs
  have count:(P∩{z:E3|inner ℝ z n=inner ℝ x n}).Countable:=none ▸ countable_empty
  have xr:x∈L \ P:=⟨flat.2.1 eq,away x eq⟩
  have full:=raw_single_flat_leaf_fills_plane_of_preconnected fine A reg hits outside xr unit (flat.2.2.2 x xr eq)
    (isPathConnected_plane_sdiff_of_countable_slice unit count).isConnected.isPreconnected
  rw [full,eq]
  ext z
  exact ⟨fun h=>h.1,fun hz=>⟨hz,away z hz⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.extract_raw_regular_offset_plane_from_physical_data
