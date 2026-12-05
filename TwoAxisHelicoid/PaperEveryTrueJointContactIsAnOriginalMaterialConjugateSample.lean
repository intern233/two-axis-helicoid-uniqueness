import TwoAxisHelicoid.PaperActualPhysicalConormalWithItsEntireOriginalEndTrace
import TwoAxisHelicoid.PaperTheTrueComplexHeightIsTheAxialComponentOfEveryGeometricConormal
import TwoAxisHelicoid.PaperClosedSameFilterSelectableLimitsOfArbitraryRescaledMaterialData
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace

/-- Every joint finite contact of the true disk lifts to actual original
material samples with the specified companion difference on the same
ultrafilter, for every prescribed reference sequence approaching its center. -/
theorem TrueAxisDiameterParameter.every_finite_joint_disk_contact_lifts_to_the_original_end
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (Y:s.carrier→RawSpatialCoordinates){D:Set E3}{m:E3}{t:ℝ}{J:Set ℝ}
    (h:TrueAxisDiameterParameter D m t J)(R:PhysicalLeafConormalData D)(trace:OriginalEndCompanionTrace s a l Y D R.primitive)
    (hit:∀y∈D,∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 y))
    {H:ℂ→ℂ}(an:AnalyticOnNhd ℂ H complexUnitDisk)(height:∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m)
    (h0:H 0=(t:ℂ)):
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀q:E3,∀v:ℂ,(q,v)∈closure ((fun z=>(h.W (h.forward z),H z)) '' complexUnitDisk)→
      ∀b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 (t • m))→
      ∃p:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 q) ∧
        Tendsto (fun j=>σ*inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) m)
          (l:Filter ℕ) (𝓝 v.im):=by
  let Z:=fun z=>h.W (h.forward z)
  have zd(z:ℂ)(hz:z∈complexUnitDisk):Z z∈D:=by
    change h.W (h.forward z)∈D
    exact (h.chart_agrees ⟨_,h.forward_maps hz⟩) ▸ (h.disk ⟨_,h.forward_maps hz⟩).property
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  obtain ⟨σ,sign,exactH⟩:=h.complex_height_differences_are_the_signed_physical_conormal R an height
  refine ⟨σ,sign,?_⟩
  intro q v cluster b cb
  let _:Nonempty s.carrier:=⟨b 0⟩
  let X:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  let V:=fun j (p:s.carrier)=>σ*inner ℝ (a j • coordinateToEuclidean (Y p)-a j • coordinateToEuclidean (Y (b j))) m
  let T:=fun j (p:s.carrier)=>(X j p,V j p)
  let P: E3 × ℂ→E3 × ℝ:=fun y=>(y.1,y.2.im)
  have pc:Continuous P:=continuous_fst.prodMk (Complex.continuous_im.comp continuous_snd)
  let C: Set (E3 × ℝ):={x|∃p:ℕ→s.carrier,Tendsto (fun j=>T j (p j)) (l:Filter ℕ) (𝓝 x)}
  have closed:IsClosed (P ⁻¹' C):=(all_same_filter_material_selection_limits_are_closed l finer T).preimage pc
  have contains:(fun z=>(Z z,H z)) '' complexUnitDisk⊆P ⁻¹' C:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,cp⟩:=hit (Z z) (zd z hz)
    have tt:t • m∈D:=h.at_zero ▸ zd 0 zero
    have lim:=trace _ _ (zd z hz) tt p b cp cb
    have val:Tendsto (fun j=>V j (p j)) (l:Filter ℕ)
        (𝓝 (σ*inner ℝ (coordinateToEuclidean (R.primitive (Z z))-coordinateToEuclidean (R.primitive (t • m))) m)):=
      tendsto_const_nhds.mul (lim.inner tendsto_const_nhds)
    have e: (H z).im=σ*inner ℝ (coordinateToEuclidean (R.primitive (Z z))-coordinateToEuclidean (R.primitive (t • m))) m:=by
      simpa only [h0,ofReal_im,sub_zero,h.at_zero,Z] using exactH z hz 0 zero
    exact ⟨p,cp.prodMk_nhds (e ▸ val)⟩
  obtain ⟨p,cv⟩:=closed.closure_subset_iff.mpr contains cluster
  exact ⟨p, (Prod.tendsto_iff _ _).mp cv |>.1,(Prod.tendsto_iff _ _).mp cv |>.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.every_finite_joint_disk_contact_lifts_to_the_original_end
