import TwoAxisHelicoid.PaperAConnectedSequenceOfMaterialAngleImagesApproachingEveryPointOfARoundCircleCanMissAtMostOneExactRadialMeridianOnTheSameUltrafilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology
/-- Even moving omitted pairs coalesce. A moving stereographic coordinate has its pole at the first omitted point. At two fixed separated windows on the limiting circle, this coordinate has opposite signs uniformly in both moving endpoints. -/
theorem limits_of_two_moving_omitted_points_of_asymptotically_full_connected_round_circle_images_agree
    {ι:Type*}{l:Filter ι}[l.NeBot]{A:ι→Set ℂ}{r:ℝ}(rp:0<r)
    (pre:∀ᶠ i in l,IsPreconnected (A i))(radius:∀ᶠ i in l,∀y∈A i,‖y‖=r)
    (full:∀z:ℂ,‖z‖=r→∀U∈𝓝 z,∀ᶠ i in l,((A i)∩U).Nonempty)
    {p q:ι→ℂ}{u v:ℂ}(pu:Tendsto p l (𝓝 u))(qv:Tendsto q l (𝓝 v))
    (miss:∀ᶠ i in l,‖p i‖=r ∧ ‖q i‖=r ∧ p i∉A i ∧ q i∉A i):u=v:=by
  by_contra diff
  have un:‖u‖=r:=tendsto_nhds_unique pu.norm (tendsto_const_nhds.congr' (miss.mono fun _ h=>h.1.symm))
  have vn:‖v‖=r:=tendsto_nhds_unique qv.norm (tendsto_const_nhds.congr' (miss.mono fun _ h=>h.2.1.symm))
  have pair:=pu.prodMk_nhds qv
  have apart:∀ᶠ i in l,p i≠q i:=((pu.sub qv).eventually_ne (sub_ne_zero.mpr diff)).mono fun _ hh=>sub_ne_zero.mp hh
  obtain ⟨_,fg,gf⟩:=round_boundary_real_coordinate_inverse (norm_ne_zero_iff.mp (vn ▸ rp.ne')) diff (un.trans vn.symm)
  let F:=fun s:(ℂ × ℂ) × ℂ=>roundBoundaryReal s.1.1 s.1.2 s.2
  have continuity(z:ℂ)(zv:z≠v):ContinuousAt F ((u,v),z):=by
    unfold F roundBoundaryReal roundBoundaryLeft roundBoundaryRight
    apply Complex.continuous_im.continuousAt.comp
    apply ContinuousAt.div <;> first | fun_prop | exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm diff)) (sub_ne_zero.mpr zv)
  let lo:=roundBoundaryRealInverse u v (-1)
  let hi:=roundBoundaryRealInverse u v 1
  have below:F ((u,v),lo)<0:=by rw [show F ((u,v),lo)= -1 from (fg (-1)).2.2];norm_num
  have above:0<F ((u,v),hi):=by rw [show F ((u,v),hi)=1 from (fg 1).2.2];norm_num
  obtain ⟨B,Bn,V,Vn,low⟩:=mem_nhds_prod_iff.mp ((continuity lo (fg (-1)).2.1).preimage_mem_nhds (Iio_mem_nhds below))
  obtain ⟨C,Cn,W,Wn,high⟩:=mem_nhds_prod_iff.mp ((continuity hi (fg 1).2.1).preimage_mem_nhds (Ioi_mem_nhds above))
  obtain ⟨i,left,right,cc,cir,absent,ne,bl,cl⟩:=(show ∀ᶠ i in l,((A i)∩V).Nonempty ∧ ((A i)∩W).Nonempty ∧ IsPreconnected (A i) ∧ (∀y∈A i,‖y‖=r) ∧ (‖p i‖=r ∧ ‖q i‖=r ∧ p i∉A i ∧ q i∉A i) ∧ p i≠q i ∧ (p i,q i)∈B ∧ (p i,q i)∈C from by
    filter_upwards [full lo ((fg (-1)).1.trans vn) V Vn,full hi ((fg 1).1.trans vn) W Wn,pre,radius,miss,apart,pair.eventually Bn,pair.eventually Cn] with i a b c d e f g h
    exact ⟨a,b,c,d,e,f,g,h⟩).exists
  obtain ⟨z,zA,zV⟩:=left
  obtain ⟨h,hA,hW⟩:=right
  let f:=roundBoundaryReal (p i) (q i)
  obtain ⟨_,_,inv⟩:=round_boundary_real_coordinate_inverse (norm_ne_zero_iff.mp (absent.2.1 ▸ rp.ne')) ne (absent.1.trans absent.2.1.symm)
  have cf:ContinuousOn f (A i):=fun y hy=>(inv _ ((cir _ hy).trans absent.2.1.symm) (fun e=>absent.2.2.2 (e ▸ hy))).2.continuousWithinAt
  have fz:f z<0:=low (show ((p i,q i),z)∈B×ˢV from ⟨bl,zV⟩)
  have fh:0<f h:=high (show ((p i,q i),h)∈C×ˢW from ⟨cl,hW⟩)
  obtain ⟨y,ym,yz⟩:=cc.intermediate_value zA hA cf (show (0:ℝ)∈Icc (f z) (f h) from ⟨fz.le,fh.le⟩)
  have fp:f (p i)=0:=by simp [f,roundBoundaryReal,roundBoundaryLeft]
  have eq:y=p i:=(inv _ ((cir _ ym).trans absent.2.1.symm) (fun e=>absent.2.2.2 (e ▸ ym))).1.symm.trans
    ((congrArg (roundBoundaryRealInverse (p i) (q i)) (yz.trans fp.symm)).trans (inv _ (absent.1.trans absent.2.1.symm) ne).1)
  exact absent.2.2.1 (eq ▸ ym)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.limits_of_two_moving_omitted_points_of_asymptotically_full_connected_round_circle_images_agree
