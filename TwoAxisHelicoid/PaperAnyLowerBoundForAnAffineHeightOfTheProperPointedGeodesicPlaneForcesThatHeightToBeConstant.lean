import TwoAxisHelicoid.PaperTheActualPointedGeodesicPlaneHasTrueHarmonicIsothermalImmersionChartsInEveryTranslatedRotatedFrame
import TwoAxisHelicoid.PaperPuncturedHalfspaceHeightMinimum
import TwoAxisHelicoid.HarmonicLocalMaximum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff
/-- A genuine affine halfspace containing a proper pointed minimal support forces
its physical height to be constant. The proof uses the proved punctured halfspace
barrier and maximum principle in the common-index minimal charts. -/
theorem CenteredOriginalPlaneCharts.lower_bounded_affine_height_is_constant
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(proper:IsProperMap F)(n:E3)(un:‖n‖=1)
    (H:ℝ)(lower:∀u,H≤⟪F u,n⟫):∀u,⟪F u,n⟫=⟪F 0,n⟫:=by
  obtain ⟨O,dir⟩:=exists_isometry_with_prescribed_third_coordinate n un
  let t:E3:=coordinateToEuclidean ![0,0,1-H]
  have ht:t 2=1-H:=by simp [t]
  let Y:=fun u=>O (F u)+t
  have val(u:ℂ):Y u 2=⟪F u,n⟫+(1-H):=by change (O (F u)) 2+t 2=_;rw [dir,ht]
  have pr:IsProperMap Y:=(Homeomorph.addRight t).isProperMap.comp (O.toHomeomorph.isProperMap.comp proper)
  have pos(u:ℂ):0<Y u 2:=by rw [val];linarith [lower u]
  obtain ⟨p,low⟩:=punctured_proper_minimal_halfspace_height_attains_min pr.continuous (0:ℂ)
    (fun u eq=>by have h:=pos u;rw [eq] at h;exact (lt_irrefl (0:ℝ)) h)
    (fun u=>(pos u).le)
    (fun a _ B=>by
      apply (pr.isCompact_preimage (isCompact_closedBall (0:E3) B)).of_isClosed_subset
        ((isClosed_le continuous_const pr.continuous.norm).inter (isClosed_le pr.continuous.norm continuous_const))
      exact fun u hu=>mem_closedBall_zero_iff.mpr hu.2)
    (fun u=>by obtain ⟨c,cz,filt,harm,metric,imm⟩:=A.affine_physical_germs O t u
               exact ⟨c,0,cz,(show ContinuousAt c 0 from filt.le.trans_eq (congrArg _ cz.symm)),harm,metric,imm⟩)
  let K:={u:ℂ|Y u 2=Y p 2}
  have ck:IsClosed K:=isClosed_eq ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.comp pr.continuous) continuous_const
  have ok:IsOpen K:=by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    obtain ⟨c,cz,filt,harm,_,_⟩:=A.affine_physical_germs O t u
    let T:=EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2
    have hh:HarmonicAt (fun w=>-(Y (c w) 2)) 0:=harm.comp_CLM (-T)
    have mx:IsLocalMax (fun w=>-(Y (c w) 2)) 0:=Eventually.of_forall fun w=>by
      apply neg_le_neg
      rw [cz,show Y u 2=Y p 2 from hu];exact low _
    have plateau:=harmonic_eventually_constant_at_local_max hh mx
    rw [←filt]
    change ∀ᶠ w in 𝓝 0,Y (c w) 2=Y p 2
    filter_upwards [plateau] with w h
    change -(Y (c w) 2)= -(Y (c 0) 2) at h
    rw [cz] at h
    exact (neg_inj.mp h).trans hu
  have full:K=univ:=(show IsClopen K from ⟨ck,ok⟩).eq_univ ⟨p,rfl⟩
  have all(u:ℂ):Y u 2=Y p 2:=show u∈K from full.symm ▸ mem_univ u
  intro u
  have eq:=(all u).trans (all 0).symm
  rw [val,val] at eq
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.lower_bounded_affine_height_is_constant
